# SPDX-License-Identifier: MIT
"""The self-tuned ray tracer, from a model to draws in one call.

`sample` runs the algorithm "The ray tracer with batches" of the ray tracer
paper, for data that outnumber the parameters. In coordinates in which the noise
of the scores is isotropic, the exact kick keeps the temperature right without
knowledge of the noise level. The step size and the refresh of the direction
follow from closed formulas. They contain the level of the noise and the largest
curvature of the loss at the mode.

Two parts are not in the paper. A pilot run measures the noise in the bulk of
the posterior and what is left of its anisotropy. If the noise is not isotropic
enough, `sample` runs `directional.sample` instead and says so.

`sample_tested` uses exact gradients and a Metropolis test. Its warm-up has no
test, because a tested chain can stay for a very long time at a point outside of
the bulk of the posterior.

Typical usage example:

```python
result = raytrace.sample(model, key, n_steps=20_000, batch_size=100)
print(result)
result.draws  # Shape (4, 20000, D).
```

The new coordinates need a D x D matrix and D^2 operations per step. For more
than about a thousand parameters `directional.sample` is the better choice.
"""

import functools
import math
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt

from rtsampler import adjusted
from rtsampler import chains
from rtsampler import core
from rtsampler import diagnostics
from rtsampler import directional
from rtsampler import kicks
from rtsampler import laws
from rtsampler import pilot_run
from rtsampler import steps
from rtsampler import whitening

# Allowed distance of the thermometer from 1, apart from its random error.
_MAX_HEAT = 0.05
# The warm-up with exact gradients halves the step until the mean of |W| is at
# most 1, which gives an acceptance rate of at least exp(-1).
_MAX_ERROR = 1.0
_MAX_STEPS = 1023
# A start is at most about this many posterior standard deviations away from the
# mode along the narrowest direction. With 100 of them the way back alone can
# change the variance in a long run by more than 10%.
_MAX_DISTANCE = 4.0


class Settings(NamedTuple):
    """Step size and refresh of the ray tracer.

    `choose_settings` never recommends full refreshes. After a fixed time they
    are up to 21% cheaper than partial ones if all posterior standard deviations
    are equal to one. With unequal ones a narrow direction can be back at plus
    or minus its start at every refresh. It then hardly mixes, and the error of
    the step can be several times omega^2 h^2 / 4.

    Attributes:
        step_size: Step h per coordinate.
        noise_friction: Friction gamma_n that the noise of the batches causes.
        refresh: "none", "partial" (in every step), or "full" (after K steps) in
            settings that you write by hand.
        strength: Strength nu of a partial refresh, otherwise 0.
        n_steps: Number K of steps between two full refreshes, otherwise 1.
        shift: Predicted relative increase of the variances by the noise.
        largest_curvature: Largest eigenvalue omega^2 of the Hessian of the loss
            at the mode.
    """

    step_size: float
    noise_friction: float
    refresh: str
    strength: float
    n_steps: int
    shift: float
    largest_curvature: float = 1.0


class Pilot(NamedTuple):
    """Noise of the scores of single data in the bulk of the posterior.

    Attributes:
        noise_variance: Variance sigma_1^2, averaged over the coordinates.
        largest_excess: Largest relative distance of an eigenvalue of the
            covariance from their mean.
        allowed_excess: Largest value that the guard accepts.
        is_exact: Whether all data were used at every position.
        n_gradients: Number of gradients of single data behind the covariance.
    """

    noise_variance: float
    largest_excess: float
    allowed_excess: float
    is_exact: bool
    n_gradients: int


class WarmUp(NamedTuple):
    """Coordinates, settings and starts that a warm-up has found.

    Attributes:
        model: The posterior in the new coordinates x.
        coordinates: The map from x to the original coordinates theta.
        starts: Initial positions x of the C chains, shape (C, D).
        settings: Step size and refresh.
        pilot: Measurement of the noise, or None without a pilot run.
        batch_size: Number B of data in a batch.
        cost: Datum-gradients of the warm-up.
        obstacle: Why the ray tracer does not suit this posterior, or an empty
            string.
    """

    model: core.Model
    coordinates: whitening.Coordinates
    starts: jax.Array
    settings: Settings
    pilot: Pilot | None
    batch_size: int
    cost: int
    obstacle: str


class Result(NamedTuple):
    """Draws and what the sampler says about them. ``print`` shows a verdict.

    Attributes:
        draws: The kept values, a NumPy array with the leading axes (C, n), or
            a pytree of such arrays. `sample` tells how many there are.
        cost: Datum-gradients of all chains together, warm-up included.
        warm_up: What the warm-up has found, such as the step size.
        states: States of the chains after the last step, in the coordinates x.
        thermometer: Averages over the blocks of the run of the squared
            velocity along the noise, shape (C, n_blocks). If the variance of
            the noise along its principal axes is 1 + alpha times the average,
            they are near 1 + Y mean(alpha^2). Here Y is the share of the noise
            in the friction, gamma_n / (gamma_n + gamma_r), which is 1 without
            refreshes.
        diverged: Whether a chain has values that are not finite, shape (C,).
    """

    draws: Any
    cost: int
    warm_up: WarmUp
    states: steps.RayState
    thermometer: npt.NDArray[np.float64]
    diverged: npt.NDArray[np.bool_]

    def findings(self) -> list[diagnostics.Finding]:
        """Check the run.

        Returns:
            The findings of `diagnostics.check_draws`, and the one on the
            thermometer. For isotropic noise n readings have the mean 1 with the
            standard error (2 / n)^(1/2). The mean may differ from 1 by 0.05 and
            four standard errors.
        """
        n_readings = (self.cost - self.warm_up.cost) / self.warm_up.batch_size
        allowed = _MAX_HEAT + 4 * math.sqrt(2 / n_readings)
        heat = float(self.thermometer.mean())
        return [
            *diagnostics.check_draws(self.draws),
            diagnostics.Finding(
                "thermometer",
                f"{heat:.3f}, allowed {1 - allowed:.3f} to {1 + allowed:.3f}",
                abs(heat - 1) <= allowed,
                "The noise is not isotropic, so some variances are wrong. Use "
                "directional.sample.",
            ),
        ]

    def __str__(self) -> str:
        settings, pilot = self.warm_up.settings, self.warm_up.pilot
        refresh = {
            "none": "none, the noise is enough",
            "partial": "partial, in every step",
            "full": f"full, after every {settings.n_steps} steps",
        }
        share = self.warm_up.cost / self.cost
        bound = settings.largest_curvature * settings.step_size**2 / 4
        limit = "several times" if settings.refresh == "full" else "at most"
        facts = [
            ("step size", f"{settings.step_size:.4g}"),
            ("refresh", refresh[settings.refresh]),
            (
                "expected bias",
                f"{settings.shift:+.2%} of the variances from the noise, "
                f"{limit} {bound:.2%} from the step size",
            ),
            ("cost", f"{self.cost:.3g} datum-gradients, {share:.0%} warm-up"),
        ]
        if pilot is not None:
            facts.append(
                (
                    "anisotropy",
                    f"{pilot.largest_excess:.2%} of the noise, allowed "
                    f"{pilot.allowed_excess:.2%}",
                )
            )
        return diagnostics.report("Ray tracer", facts, self.findings())


def sample(
    model: core.Model,
    key: jax.Array,
    *,
    n_steps: int,
    batch_size: int,
    n_chains: int = 4,
    noise_budget: float = 0.01,
    step_budget: float = 0.01,
    pilot: bool = True,
    mode: npt.ArrayLike | None = None,
    observe: chains.Observe = lambda position: position,
    thin: int = 1,
) -> Result | directional.Result:
    """Draw from a posterior with the self-tuned ray tracer.

    Args:
        model: The posterior, with at least two parameters.
        key: Random key.
        n_steps: Number T of steps per chain after the warm-up.
        batch_size: Even number B of data in a batch. The directional
            thermostat uses at least four if it takes over.
        n_chains: Number C of chains.
        noise_budget: Largest relative increase epsilon of the variances that
            the noise may cause in many dimensions. With D parameters it can
            be D / (D - 1) times larger.
        step_budget: Largest relative change epsilon_0 of a variance that the
            step size may cause, below 2/3. See `choose_settings`.
        pilot: Whether to measure the noise and to check that it is isotropic.
            Without the pilot run its variance is assumed to be N.
        mode: Mode of the posterior, shape (D,). The default is a search that
            begins at the origin.
        observe: Function of the position whose value is kept.
        thin: Number of steps per kept value, a divisor of T.

    Returns:
        The draws, the cost with the warm-up, and the checks of the run. If the
        ray tracer does not suit the posterior, this is the result of
        `directional.sample`, and its note gives the reason. The thermostat
        starts at positions of the pilot run. If there was none, it begins with
        its own descent.

    Raises:
        ValueError: If an argument has a value that is not allowed.
        RuntimeError: If the search for the mode fails.
    """
    chains.check_lengths(n_steps, thin)
    warm_up_key, run_key = jax.random.split(key)
    found = warm_up(
        model,
        warm_up_key,
        batch_size=batch_size,
        n_chains=n_chains,
        noise_budget=noise_budget,
        step_budget=step_budget,
        pilot=pilot,
        mode=mode,
    )
    if not found.obstacle:
        return run(run_key, found, n_steps=n_steps, observe=observe, thin=thin)
    result = directional.sample(
        found.model,
        run_key,
        n_steps=n_steps,
        batch_size=max(batch_size, 4),
        n_chains=n_chains,
        # Draws from the prior are no substitute for the descent.
        start=None if found.pilot is None else found.starts,
        observe=_in_original_coordinates(found, observe),
        thin=thin,
    )
    both = result.warm_up._replace(cost=result.warm_up.cost + found.cost)
    return result._replace(
        cost=result.cost + found.cost,
        warm_up=both,
        note=f"The ray tracer was not used, because {found.obstacle}. For "
        "other settings call directional.sample.",
    )


def warm_up(
    model: core.Model,
    key: jax.Array,
    *,
    batch_size: int,
    n_chains: int = 4,
    noise_budget: float = 0.01,
    step_budget: float = 0.01,
    pilot: bool = True,
    mode: npt.ArrayLike | None = None,
) -> WarmUp:
    """Find coordinates, settings and starts for the ray tracer.

    The gradients of all data at the mode have the scatter matrix J = L L'. In
    the coordinates x = L' (theta - mode) the noise of one datum is isotropic at
    the mode, with the variance N. The posterior standard deviations are near 1
    if the model fits the data and the prior is weak. A direction can be much
    narrower, for example if the prior determines it. The largest eigenvalue of
    the Hessian at the mode in the coordinates x shows this, and the steps of
    the pilot run and of the run follow from it.

    The pilot run makes 500 steps with exact gradients. At 50 of its positions
    it measures the covariance of the noise from 4 D / epsilon^2 gradients of
    single data, or from all data if that costs less. The guard accepts this
    covariance if the anisotropy changes no variance by more than the budget
    epsilon, see `laws.amplification`.

    Args:
        model: The posterior.
        key: Random key.
        batch_size: Even number B of data in a batch.
        n_chains: Number C of chains.
        noise_budget: See `sample`.
        step_budget: See `sample`.
        pilot: Whether to make the pilot run.
        mode: Mode of the posterior, shape (D,), or None.

    Returns:
        The model in the new coordinates and all settings. The chains start at
        positions of the pilot run. With more than 50 chains some of them share
        a start, but not their directions and batches. The pilot run, or every
        chain if there is none, starts at a draw from the standard normal law
        in the new coordinates. This draw is multiplied by 4 / omega if omega
        exceeds 4. If the new coordinates do not exist, the model is the
        original one. `WarmUp.obstacle` tells whether the ray tracer can be
        used.

    Raises:
        ValueError: If an argument has a value that is not allowed.
        RuntimeError: If the search for the mode fails.
    """
    choose = functools.partial(
        choose_settings,
        model.n_data,
        dim=model.dim,
        batch_size=batch_size,
        noise_budget=noise_budget,
        step_budget=step_budget,
    )
    settings = choose()  # This also checks the arguments.
    start_key, pilot_key = jax.random.split(key)
    # `split` can give the keys that belong to the numbers 0 and 1.
    curvature_key = jax.random.fold_in(key, 2)
    original = whitening.Coordinates(jnp.zeros(model.dim), jnp.ones(model.dim))
    found = WarmUp(
        model=model,
        coordinates=original,
        starts=chains.start_positions(model, start_key, n_chains),
        settings=settings,
        pilot=None,
        batch_size=batch_size,
        cost=0,
        obstacle="",
    )
    new, cost = whitening.whiten(model, mode)
    found = found._replace(cost=cost)
    if new is None:
        obstacle = (
            f"the gradients of the {model.n_data} data do not span all "
            f"{model.dim} directions"
        )
        return found._replace(obstacle=obstacle)
    model = whitening.transformed(model, new)
    largest, more_cost = whitening.largest_curvature(
        model, jnp.zeros(model.dim), curvature_key
    )
    settings = choose(largest_curvature=largest)
    closeness = min(1.0, _MAX_DISTANCE / math.sqrt(largest))
    found = found._replace(
        model=model,
        coordinates=new,
        starts=closeness * found.starts,
        settings=settings,
        cost=cost + more_cost,
    )
    if not pilot:
        return found
    return _with_pilot(found, pilot_key, noise_budget, step_budget)


def run(
    key: jax.Array,
    found: WarmUp,
    *,
    n_steps: int,
    observe: chains.Observe = lambda position: position,
    thin: int = 1,
) -> Result:
    """Run the ray tracer after a warm-up.

    Args:
        key: Random key, not the one of the warm-up.
        found: The result of `warm_up`. The run ignores its obstacle. To
            continue an earlier run, replace the starts by the positions of its
            last states.
        n_steps: Number T of steps per chain.
        observe: Function of the position in the original coordinates whose
            value is kept.
        thin: Number of steps per kept value, a divisor of T. With full
            refreshes after K steps the run has T / K trajectories, rounded up,
            and keeps the value at the end of each.

    Returns:
        The draws, the cost with the warm-up, and the checks of the run.
    """
    chains.check_lengths(n_steps, thin)
    settings, model = found.settings, found.model
    direction_key, run_key = jax.random.split(key)
    kernel, block_length = steps.ray(model), 1000
    inputs = chains.batch_indices(model, found.batch_size)
    if settings.refresh == "full":
        kernel = _refreshed(kernel)
        inputs = _grouped(inputs, settings.n_steps)
        n_steps, thin = math.ceil(n_steps / settings.n_steps), 1
        block_length = math.ceil(block_length / settings.n_steps)
    states, trace = chains.run_chains(
        kernel,
        steps.RayState(found.starts, _directions(direction_key, found.starts)),
        steps.RayParams(settings.step_size, settings.strength),
        inputs,
        run_key,
        n_steps,
        observe=_in_original_coordinates(found, observe),
        thin=thin,
        block_length=block_length,
    )
    return Result(
        draws=trace.draws,
        cost=found.cost + trace.cost,
        warm_up=found,
        states=states,
        thermometer=trace.thermometer,
        diverged=trace.diverged,
    )


def choose_settings(
    noise_variance: float,
    *,
    dim: int,
    batch_size: int,
    noise_budget: float = 0.01,
    step_budget: float = 0.01,
    largest_curvature: float = 1.0,
) -> Settings:
    """Choose the step size and the refresh from the level of the noise.

    With the noise variance s = sigma_1^2 of one datum and the largest
    eigenvalue omega^2 of the Hessian of the loss at the mode the step size is

        h = min(2 B / s, (12 epsilon B / s)^(1/2), 2 epsilon_0^(1/2) / omega).

    The first bound keeps the friction gamma_n = s h / (2 B) of the noise at 1
    or below, the second one its heat, and the third one the error of the step
    size. Where the friction reaches 1, no refresh is needed. Otherwise a
    partial refresh in every step adds the missing friction 1 - gamma_n. This is
    the algorithm "The ray tracer with batches" of the ray tracer paper.

    With partial refreshes the steps change every variance of a normal posterior
    by at most the fraction omega^2 h^2 / 4, to leading order in h. This holds
    for unequal standard deviations too. It is not true for full refreshes, see
    `Settings`.

    Args:
        noise_variance: Variance sigma_1^2 of the score estimate from one datum,
            per coordinate. It is 0 for exact gradients.
        dim: Number D of parameters.
        batch_size: Even number B of data in a batch.
        noise_budget: The budget epsilon, between 0 and 1.
        step_budget: The budget epsilon_0, between 0 and 2/3.
        largest_curvature: The eigenvalue omega^2, which
            `whitening.largest_curvature` computes. For a normal posterior it is
            1 over the smallest variance.

    Returns:
        The settings.

    Raises:
        ValueError: If an argument has a value that is not allowed.
    """
    _check_ray(dim, step_budget)
    if batch_size < 2 or batch_size % 2:
        raise ValueError(f"need an even batch size: {batch_size=}")
    if not 0 < noise_budget < 1:
        raise ValueError(f"need 0 < noise_budget < 1: {noise_budget=}")
    if not 0 <= noise_variance < math.inf:
        raise ValueError(f"need a finite variance: {noise_variance=}")
    if not 0 < largest_curvature < math.inf:
        raise ValueError(f"need a positive curvature: {largest_curvature=}")

    ratio = noise_variance / batch_size
    step_size = 2 * math.sqrt(step_budget / largest_curvature)
    if ratio > 0:
        step_size = min(step_size, math.sqrt(12 * noise_budget / ratio))
    noise_friction = ratio * step_size / 2
    refresh, strength = "partial", 0.0
    if noise_friction > 1 - 1e-12:  # The equality can be lost by rounding.
        refresh, step_size, noise_friction = "none", 2 / ratio, 1.0
    else:
        strength = laws.refresh_strength(1 - noise_friction, step_size, dim)
    return Settings(
        step_size=step_size,
        noise_friction=noise_friction,
        refresh=refresh,
        strength=strength,
        n_steps=1,
        shift=laws.noise_excess(step_size, ratio, dim),
        largest_curvature=largest_curvature,
    )


def _check_ray(dim: int, step_budget: float) -> None:
    """Raise an error that names an argument with a wrong value."""
    if dim < 2:
        raise ValueError(f"the ray tracer needs two parameters: {dim=}")
    if not 0 < step_budget < 2 / 3:
        raise ValueError(f"need 0 < step_budget < 2/3: {step_budget=}")


def sample_tested(
    model: core.Model,
    key: jax.Array,
    *,
    n_steps: int,
    n_chains: int = 4,
    start: npt.ArrayLike | None = None,
    step_budget: float = 0.01,
    scheme: str = "dkd",
    jitter: float = 0.0,
    phase_length: int = 50,
    observe: chains.Observe = lambda position: position,
    thin: int = 1,
) -> adjusted.Result:
    """Draw from a posterior with exact gradients and a Metropolis test.

    Every trajectory starts with a new direction and makes a quarter turn, that
    is K = round(pi / (2 h)) steps. The step size begins at (6 epsilon_0)^(1/2).
    The warm-up runs trajectories without the test and halves the step until the
    mean of |W| in the second half of a phase is at most 1, where W is the
    energy error. The acceptance rate is then at least exp(-1). Tested
    trajectories follow, and their law is exact for every step size.

    The defaults suit posterior standard deviations near 1. If the data
    outnumber the parameters, `warm_up` finds such coordinates:

      found = raytrace.warm_up(model, key, batch_size=2, pilot=False)
      result = raytrace.sample_tested(
          found.model, ..., observe=found.coordinates.to_original
      )

    Args:
        model: The posterior, with at least two parameters.
        key: Random key.
        n_steps: Number T of trajectories per chain after the warm-up.
        n_chains: Number C of chains.
        start: Initial positions, see `chains.start_positions`.
        step_budget: The number epsilon_0 of the first step size, below 2/3.
        scheme: Order of the parts of a step, see `steps.trajectory`.
        jitter: Largest relative change w of the number of steps, below 1. The
            number is uniform between K - w K and K + w K. This helps if the
            standard deviations differ, because after a fixed number of steps a
            coordinate can be back at plus or minus its start.
        phase_length: Even number of trajectories in a phase of the warm-up.
        observe: Function of the position whose value is kept.
        thin: Number of trajectories per kept value, a divisor of T.

    Returns:
        The draws, the cost with the warm-up, and the checks of the run.

    Raises:
        ValueError: If an argument has a value that is not allowed.
        RuntimeError: If JAX is not in 64-bit mode, or if trajectories of 1023
            steps still have large energy errors.
    """
    chains.check_lengths(n_steps, thin)
    if phase_length < 2 or phase_length % 2:
        raise ValueError(f"need an even number: {phase_length=}")
    if not 0 <= jitter < 1:
        raise ValueError(f"need 0 <= jitter < 1: {jitter=}")
    _check_ray(model.dim, step_budget)
    start_key, warm_up_key, run_key = jax.random.split(key, 3)
    states: Any = chains.start_positions(model, start_key, n_chains, start)
    cost = 0
    if scheme == "kdk":
        score = functools.partial(steps.score_position, model)
        states = core.compiled(jax.vmap(score))(states)
        cost = n_chains * model.n_data
    states, step_size, phases_cost = _halve_step(
        steps.trajectory(model, scheme=scheme, test=False),
        states,
        math.sqrt(6 * step_budget),
        jitter,
        phase_length,
        warm_up_key,
    )
    return adjusted.run(
        model,
        steps.trajectory(model, scheme=scheme),
        states,
        run_key,
        step_size=step_size,
        lengths=quarter_turns(step_size, jitter),
        n_steps=n_steps,
        name="Ray tracer with a Metropolis test",
        warm_up_cost=cost + phases_cost,
        least_acceptance=math.exp(-_MAX_ERROR),
        observe=observe,
        thin=thin,
    )


def quarter_turns(step_size: float, jitter: float = 0.0) -> chains.Inputs:
    """Build inputs of trajectories that make a quarter turn on average.

    Args:
        step_size: Step h per coordinate.
        jitter: Relative half width w of the window of lengths, below 1.

    Returns:
        A function for the argument `inputs` of `chains.run_chains`. The number
        of steps is uniform between K - m and K + m with K = round(pi / (2 h)),
        at least 1, and m = floor(w K).
    """
    mean_steps = max(1, round(math.pi / 2 / step_size))
    width = math.floor(jitter * mean_steps)

    def inputs(key: jax.Array, n: int) -> steps.TrajectoryInputs:
        least, most = mean_steps - width, mean_steps + width
        return steps.TrajectoryInputs(
            jax.random.randint(key, (n,), least, most + 1)
        )

    return inputs


# --- Kernels ------------------------------------------------------------------


def _in_original_coordinates(
    found: WarmUp, observe: chains.Observe
) -> chains.Observe:
    """Let a function of theta act on positions x."""
    return lambda x: observe(found.coordinates.to_original(x))


def _directions(key: jax.Array, positions: jax.Array) -> jax.Array:
    """Draw a uniform direction for each position, shape (C, D)."""
    noise = jax.random.normal(key, positions.shape, positions.dtype)
    return jax.vmap(kicks.unit)(noise)


def _refreshed(kernel: core.Step) -> core.Step:
    """Build the kernel that makes K steps after a full refresh.

    Its inputs are the batches of the K steps, shape (K, B). It records the end
    of the trajectory.
    """

    def step(
        state: steps.RayState, params: Any, indices: jax.Array, key: jax.Array
    ) -> tuple[steps.RayState, core.Info]:
        direction_key, run_key = jax.random.split(key)
        noise = jax.random.normal(
            direction_key, state.direction.shape, state.direction.dtype
        )
        state, info = core.run(
            kernel,
            state._replace(direction=kicks.unit(noise)),
            params,
            indices,
            run_key,
            observe=lambda _: None,
        )
        heat = jnp.nanmean(jnp.asarray(info.thermometer))
        return state, core.Info(state.position, jnp.sum(info.cost), heat)

    return step


def _grouped(inputs: chains.Inputs, n_steps: int) -> chains.Inputs:
    """Collect the inputs of K successive steps into one."""

    def grouped(key: jax.Array, n: int) -> jax.Array:
        flat = inputs(key, n * n_steps)
        return flat.reshape(n, n_steps, *flat.shape[1:])

    return grouped


# --- Pilot run and guard ------------------------------------------------------


def _with_pilot(
    found: WarmUp, key: jax.Array, noise_budget: float, step_budget: float
) -> WarmUp:
    """Measure the noise, and set the step, the starts and the obstacle."""
    model = found.model
    choose = functools.partial(
        choose_settings,
        dim=model.dim,
        batch_size=found.batch_size,
        noise_budget=noise_budget,
        step_budget=step_budget,
        largest_curvature=found.settings.largest_curvature,
    )
    chain_key, noise_key = jax.random.split(key)
    positions = pilot_run.find_positions(
        model, chain_key, found.starts[0], choose(0.0).step_size
    )
    noise = pilot_run.measure_noise(model, noise_key, positions, noise_budget)
    eigenvalues = np.linalg.eigvalsh(noise.covariance)
    variance = float(eigenvalues.mean())
    settings = choose(variance)
    pilot = Pilot(
        noise_variance=variance,
        largest_excess=float(np.abs(eigenvalues / variance - 1).max()),
        allowed_excess=_allowed_excess(settings, noise_budget, noise.dilution),
        is_exact=noise.dilution == 0,
        n_gradients=noise.n_gradients,
    )
    obstacle = ""
    if not pilot.largest_excess <= pilot.allowed_excess:
        obstacle = (
            "the noise is not isotropic: along some direction its variance "
            f"deviates by {pilot.largest_excess:.2%}, allowed "
            f"{pilot.allowed_excess:.2%}"
        )
    n_chains = len(found.starts)
    chosen = np.linspace(0, len(positions) - 1, n_chains).round().astype(int)
    cost = pilot_run.N_STEPS * model.n_data + noise.n_gradients
    return found._replace(
        starts=positions[chosen],
        settings=settings,
        pilot=pilot,
        cost=found.cost + cost,
        obstacle=obstacle,
    )


def _allowed_excess(
    settings: Settings, noise_budget: float, dilution: float
) -> float:
    """Compute the largest anisotropy that keeps the variances in the budget.

    If the variance of the noise along a direction exceeds the average by the
    factor 1 + a, the variance of the position there changes by a Y, where Y is
    `laws.amplification`. So a = epsilon / Y is allowed. An eigenvalue 1 + a of
    a covariance appears at 1 + a + c (1 + a) / a in an estimate with the ratio
    c of parameters and gradients (Baik, Ben Arous and Peche, 2005).

    Args:
        settings: Step size and refresh, without full refreshes.
        noise_budget: The budget epsilon.
        dilution: The ratio c, 0 for the exact covariance.

    Returns:
        The largest value of `Pilot.largest_excess` that passes.
    """
    friction, refresh_friction = settings.noise_friction, 0.0
    if settings.refresh == "partial":
        refresh_friction = 1 - friction
    spike = noise_budget / laws.amplification(friction, refresh_friction)
    return spike + dilution * (1 + spike) / spike


# --- Warm-up of the tested version --------------------------------------------


def _halve_step(
    kernel: core.Step,
    states: Any,
    step_size: float,
    jitter: float,
    phase_length: int,
    key: jax.Array,
) -> tuple[Any, float, int]:
    """Halve the step until the energy errors in the bulk are at most 1.

    Only the second half of a phase counts, because the errors are much larger
    outside of the bulk (theorem "Starts at any distance", Online Appendix 1 of
    the ray tracer paper).

    Args:
        kernel: Kernel of `steps.trajectory` without the test.
        states: States of the C chains.
        step_size: First step size.
        jitter: See `quarter_turns`.
        phase_length: Even number of trajectories in a phase.
        key: Random key.

    Returns:
        The states, the step size, and the datum-gradients of all chains.
    """
    cost, mean_error = 0, math.nan
    while math.pi / 2 / step_size <= _MAX_STEPS:
        key, phase_key = jax.random.split(key)
        states, trace = chains.run_chains(
            _report_size(kernel),
            states,
            steps.TrajectoryParams(step_size),
            quarter_turns(step_size, jitter),
            phase_key,
            phase_length,
            observe=lambda _: (),
            block_length=phase_length // 2,
        )
        cost += trace.cost
        mean_error = float(trace.diagnostic[:, 1].mean())
        if mean_error <= _MAX_ERROR:
            return states, step_size, cost
        step_size /= 2
    raise RuntimeError(
        f"the energy error of a trajectory is still {mean_error:.3g} at the "
        f"step size {2 * step_size:.3g}. The posterior is not smooth, or its "
        "standard deviations are far from 1. Rescale the parameters"
    )


def _report_size(kernel: core.Step) -> core.Step:
    """Let a kernel report |W| instead of the energy error W."""

    def step(state: Any, params: Any, inputs: Any, key: jax.Array) -> Any:
        state, info = kernel(state, params, inputs, key)
        return state, info._replace(diagnostic=jnp.abs(info.diagnostic))

    return step
