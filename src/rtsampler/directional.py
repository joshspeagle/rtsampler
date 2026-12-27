# SPDX-License-Identifier: MIT
"""The directional thermostat, from a model to draws in one call.

`sample` runs the two algorithms of the thermostat paper for several chains. The
warm-up finds the step size from the curvature of the loss and from the noise of
the batches that the chains use anyway ("Automatic step size"). The run then
damps the velocity along the noise of each batch, so that the noise does not
heat the chain ("One step of the directional thermostat"). No Metropolis test
and no preconditioning are needed.

Typical usage example:

```python
result = directional.sample(model, key, n_steps=20_000, batch_size=16)
print(result)
result.draws  # Shape (4, 20000, D).
```

`warm_up` and `run` are the two parts of `sample`. The step size, the friction
and the states that `warm_up` returns can be used for other samplers too. With
`run` you can also repeat a run with a shorter step.
"""

from collections.abc import Callable
import functools
import math
from typing import Any, NamedTuple
import warnings

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt

from rtsampler import chains
from rtsampler import core
from rtsampler import diagnostics
from rtsampler import kicks
from rtsampler import steps

# The step rule: h (largest curvature)^(1/2) <= 0.4, the mean of the largest
# eigenvalue of the noise covariance at most 0.4, and a mean excess over the cap
# of at most 0.41 tanh(gamma h / 2).
_MAX_TURN = 0.4
_MAX_NOISE = 0.4
_MAX_EXCESS = 0.41
# The theorem "Automatic step" allows a larger excess. Its condition holds as
# long as the mean excess of a run is at most 4/3 of that bound. The mean square
# of the velocity in every direction is then in this band.
_EXCESS_MARGIN = 4 / 3
_VELOCITY_BAND = (0.716, 1.767)
# How a user repeats a run with half the step, for the advice of the checks.
_HALF_STEP = (
    "directional.run(model, key, result.warm_up, n_steps=..., step_factor=0.5)"
)
# Products with the Hessian in a power iteration that starts from a random
# direction, and in one that goes on from the last direction.
_N_PRODUCTS = 11
_N_MORE_PRODUCTS = 2
# Data in one batch of the model when a product uses a part of the data.
_DATA_AT_ONCE = 250
_CHECK_MARGIN = 10.0
# The default warm-up: the start is this factor times a draw from the prior, the
# descent has this many times the length of a phase, and a phase uses half as
# many data as there are, but has at least this many steps.
_START_SCALE = 0.1
_DESCENT_PHASES = 4
_MIN_PHASE_LENGTH = 1000
# A chain got lost in the descent if its loss at the end exceeds the smallest
# loss of all starts and ends by more than 2 D + N / 4, and by more than a
# quarter of the way that the best chain has covered.
# - In the bulk of the posterior the loss is about D / 2 above its minimum. The
#   last steps of the descent add noise that grows with N. After good descents
#   the losses of the chains differed by at most 0.4 D with a few thousand data,
#   and by at most 0.0006 N with 200,000 data.
# - Chains in different local minima of a network can differ by more than
#   2 D + N / 4, but they had less than 2% of a long way left.
# - Lost chains were at least 0.9 N above the best one, and they had at least
#   28% of the way left.
_LOST_PER_PARAMETER = 2.0
_LOST_PER_DATUM = 0.25
_LOST_PART = 0.25
# Largest length of a step in the second descent. With this length no chain got
# lost in 13 Poisson regressions with 60 to 1000 parameters. With the length 0.1
# chains still got lost in eight of them. The 4000 steps or more of a descent
# can go as far as 80, the length of a draw from a prior with 6400 parameters.
_SHORT_STEP = 0.02
_LOST_ADVICE = (
    "They did not find the bulk of the posterior, even with short steps. Make "
    "the descent longer (n_descent), or pass positions near the bulk as start."
)


class WarmUp(NamedTuple):
    """What a warm-up has found.

    Attributes:
        states: States of the C chains after the warm-up, with positions and
            velocities of the shape (C, D).
        params: Step size and friction, the same for all chains.
        check: The rule that restarts a chain from far away, or None. Its home
            is `states`, so its leaves have the leading axis C.
        batch_size: Number B of data in a batch.
        replace: Whether a half batch can contain a datum twice.
        cost: Datum-gradients of the warm-up, all chains together.
        step_sizes: Step sizes of the phases, and the final one.
        limit: The condition that limits the final step size: "curvature",
            "noise" (its largest eigenvalue) or "cut" (the excess over the cap).
        n_lost: Number of chains that got lost in each descent. It is (0,) after
            a normal descent and (2, 0) if two chains got lost and a second
            descent brought all of them to the bulk.
    """

    states: steps.ThermostatState
    params: steps.ThermostatParams
    check: steps.Check | None
    batch_size: int
    replace: bool
    cost: int
    step_sizes: tuple[float, ...]
    limit: str
    n_lost: tuple[int, ...] = ()


class Result(NamedTuple):
    """Draws and what the sampler says about them. ``print`` shows a verdict.

    Attributes:
        draws: The kept values, a NumPy array with the leading axes
            (C, T // thin), or a pytree of such arrays.
        cost: Datum-gradients of all chains together, warm-up included.
        warm_up: What the warm-up has found. The step size in its `params` is
            the one of the run.
        states: States of the chains after the last step.
        thermometer: Averages over the blocks of the run of the squared
            velocity along the noise, shape (C, n_blocks). They are 1 at the
            correct temperature.
        excess: Averages over the blocks of the excess of the noise over the
            cap, shape (C, n_blocks). The damping does not remove this part.
        excess_limit: The number 4/3 * 0.41 tanh(gamma h / 2). A mean excess up
            to this limit satisfies the condition of the theorem "Automatic
            step" of the thermostat paper. A larger one can be harmless.
        restarts: How often the check has restarted each chain, shape (C,).
        diverged: Whether a chain has values that are not finite, shape (C,).
        note: Remark on the choice of the sampler.
    """

    draws: Any
    cost: int
    warm_up: WarmUp
    states: steps.ThermostatState
    thermometer: npt.NDArray[np.float64]
    excess: npt.NDArray[np.float64]
    excess_limit: float
    restarts: npt.NDArray[np.int64]
    diverged: npt.NDArray[np.bool_]
    note: str = ""

    def findings(self) -> list[diagnostics.Finding]:
        """Check the run.

        Returns:
            The findings of `diagnostics.check_draws`, those on the thermometer,
            the excess and the restarts, and one on the descent if chains got
            lost in it.
        """
        heat = float(self.thermometer.mean())
        is_noiseless = math.isnan(heat) and not self.diverged.any()
        low, high = _VELOCITY_BAND
        n_restarts = int(self.restarts.sum())
        longer = "a longer warm-up (phase_length, n_phases)"
        wrong_size = "The velocity along the noise has the wrong size."
        findings = [
            *diagnostics.check_draws(self.draws),
            diagnostics.Finding(
                "thermometer",
                "the batches have no noise"
                if is_noiseless
                else f"{heat:.3f}, allowed {low} to {high}",
                is_noiseless or low <= heat <= high,
                f"{wrong_size} Use {longer} or half the step: {_HALF_STEP}.",
            ),
            self._check_excess(),
            diagnostics.Finding(
                "restarts",
                f"{n_restarts}",
                n_restarts == 0,
                "A chain has left the region of the warm-up and was restarted. "
                f"Use {longer}.",
            ),
        ]
        if any(self.warm_up.n_lost[-1:]):
            findings.append(
                diagnostics.Finding(
                    "descent",
                    f"{self.warm_up.n_lost[-1]} of {len(self.restarts)} chains "
                    "got lost",
                    False,
                    f"Chains got lost in the warm-up. {_LOST_ADVICE}",
                )
            )
        return findings

    def _check_excess(self) -> diagnostics.Finding:
        """Compare the mean excess with its limit.

        This check is cautious. A batch above the cap also supplies friction in
        the direction in which it heats, so a mean above the limit can be
        harmless. The result is then not clear, and a second run with half the
        step shows whether the variances depend on the step. The check fails
        only if the mean is not finite.

        Returns:
            The finding.
        """
        excess, error = _mean_and_error(self.excess)
        is_finite = math.isfinite(excess)
        repeat = f"Repeat the run with half the step: {_HALF_STEP}."
        advice = f"The noise of the batches is not finite. {repeat}"
        if is_finite:
            advice = (
                "Some batches have more noise than the damping removes. This "
                "can make the variances too large, or it can be harmless. "
                f"{repeat} Then compare the standard deviations. "
                f"Larger batches (batch_size={2 * self.warm_up.batch_size}) "
                "also help."
            )
        return diagnostics.Finding(
            "excess noise",
            f"{excess:.2g} +- {error:.1g}, limit {self.excess_limit:.2g}",
            is_finite,
            advice,
            is_clear=not is_finite or excess <= self.excess_limit,
        )

    def __str__(self) -> str:
        step_size, friction = self.warm_up.params
        reason = f"limited by the {self.warm_up.limit}"
        factor = step_size / self.warm_up.step_sizes[-1]
        if factor != 1:
            reason = f"{factor:.3g} times that of the warm-up"
        share = self.warm_up.cost / self.cost
        facts = [
            ("step size", f"{step_size:.4g}, {reason}"),
            ("friction", f"{friction:.4g}"),
            ("cost", f"{self.cost:.3g} datum-gradients, {share:.0%} warm-up"),
        ]
        if len(self.warm_up.n_lost) > 1:
            lost = f"{self.warm_up.n_lost[0]} of {len(self.restarts)} chains"
            facts.append(("descent", f"repeated, because {lost} got lost"))
        if step_size >= 1:
            facts.append(("restart rule", "none, it needs a step size below 1"))
        title = "Directional thermostat"
        if self.note:
            title = f"{self.note}\n{title}"
        return diagnostics.report(title, facts, self.findings())


def sample(
    model: core.Model,
    key: jax.Array,
    *,
    n_steps: int,
    batch_size: int,
    n_chains: int = 4,
    friction: float = 0.7,
    start: npt.ArrayLike | None = None,
    n_descent: int | None = None,
    n_phases: int = 5,
    phase_length: int | None = None,
    replace: bool = True,
    check: bool = True,
    curvature_data: int = 10_000,
    observe: chains.Observe = lambda position: position,
    thin: int = 1,
) -> Result:
    """Draw from a posterior with the directional thermostat.

    Args:
        model: The posterior. The defaults are meant for parameters with
            standard normal priors.
        key: Random key.
        n_steps: Number T of steps per chain after the warm-up.
        batch_size: Even number B >= 4 of data in a batch, for example 16.
        n_chains: Number C of chains, better at least 4, because the batches of
            all chains determine the step size.
        friction: Refresh friction gamma. For priors with the standard
            deviation a, use 0.7 / a.
        start: Initial positions, shape (C, D), or (D,) for all chains. They
            should lie near the bulk of the posterior. By default the chains
            start near the center of the prior and descend to the bulk.
        n_descent: Number of steps of this descent, see `warm_up`.
        n_phases: Number of warm-up phases.
        phase_length: Number R of steps in a warm-up phase. The default is
            N / (2 B), but at least 1000.
        replace: Whether a half batch can contain a datum twice. Without
            replacement the noise is smaller if B is not small against N.
        check: Whether to restart a chain that is very far away.
        curvature_data: Largest number of data for the curvature, see `warm_up`.
        observe: Function of the position whose value is kept in every step. By
            default all D parameters are kept, and in double precision they take
            8 C T D bytes.
        thin: Number of steps per kept value, a divisor of T.

    Returns:
        The draws, the cost with the warm-up, and the checks of the run.

    Raises:
        ValueError: If an argument has a value that is not allowed.
        FloatingPointError: If the warm-up meets values that are not finite.
    """
    chains.check_lengths(n_steps, thin)
    warm_up_key, run_key = jax.random.split(key)
    found = warm_up(
        model,
        warm_up_key,
        batch_size=batch_size,
        n_chains=n_chains,
        friction=friction,
        start=start,
        n_descent=n_descent,
        n_phases=n_phases,
        phase_length=phase_length,
        replace=replace,
        check=check,
        curvature_data=curvature_data,
    )
    return run(
        model, run_key, found, n_steps=n_steps, observe=observe, thin=thin
    )


def warm_up(
    model: core.Model,
    key: jax.Array,
    *,
    batch_size: int,
    n_chains: int = 4,
    friction: float = 0.7,
    start: npt.ArrayLike | None = None,
    n_descent: int | None = None,
    n_phases: int = 5,
    phase_length: int | None = None,
    replace: bool = True,
    check: bool = True,
    curvature_data: int = 10_000,
) -> WarmUp:
    """Find the step size while the chains move toward the posterior.

    By default every chain starts at a tenth of a draw from the prior and first
    makes 4 R steps of `chains.descend` toward the bulk of the posterior. The
    phases alone could not go so far. The step rule is about the accuracy at
    equilibrium, and far from the bulk, where the noise of the batches is much
    larger, it gives steps that are too small to arrive. A start of your own is
    not followed by a descent, so it should lie near the bulk.

    With hundreds of parameters and an exponential link a chain can get lost in
    the descent. This is so if its loss at the end is far above the smallest
    loss of all starts and ends, by more than 2 D + N / 4 and by more than a
    quarter of the way that the best chain has covered. All chains then repeat
    the descent with steps of at most the length 0.02, and the report says so.
    If chains get lost again, there is a warning, and the run fails a check. The
    comparison takes two values of the loss of all data per chain.

    Every chain then draws R batches at its position. Before each phase, and
    once more before the run, `largest_step` gives the step size from the last R
    batches of all chains and from the largest curvature at the position of the
    first chain. A phase makes R steps. All chains share the step size.

    The last step size is the automatic step of the thermostat paper. For normal
    posteriors whose noise does not depend on the position, the theorem
    "Automatic step" says how long a step can be so that every variance stays
    between 0.716 and 1.267 times its true value. The probability that the
    warm-up picks a longer step depends on the posterior. For the posteriors of
    the paper it is at most 4.5 percent with four chains, and up to 47 percent
    with one, which can miss the few batches with a large noise.

    The curvature before the first phase and before the run is that of the
    function `curvature`. The phases in between need only a rough value, because
    the motion becomes unstable at 25 times the curvature that the step rule
    allows. They continue the power iteration from its last direction with two
    products at the present position.

    If there are more than `curvature_data` data, all products use the same
    random part of the data of that size, and count its likelihood N / n times
    for n data. This is enough, because with so many data the noise of the
    batches limits the step, and the motion becomes unstable only at 25 times
    the curvature that the step rule allows.

    The check restarts a chain at its last state of the warm-up if
    |x|^2 + |v|^2 exceeds ten times the largest value in the last phase. The
    theorem about this rule, see `steps.Check`, needs a step size below 1.
    Larger steps occur if posterior standard deviations exceed 2.5. They have no
    such check, and it is better to rescale the parameters.

    Args:
        model: The posterior.
        key: Random key.
        batch_size: Even number B >= 4 of data in a batch.
        n_chains: Number C of chains.
        friction: Refresh friction gamma.
        start: Initial positions, see `sample`.
        n_descent: Number of steps of a descent. The default is 4 R, or 0 if
            `start` is given.
        n_phases: Number of phases.
        phase_length: Number R of steps in a phase. The default is N / (2 B),
            but at least 1000.
        replace: Whether a half batch can contain a datum twice.
        check: Whether to set up the check, if the step size is below 1.
        curvature_data: Largest number of data for the curvature. Choose a
            larger one if a few data have a much larger curvature than the
            others.

    Returns:
        The states, the step size and the cost. The cost per chain is B for each
        step of a descent, and R B for the batches before the first phase and
        for each phase. With n, the smaller one of N and `curvature_data`, the
        curvature costs 22 n before the first phase and before the run, and 4 n
        before each phase in between. With five phases this is 60 n for all
        chains together. As everywhere in this package the cost counts
        gradients, not values of the loss.

    Raises:
        ValueError: If an argument has a value that is not allowed.
        FloatingPointError: If the warm-up meets values that are not finite.
    """
    _check_arguments(batch_size, friction, n_phases)
    phase_length, n_descent = _lengths(
        model.n_data, batch_size, start is None, phase_length, n_descent
    )
    n_keys = 2 * n_phases + 4
    keys = iter(jax.random.split(key, n_keys))
    # `split` can give the keys that belong to the numbers below n_keys.
    part_key, first_key, second_key = (
        jax.random.fold_in(key, n_keys + number) for number in range(3)
    )

    part = _choose_part(part_key, model, curvature_data)
    measure = _Measurements(model, batch_size, phase_length, replace, part)
    positions = chains.start_positions(
        model, next(keys), n_chains, start, scale=_START_SCALE
    )
    positions, n_lost = measure.descend(
        positions, (first_key, second_key), n_descent
    )
    velocities = jax.random.normal(next(keys), positions.shape, positions.dtype)
    states = steps.ThermostatState(positions, velocities)
    eigenvalues = measure.at_rest(positions, next(keys))
    sizes = (positions**2 + velocities**2).sum(1)
    step_sizes: list[float] = []
    for phase in range(n_phases + 1):
        if phase > 0:
            params = steps.ThermostatParams(step_sizes[-1], friction)
            states, (eigenvalues, sizes) = measure.phase(
                states, params, next(keys)
            )
        largest = measure.curvature(
            states.position[0], next(keys), restart=phase in (0, n_phases)
        )
        step_size, limit = largest_step(
            largest, eigenvalues.reshape(-1, 3), friction
        )
        step_sizes.append(step_size)

    if any(n_lost[-1:]):
        warnings.warn(
            f"{n_lost[-1]} of {n_chains} chains got lost in the descent of the "
            f"warm-up. {_LOST_ADVICE}",
            RuntimeWarning,
            stacklevel=2,
        )
    has_check = check and step_size < 1
    return WarmUp(
        states=states,
        params=steps.ThermostatParams(step_size, friction),
        check=_far_away(states, sizes, step_size) if has_check else None,
        batch_size=batch_size,
        replace=replace,
        cost=measure.cost,
        step_sizes=tuple(step_sizes),
        limit=limit,
        n_lost=n_lost,
    )


def run(
    model: core.Model,
    key: jax.Array,
    found: WarmUp,
    *,
    n_steps: int,
    step_factor: float = 1.0,
    observe: chains.Observe = lambda position: position,
    thin: int = 1,
) -> Result:
    """Run the directional thermostat after a warm-up.

    Args:
        model: The posterior.
        key: Random key, not the one of the warm-up.
        found: The result of `warm_up`. To continue an earlier run, replace its
            states by those of the earlier `Result`.
        n_steps: Number T of steps per chain.
        step_factor: The run uses this multiple of the step size of the warm-up,
            at most 1. A second run with 0.5 shows whether the variances depend
            on the step.
        observe: Function of the position whose value is kept in every step.
        thin: Number of steps per kept value, a divisor of T.

    Returns:
        The draws, the cost with the warm-up, and the checks of the run.

    Raises:
        ValueError: If an argument has a value that is not allowed.
    """
    if not 0 < step_factor <= 1:
        raise ValueError(f"need 0 < step_factor <= 1: {step_factor=}")
    step_size, friction = found.params
    step_size *= step_factor
    found = found._replace(params=steps.ThermostatParams(step_size, friction))
    n_chains = found.states.position.shape[0]
    rules = found.check
    if rules is not None:
        rules = rules._replace(level=jnp.full(n_chains, rules.level))
    batches, variance_factor = _batches(model, found.batch_size, found.replace)
    (states, _, restarts), trace = chains.run_chains(
        _restarting_step(model, variance_factor),
        (found.states, rules, jnp.zeros(n_chains, int)),
        found.params,
        chains.batch_indices(model, found.batch_size, batches),
        key,
        n_steps,
        observe=observe,
        thin=thin,
    )
    limit = _MAX_EXCESS * math.tanh(friction * step_size / 2)
    return Result(
        draws=trace.draws,
        cost=found.cost + trace.cost,
        warm_up=found,
        states=states,
        thermometer=trace.thermometer,
        excess=trace.diagnostic,
        excess_limit=_EXCESS_MARGIN * limit,
        restarts=np.asarray(restarts, dtype=np.int64),
        diverged=trace.diverged,
    )


def curvature(
    model: core.Model, position: jax.Array, key: jax.Array
) -> jax.Array:
    """Estimate the largest absolute curvature of the loss at a position.

    With the Hessian H of the loss and a random direction u the estimate is
    |H^11 u| / |H^10 u|. It is never larger than the true value (lemma "Power
    iteration", Online Appendix 1 of the thermostat paper). It takes eleven
    products of H with a vector, each of which counts as two gradients of all
    data.

    Args:
        model: The posterior.
        position: Parameters x, shape (D,).
        key: Random key for the direction.

    Returns:
        The estimate, a scalar.
    """
    direction = jax.random.normal(key, position.shape, position.dtype)
    gradient = jax.grad(model.loss)
    return _power_iteration(gradient, position, direction, _N_PRODUCTS)[0]


def noise_eigenvalues(
    batch: core.Batch, variance_factor: float = 1.0
) -> jax.Array:
    """Measure the noise of one batch at the step size 1.

    The covariance of the noise in a kick grows as h^2, so the values for a step
    h are h^2 times these.

    Args:
        batch: Score estimates of a batch of even size B >= 4.
        variance_factor: As in `steps.directional`.

    Returns:
        The largest eigenvalues of the estimates Z_1 and Z_2 from the two halves
        (see `kicks.damping_weights`) and of their mean, shape (3,).
    """
    gram = kicks.centered_gram(batch)
    batch_size = gram.shape[0]
    half = batch_size // 2
    scale = 2 * variance_factor / (batch_size * (batch_size - 2))
    own = jnp.stack([gram[:half, :half], gram[half:, half:]])
    halves = jnp.linalg.eigvalsh(own)[:, -1]
    both = jnp.linalg.eigvalsh(gram)[-1] / 2
    return scale * jnp.append(halves, both)


def largest_step(
    largest_curvature: float, eigenvalues: npt.ArrayLike, friction: float
) -> tuple[float, str]:
    """Find the largest step size that keeps the noise under control.

    The theorem "Step rule" of the thermostat paper asks for three conditions.
    The averages run over batches, and l_1, l_2 and l are the three numbers of
    `noise_eigenvalues`:

        h <= 0.4 (largest curvature)^(-1/2),
        h^2 mean(l) <= 0.4,
        mean(max(h^2 l_a - 3/2, 0)) <= 0.41 tanh(gamma h / 2).

    The first one resolves the motion, the second one limits the noise that a
    step has to remove, and the third one limits the excess over the cap, so
    that the refresh alone can remove it. Each holds up to a largest h.

    Args:
        largest_curvature: Estimate of the largest curvature of the loss.
        eigenvalues: Results of `noise_eigenvalues`, shape (n_batches, 3).
        friction: Refresh friction gamma.

    Returns:
        The step size, and which condition limits it: "curvature", "noise" or
        "cut".

    Raises:
        FloatingPointError: If the curvature is not positive and finite, or if
            an eigenvalue is not finite.
    """
    values = np.asarray(eigenvalues, dtype=np.float64)
    if not (0 < largest_curvature < math.inf and np.isfinite(values).all()):
        raise FloatingPointError(
            "cannot choose a step, because the loss has no finite and nonzero "
            f"derivatives at the current positions: {largest_curvature=}, "
            f"finite noise in {np.isfinite(values).all(1).mean():.0%} of the "
            "batches"
        )
    noise = float(values[:, 2].mean())
    bounds = {
        "curvature": _MAX_TURN / math.sqrt(largest_curvature),
        "noise": math.sqrt(_MAX_NOISE / noise) if noise > 0 else math.inf,
    }
    limit = min(bounds, key=lambda name: bounds[name])

    def is_allowed(step_size: float) -> bool:
        excess = np.maximum(step_size**2 * values[:, :2] - kicks.CUT, 0).mean()
        bound = _MAX_EXCESS * math.tanh(friction * step_size / 2)
        return bool(excess <= bound)

    low, high = 0.0, bounds[limit]
    if is_allowed(high):
        return high, limit
    while low < (middle := (low + high) / 2) < high:
        low, high = (middle, high) if is_allowed(middle) else (low, middle)
    return low, "cut"


class _Measurements:
    """The compiled functions of a warm-up, and what they remember.

    This is the count of the gradients and the last direction of the power
    iteration.

    Attributes:
        cost: Datum-gradients that were evaluated so far, all chains together.
    """

    def __init__(
        self,
        model: core.Model,
        batch_size: int,
        phase_length: int,
        replace: bool,
        part: jax.Array | None,
    ) -> None:
        """Prepare the functions. They are compiled at their first call.

        Args:
            model: The posterior.
            batch_size: Number B of data in a batch.
            phase_length: Number R of batches per chain in a measurement.
            replace: Whether a half batch can contain a datum twice.
            part: Indices of the data for the curvature, or None for all data.
        """
        batches, variance_factor = _batches(model, batch_size, replace)
        gradient, n_used = jax.grad(model.loss), model.n_data
        if part is not None:
            gradient, n_used = _gradient_from_part(model, part), part.size
        self.cost = 0
        self._model = model
        self._batch_size = batch_size
        self._batches_cost = phase_length * batch_size
        self._product_cost = 2 * n_used
        self._direction = jnp.full(model.dim, jnp.nan)
        measured_step = _measured_step(model, variance_factor)

        def draw(key: jax.Array) -> jax.Array:
            return batches(key, phase_length, model.n_data, batch_size)

        def at_rest(position: jax.Array, key: jax.Array) -> jax.Array:
            return jax.lax.map(
                lambda indices: noise_eigenvalues(
                    model.batch(position, indices), variance_factor
                ),
                draw(key),
            )

        def phase(state: Any, params: Any, key: jax.Array) -> Any:
            step_key, batch_key = jax.random.split(key)
            state, info = core.run(
                measured_step, state, params, draw(batch_key), step_key
            )
            return state, info.record

        self._at_rest = core.compiled(jax.vmap(at_rest))
        self._phase = core.compiled(jax.vmap(phase, (0, None, 0)))
        self._iterate = core.compiled(
            functools.partial(_power_iteration, gradient)
        )
        self._losses = core.compiled(functools.partial(jax.lax.map, model.loss))

    def descend(
        self,
        starts: jax.Array,
        keys: tuple[jax.Array, jax.Array],
        n_steps: int,
    ) -> tuple[jax.Array, tuple[int, ...]]:
        """Make `chains.descend`, and repeat it if chains get lost.

        Args:
            starts: Initial positions, shape (C, D).
            keys: Random keys of the first and the second descent.
            n_steps: Number of steps of a descent. If it is 0, the chains stay.

        Returns:
            The new positions, and the number of lost chains for each descent.
        """
        positions = starts
        n_lost: tuple[int, ...] = ()
        if n_steps == 0:
            return positions, n_lost
        first = np.asarray(self._losses(starts), np.float64)
        for key, max_length in zip(keys, (None, _SHORT_STEP), strict=True):
            self.cost += starts.shape[0] * n_steps * self._batch_size
            positions = chains.descend(
                self._model,
                key,
                starts,
                batch_size=self._batch_size,
                n_steps=n_steps,
                max_length=max_length,
            )
            last = np.asarray(self._losses(positions), np.float64)
            lost = _find_lost(first, last, self._model.dim, self._model.n_data)
            n_lost = (*n_lost, int(lost.sum()))
            if not lost.any():
                break
        return positions, n_lost

    def at_rest(self, positions: jax.Array, key: jax.Array) -> jax.Array:
        """Evaluate R batches at fixed positions, shape (C, R, 3)."""
        n_chains = positions.shape[0]
        self.cost += n_chains * self._batches_cost
        return self._at_rest(positions, jax.random.split(key, n_chains))

    def phase(
        self,
        states: steps.ThermostatState,
        params: steps.ThermostatParams,
        key: jax.Array,
    ) -> tuple[steps.ThermostatState, tuple[jax.Array, jax.Array]]:
        """Make R steps.

        Returns:
            The new states, the eigenvalues of all batches, shape (C, R, 3), and
            |x|^2 + |v|^2 after each step, shape (C, R).
        """
        n_chains = states.position.shape[0]
        self.cost += n_chains * self._batches_cost
        return self._phase(states, params, jax.random.split(key, n_chains))

    def curvature(
        self, position: jax.Array, key: jax.Array, *, restart: bool
    ) -> float:
        """Estimate the largest absolute curvature of the loss at a position.

        Args:
            position: Parameters x, shape (D,).
            key: Random key, used for a restart.
            restart: Whether to start the power iteration from a random
                direction, as the function `curvature` does. Otherwise it goes
                on from its last direction.

        Returns:
            The estimate.
        """
        n_products = _N_MORE_PRODUCTS
        if restart:
            n_products = _N_PRODUCTS
            self._direction = jax.random.normal(
                key, position.shape, position.dtype
            )
        self.cost += n_products * self._product_cost
        largest, self._direction = self._iterate(
            position, self._direction, n_products
        )
        return float(largest)


def _choose_part(
    key: jax.Array, model: core.Model, curvature_data: int
) -> jax.Array | None:
    """Draw the data for the curvature, or return None if all are used."""
    if curvature_data < 1:
        raise ValueError(f"need at least one datum: {curvature_data=}")
    if model.n_data <= curvature_data:
        return None
    shape = (curvature_data,)
    return jax.random.choice(key, model.n_data, shape, replace=False)


def _gradient_from_part(
    model: core.Model, part: jax.Array
) -> Callable[[jax.Array], jax.Array]:
    """Build the gradient of a loss that uses only some of the data.

    This loss is the negative log prior plus N / n times the negative log
    likelihood of n data. The score estimate from one datum contains the prior
    once and the likelihood of the datum N times, so the gradient is minus the
    mean of the n estimates.

    The data are evaluated in groups. Some models form the matrix of the
    estimates of a batch, which then stays small.

    Args:
        model: The posterior.
        part: Indices of n different data, shape (n,).

    Returns:
        A function that maps a position to the gradient, both with the shape
        (D,). It costs n datum-gradients.
    """
    size = part.size
    n_grouped = size - size % _DATA_AT_ONCE
    groups = part[:n_grouped].reshape(-1, _DATA_AT_ONCE)

    def gradient(position: jax.Array) -> jax.Array:
        def add_up(indices: jax.Array) -> jax.Array:
            weights = jnp.full(indices.size, -1 / size, position.dtype)
            return model.batch(position, indices).rmv(weights)

        total = jax.lax.map(add_up, groups).sum(0)
        if n_grouped < size:
            total += add_up(part[n_grouped:])
        return total

    return gradient


def _power_iteration(
    gradient: Callable[[jax.Array], jax.Array],
    position: jax.Array,
    direction: jax.Array,
    n_products: int | jax.Array,
) -> tuple[jax.Array, jax.Array]:
    """Multiply a vector u several times with the Hessian H of a loss.

    Args:
        gradient: The gradient of the loss.
        position: Parameters x, shape (D,).
        direction: The vector u, shape (D,).
        n_products: Number k >= 1 of products.

    Returns:
        The ratio |H^k u| / |H^(k-1) u|, and the unit vector along H^k u with
        the shape (D,).
    """

    def multiply(vector: jax.Array) -> jax.Array:
        return jax.jvp(gradient, (position,), (vector,))[1]

    def body(_: Any, vector: jax.Array) -> jax.Array:
        return kicks.unit(multiply(vector))

    vector = jax.lax.fori_loop(0, n_products - 1, body, kicks.unit(direction))
    product = multiply(vector)
    ratio = jnp.linalg.norm(product)
    return ratio, product / ratio


def _measured_step(model: core.Model, variance_factor: float) -> core.Step:
    """Build the kernel of a warm-up phase.

    It is `steps.directional`, but it records the noise of the batch and the
    size of the state. The kernel evaluates its batch once. The function `batch`
    keeps a reference to it, so the noise costs no further gradient.
    """
    evaluated: list[core.Batch] = []

    def batch(position: jax.Array, indices: jax.Array) -> core.Batch:
        evaluated.append(model.batch(position, indices))
        return evaluated[-1]

    kernel = steps.directional(
        model._replace(batch=batch), variance_factor=variance_factor
    )

    def step(
        state: Any, params: Any, indices: jax.Array, key: jax.Array
    ) -> Any:
        state, info = kernel(state, params, indices, key)
        noise = noise_eigenvalues(evaluated.pop(), variance_factor)
        size = (state.position**2 + state.velocity**2).sum()
        return state, info._replace(record=(noise, size))

    return step


def _restarting_step(model: core.Model, variance_factor: float) -> core.Step:
    """Build the kernel of a run.

    Its state is a tuple of the state of `steps.directional`, the check of this
    chain or None, and the number of restarts so far.
    """

    def step(
        carry: Any, params: Any, indices: jax.Array, key: jax.Array
    ) -> tuple[Any, core.Info]:
        state, check, restarts = carry
        kernel = steps.directional(
            model, variance_factor=variance_factor, check=check
        )
        if check is not None:
            restarts += steps.check_acts(check, state, params.step_size)
        state, info = kernel(state, params, indices, key)
        return (state, check, restarts), info

    return step


def _mean_and_error(blocks: npt.NDArray[np.float64]) -> tuple[float, float]:
    """Average the block means of all chains.

    Returns:
        The average, and its standard error from the scatter of the block means.
        The error is NaN if there is only one block.
    """
    mean = float(blocks.mean())
    if blocks.size < 2:
        return mean, math.nan
    return mean, float(blocks.std(ddof=1)) / math.sqrt(blocks.size)


def _check_arguments(batch_size: int, friction: float, n_phases: int) -> None:
    """Raise an error that names an argument with a wrong value."""
    if batch_size % 2 or batch_size < 4:
        raise ValueError(f"need an even batch size >= 4: {batch_size=}")
    if not 0 < friction < math.inf:
        raise ValueError(f"friction must be positive: {friction=}")
    if n_phases < 0:
        raise ValueError(f"the number of phases is negative: {n_phases=}")


def _lengths(
    n_data: int,
    batch_size: int,
    is_default_start: bool,
    phase_length: int | None,
    n_descent: int | None,
) -> tuple[int, int]:
    """Choose the lengths that the caller has left open, see `warm_up`.

    Returns:
        The number of steps of a phase, and that of the descent.
    """
    if phase_length is None:
        half = math.ceil(n_data / (2 * batch_size))
        phase_length = max(_MIN_PHASE_LENGTH, half)
    if n_descent is None:
        n_descent = _DESCENT_PHASES * phase_length if is_default_start else 0
    if phase_length < 1:
        raise ValueError(f"a phase needs at least one step: {phase_length=}")
    if n_descent < 0:
        raise ValueError(f"the number of steps is negative: {n_descent=}")
    return phase_length, n_descent


def _batches(
    model: core.Model, batch_size: int, replace: bool
) -> tuple[Callable[[jax.Array, int, int, int], jax.Array], float]:
    """Choose how batches are drawn, and the variance factor of the damping."""
    if replace:
        return core.independent_batches, 1.0
    return core.split_halves, 1 - batch_size / (2 * model.n_data)


def _find_lost(
    first: npt.NDArray[np.float64],
    last: npt.NDArray[np.float64],
    dim: int,
    n_data: int,
) -> npt.NDArray[np.bool_]:
    """Find the chains that got lost in a descent.

    Args:
        first: Losses L at the starts of the C chains, shape (C,).
        last: Losses at the ends, shape (C,).
        dim: Number D of parameters.
        n_data: Number N of data.

    Returns:
        Whether the loss at the end is far above the smallest of all losses, or
        not a number, shape (C,).
    """
    best = np.fmin.reduce([*first, *last])
    allowed = max(
        _LOST_PER_PARAMETER * dim + _LOST_PER_DATUM * n_data,
        _LOST_PART * (np.fmin.reduce(first) - best),
    )
    return ~(last - best <= allowed)


def _far_away(
    states: steps.ThermostatState, sizes: jax.Array, step_size: float
) -> steps.Check:
    """Set the level of the check from the values of |x|^2 + |v|^2 so far."""
    largest = float(jnp.max(sizes))
    level = _CHECK_MARGIN * largest / math.log(1 / step_size) ** 1.5
    return steps.Check(level, states)
