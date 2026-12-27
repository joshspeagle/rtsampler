# SPDX-License-Identifier: MIT
"""Published samplers with exact gradients and a Metropolis test.

`hmc` and `mala` are kernels, special cases of `steps.trajectory`. `sample_mams`
and `sample_nuts` are complete samplers with the tuning that their authors
published. All of them count gradients in the same way as the other samplers of
the package, and all need the 64-bit mode of JAX.

Typical usage example:

```python
result = adjusted.sample_nuts(model, key, n_steps=1000)
print(result)
```

`sample_nuts` needs the package NumPyro, which `rtsampler` does not install.
"""

from collections.abc import Callable
import functools
import importlib
import math
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt

from rtsampler import chains
from rtsampler import core
from rtsampler import diagnostics
from rtsampler import steps

# Constants of dual averaging in the notation of Hoffman and Gelman (2014).
_SHRINKAGE = 0.05
_DELAY = 10.0
_DECAY = 0.75
# MAMS: the first step and the first length of a trajectory per coordinate, and
# its length relative to the time between two independent draws.
_FIRST_STEP = 0.2
_FIRST_LENGTH = 1.0
_LENGTH_FACTOR = 0.3
# NUTS stops at the same number of steps, 2^10 - 1.
_MAX_STEPS = 1023
# NumPyro stops a trajectory at this energy error and calls it divergent.
_MAX_ERROR = 1000.0


class Result(NamedTuple):
    """Draws and the tuning of a sampler. ``print`` shows a verdict.

    Attributes:
        name: Name of the sampler.
        draws: The kept values, a NumPy array with the leading axes
            (C, T // thin), or a pytree of such arrays.
        cost: Datum-gradients of all chains together, warm-up included.
        warm_up_cost: The part of the warm-up.
        step_size: Step size of each chain, shape (C,).
        mean_steps: Average number of steps in a trajectory after the warm-up.
        acceptance: Mean acceptance probability of each chain, shape (C,).
        least_acceptance: Smallest acceptance probability that the tuning
            should give.
        n_failures: Number of trajectories of each chain after the warm-up
            with an energy error above 1000 or not a number, shape (C,). NUTS
            calls them divergent.
        diverged: Whether a chain has values that are not finite, shape (C,).
    """

    name: str
    draws: Any
    cost: int
    warm_up_cost: int
    step_size: npt.NDArray[np.float64]
    mean_steps: float
    acceptance: npt.NDArray[np.float64]
    least_acceptance: float
    n_failures: npt.NDArray[np.int64]
    diverged: npt.NDArray[np.bool_]

    def findings(self) -> list[diagnostics.Finding]:
        """Check the run.

        Returns:
            The findings of `diagnostics.check_draws`, and those on the
            acceptance and on failed trajectories.
        """
        lowest = float(self.acceptance.min())
        return [
            *diagnostics.check_draws(self.draws),
            diagnostics.Finding(
                "acceptance",
                f"{lowest:.2f} or more, allowed {self.least_acceptance:.2f}",
                lowest >= self.least_acceptance,
                "The step size does not suit the region of the run. Use a "
                "longer warm-up (phase_length, or n_warm_up for NUTS).",
            ),
            diagnostics.Finding(
                "failed paths",
                f"{int(self.n_failures.sum())}",
                not self.n_failures.any(),
                "The posterior has narrow regions that the step size does not "
                "resolve. Use a higher target_acceptance or rescale the "
                "parameters.",
            ),
        ]

    def __str__(self) -> str:
        low, high = self.step_size.min(), self.step_size.max()
        size = f"{low:.4g}" if low == high else f"{low:.4g} to {high:.4g}"
        share = self.warm_up_cost / self.cost
        facts = [
            ("step size", size),
            ("steps", f"{self.mean_steps:.1f} per trajectory"),
            ("cost", f"{self.cost:.3g} datum-gradients, {share:.0%} warm-up"),
        ]
        return diagnostics.report(self.name, facts, self.findings())


def hmc(model: core.Model) -> core.Step:
    """Build Hamiltonian Monte Carlo with a full refresh per trajectory.

    Args:
        model: The posterior.

    Returns:
        The kernel `steps.trajectory` with a Gaussian velocity and steps that
        begin and end with half a kick. Its state is a `steps.ScoredPosition`.
    """
    return steps.trajectory(model, dynamics="hamiltonian", scheme="kdk")


def mala(model: core.Model) -> core.Step:
    """Build the Metropolis-adjusted Langevin algorithm.

    It is `hmc` with one step. The proposal is x + h^2 / 2 s(x) + h xi, so the
    step of Langevin dynamics in time is h^2 / 2.

    Args:
        model: The posterior.

    Returns:
        The kernel. Its state is a `steps.ScoredPosition` and its parameters are
        `steps.TrajectoryParams`. It ignores the values of its inputs, for which
        `uniform_lengths(1)` can be used.
    """
    kernel = hmc(model)

    def step(state: Any, params: Any, inputs: Any, key: jax.Array) -> Any:
        del inputs  # Every trajectory has one step.
        return kernel(state, params, steps.TrajectoryInputs(1), key)

    return step


def uniform_lengths(mean_steps: float) -> chains.Inputs:
    """Build inputs of trajectories with random numbers of steps.

    The number K is uniform on 1, 2, ..., up to about twice its mean. The
    largest value has a smaller probability, such that the mean is exact. This
    is the law of MAMS (Robnik, Cohn-Gordon and Seljak, 2025).

    Args:
        mean_steps: Mean of K, from 1 to 511.

    Returns:
        A function for the argument `inputs` of `chains.run_chains`.

    Raises:
        ValueError: If the mean is not between 1 and 511.
    """
    if not 1 <= mean_steps <= _MAX_STEPS // 2:
        raise ValueError(
            f"need a mean between 1 and {_MAX_STEPS // 2}: {mean_steps=}"
        )

    def inputs(key: jax.Array, n: int) -> steps.TrajectoryInputs:
        uniform = jax.random.uniform(key, (n,))
        return steps.TrajectoryInputs(_n_steps(uniform, mean_steps))

    return inputs


def report_acceptance(step: core.Step) -> core.Step:
    """Let a kernel report acceptance probabilities instead of energy errors.

    Args:
        step: A kernel of `steps.trajectory` with the test.

    Returns:
        The same kernel, but `core.Info.diagnostic` is min(1, exp(-W)), and 0 if
        W is not a number. Its average over a run is the acceptance rate.
    """

    def reporting(state: Any, params: Any, inputs: Any, key: jax.Array) -> Any:
        state, info = step(state, params, inputs, key)
        rate = jnp.exp(-jnp.maximum(info.diagnostic, 0.0))
        rate = jnp.where(jnp.isnan(rate), 0.0, rate)
        return state, info._replace(diagnostic=rate)

    return reporting


def run(
    model: core.Model,
    kernel: core.Step,
    states: Any,
    key: jax.Array,
    *,
    step_size: float,
    lengths: chains.Inputs,
    n_steps: int,
    name: str = "Trajectories with a Metropolis test",
    warm_up_cost: int = 0,
    least_acceptance: float = 0.5,
    observe: chains.Observe = lambda position: position,
    thin: int = 1,
) -> Result:
    """Run a kernel with a Metropolis test at a fixed step size.

    Args:
        model: The posterior.
        kernel: Kernel of `steps.trajectory` with the test, for example `hmc`.
        states: States of the C chains, with the leading axis C.
        key: Random key.
        step_size: Step h per coordinate.
        lengths: Inputs of the kernel, for example `uniform_lengths`.
        n_steps: Number T of trajectories per chain.
        name: Name of the sampler for the summary.
        warm_up_cost: Datum-gradients that were used before.
        least_acceptance: Smallest acceptance rate that passes the check.
        observe: Function of the position whose value is kept.
        thin: Number of trajectories per kept value, a divisor of T.

    Returns:
        The draws, the cost and the checks of the run.
    """
    n_chains = jax.tree.leaves(states)[0].shape[0]
    (_, n_failures), trace = chains.run_chains(
        _count_failures(kernel),
        (states, jnp.zeros(n_chains, int)),
        steps.TrajectoryParams(step_size),
        lengths,
        key,
        n_steps,
        observe=observe,
        thin=thin,
    )
    return Result(
        name=name,
        draws=trace.draws,
        cost=warm_up_cost + trace.cost,
        warm_up_cost=warm_up_cost,
        step_size=np.full(n_chains, step_size),
        mean_steps=trace.cost / (model.n_data * n_chains * n_steps),
        acceptance=trace.diagnostic.mean(1),
        least_acceptance=least_acceptance,
        n_failures=np.asarray(n_failures, np.int64),
        diverged=trace.diverged,
    )


def sample_mams(
    model: core.Model,
    key: jax.Array,
    *,
    n_steps: int,
    n_chains: int = 4,
    start: npt.ArrayLike | None = None,
    phase_length: int = 200,
    target_acceptance: float = 0.9,
    observe: chains.Observe = lambda position: position,
    thin: int = 1,
) -> Result:
    """Run adjusted microcanonical HMC (MAMS) with its own tuning.

    The sampler of Robnik, Cohn-Gordon and Seljak (2025) moves at constant speed
    with steps that begin and end with half a kick, and with the random lengths
    of `uniform_lengths`. The warm-up follows their Section 6. Dual averaging
    finds the step for an acceptance rate of 0.9 while a trajectory has the
    length 1 per coordinate. The length then becomes 0.3 times the time between
    two independent draws, with the harmonic mean over all parameters, and dual
    averaging adapts the step to it. All chains are tuned together.

    The rule assumes posterior standard deviations near 1. The authors rescale
    the parameters with the standard deviations from a run of NUTS.

    Args:
        model: The posterior.
        key: Random key.
        n_steps: Number T of trajectories per chain after the warm-up.
        n_chains: Number C of chains.
        start: Initial positions, see `chains.start_positions`.
        phase_length: Number of trajectories in each of the three phases of the
            warm-up.
        target_acceptance: Acceptance rate for which the step is tuned.
        observe: Function of the position whose value is kept.
        thin: Number of trajectories per kept value, a divisor of T.

    Returns:
        The draws, the cost and the tuning.

    Raises:
        ValueError: If an argument has a value that is not allowed.
        RuntimeError: If JAX is not in 64-bit mode.
    """
    chains.check_lengths(n_steps, thin)
    _check_warm_up({"phase_length": phase_length}, target_acceptance)
    start_key, warm_up_key, run_key = jax.random.split(key, 3)
    positions = chains.start_positions(model, start_key, n_chains, start)
    kernel = steps.trajectory(model, dynamics="constant_speed", scheme="kdk")
    score = functools.partial(steps.score_position, model)
    states = core.compiled(jax.vmap(score))(positions)
    states, step_size, length, cost = _tune_mams(
        report_acceptance(kernel),
        states,
        warm_up_key,
        phase_length,
        target_acceptance,
    )
    return run(
        model,
        kernel,
        states,
        run_key,
        step_size=step_size,
        lengths=uniform_lengths(_mean_steps(length, step_size)),
        n_steps=n_steps,
        name="Adjusted microcanonical HMC (MAMS)",
        warm_up_cost=cost + n_chains * model.n_data,
        least_acceptance=_least(target_acceptance),
        observe=observe,
        thin=thin,
    )


def sample_nuts(
    model: core.Model,
    key: jax.Array,
    *,
    n_steps: int,
    n_chains: int = 4,
    start: npt.ArrayLike | None = None,
    n_warm_up: int = 1000,
    target_acceptance: float = 0.8,
    observe: chains.Observe = lambda position: position,
    thin: int = 1,
) -> Result:
    """Run the No-U-Turn sampler of NumPyro.

    The warm-up of NumPyro finds a step size and the scale of every parameter
    for each chain. A trajectory costs one gradient of all data per step, and
    every chain needs one more at its start.

    Args:
        model: The posterior.
        key: Random key.
        n_steps: Number T of trajectories per chain after the warm-up.
        n_chains: Number C of chains.
        start: Initial positions, see `chains.start_positions`.
        n_warm_up: Number of trajectories per chain in the warm-up.
        target_acceptance: Acceptance probability for which the step is tuned.
        observe: Function of the position whose value is kept.
        thin: Number of trajectories per kept value, a divisor of T.

    Returns:
        The draws, the cost and the tuning.

    Raises:
        ValueError: If an argument has a value that is not allowed.
        RuntimeError: If JAX is not in 64-bit mode.
        ImportError: If NumPyro is not installed.
    """
    chains.check_lengths(n_steps, thin)
    _check_warm_up({"n_warm_up": n_warm_up}, target_acceptance)
    keys = jax.random.split(key, 4)
    positions = chains.start_positions(model, keys[0], n_chains, start)
    initialize, step = _nuts(model, n_warm_up, target_acceptance)
    states = jax.vmap(initialize)(
        jax.random.split(keys[1], n_chains), positions
    )
    move = functools.partial(
        chains.run_chains, step, params=None, inputs=_count
    )
    (states, _), warm_up = move(
        (states, jnp.zeros(n_chains, int)),
        key=keys[2],
        n_steps=n_warm_up,
        observe=lambda _: (),
    )
    (states, n_failures), trace = move(
        (states, jnp.zeros(n_chains, int)),
        key=keys[3],
        n_steps=n_steps,
        observe=observe,
        thin=thin,
    )
    warm_up_cost = warm_up.cost + n_chains * model.n_data
    return Result(
        name="No-U-Turn sampler (NUTS)",
        draws=trace.draws,
        cost=warm_up_cost + trace.cost,
        warm_up_cost=warm_up_cost,
        step_size=np.asarray(states.adapt_state.step_size),
        mean_steps=trace.cost / (model.n_data * n_chains * n_steps),
        acceptance=trace.diagnostic.mean(1),
        least_acceptance=_least(target_acceptance),
        n_failures=np.asarray(n_failures, np.int64),
        diverged=trace.diverged | warm_up.diverged,
    )


def _nuts(
    model: core.Model, n_warm_up: int, target_acceptance: float
) -> tuple[Callable[[jax.Array, jax.Array], Any], core.Step]:
    """Write NumPyro's sampler as a kernel of this package.

    Returns:
        A function that maps a key and a position to the initial state, and the
        kernel. Its state is the one of NumPyro together with the number of
        divergent trajectories. It adapts itself in the first iterations.
    """
    if jnp.result_type(float) != jnp.float64:
        raise RuntimeError(
            "the Metropolis test needs 64-bit mode, call "
            "jax.config.update('jax_enable_x64', True)"
        )
    sampler = importlib.import_module("numpyro.infer").NUTS(
        potential_fn=model.loss,
        target_accept_prob=target_acceptance,
        # A search for the first step would need gradients that nobody counts.
        find_heuristic_step_size=False,
    )

    def initialize(key: jax.Array, position: jax.Array) -> Any:
        return sampler.init(key, n_warm_up, position, (), {})

    def step(carry: Any, params: Any, inputs: Any, key: jax.Array) -> Any:
        del params, inputs
        state, n_failures = carry
        state = sampler.sample(state._replace(rng_key=key), (), {})
        cost = state.num_steps * model.n_data
        info = core.Info(state.z, cost, diagnostic=state.accept_prob)
        return (state, n_failures + state.diverging), info

    return initialize, step


def _count(key: jax.Array, n: int) -> jax.Array:
    """Build the inputs of a kernel that needs none."""
    del key
    return jnp.arange(n)


def _count_failures(step: core.Step) -> core.Step:
    """Let a kernel report its acceptance and count large energy errors.

    The state of the new kernel is a tuple of the old state and the number of
    errors above the limit.
    """

    def counting(carry: Any, params: Any, inputs: Any, key: jax.Array) -> Any:
        state, n_failures = carry
        state, info = step(state, params, inputs, key)
        n_failures += ~(info.diagnostic <= _MAX_ERROR)
        return (state, n_failures), info

    return report_acceptance(counting)


def _tune_mams(
    kernel: core.Step,
    states: steps.ScoredPosition,
    key: jax.Array,
    phase_length: int,
    target_acceptance: float,
) -> tuple[steps.ScoredPosition, float, float, int]:
    """Find the step size and the mean length of the trajectories of MAMS.

    Returns:
        The states of the chains, the step size, the mean length of a
        trajectory per coordinate, and the datum-gradients of all chains.
    """
    adapt = _dual_averaging(kernel, phase_length, target_acceptance)
    keys = jax.random.split(key, 3)
    length = _FIRST_LENGTH
    states, found, first_cost = adapt(states, _FIRST_STEP, length, keys[0])
    step_size = float(found)
    states, trace = chains.run_chains(
        kernel,
        states,
        steps.TrajectoryParams(step_size),
        uniform_lengths(_mean_steps(length, step_size)),
        keys[1],
        phase_length,
    )
    times = _correlation_times(trace.draws)
    length *= _LENGTH_FACTOR / float(np.mean(1 / times))
    states, found, last_cost = adapt(states, step_size, length, keys[2])
    cost = int(first_cost) + trace.cost + int(last_cost)
    return states, float(found), length, cost


def _dual_averaging(
    kernel: core.Step, n_iterations: int, target_acceptance: float
) -> Callable[..., Any]:
    """Build the function that tunes a step size (Hoffman and Gelman, 2014).

    Every iteration moves all chains with the same step size and the same number
    of steps. Their mean acceptance probability then corrects the step size.

    Args:
        kernel: Kernel that reports its acceptance probability.
        n_iterations: Number of iterations.
        target_acceptance: Desired mean acceptance probability.

    Returns:
        A function of the states of the chains, the first step size, the mean
        length of a trajectory and a key. It returns the new states, the tuned
        step size, and the datum-gradients of all chains.
    """

    def move(states: Any, step_size: Any, length: Any, key: jax.Array) -> Any:
        length_key, key = jax.random.split(key)
        n_steps = _n_steps(
            jax.random.uniform(length_key), _mean_steps(length, step_size)
        )
        params = steps.TrajectoryParams(step_size)
        inputs = steps.TrajectoryInputs(n_steps)
        keys = jax.random.split(key, jax.tree.leaves(states)[0].shape[0])
        return jax.vmap(lambda state, key: kernel(state, params, inputs, key))(
            states, keys
        )

    @core.compiled
    def adapt(states: Any, step_size: Any, length: Any, key: jax.Array) -> Any:
        center = jnp.log(10 * step_size)

        def body(carry: Any, item: Any) -> Any:
            states, log_step, error, log_average = carry
            count, key = item
            states, info = move(states, jnp.exp(log_step), length, key)
            weight = 1 / (count + _DELAY)
            shortfall = target_acceptance - info.diagnostic.mean()
            error = (1 - weight) * error + weight * shortfall
            log_step = center - jnp.sqrt(count) / _SHRINKAGE * error
            weight = count**-_DECAY
            log_average = weight * log_step + (1 - weight) * log_average
            return (states, log_step, error, log_average), info.cost.sum()

        start = (states, jnp.log(step_size), jnp.zeros(()), jnp.zeros(()))
        counts = 1.0 + jnp.arange(n_iterations)
        items = (counts, jax.random.split(key, n_iterations))
        (states, _, _, log_average), costs = jax.lax.scan(body, start, items)
        return states, jnp.exp(log_average), costs.sum()

    return adapt


def _mean_steps(length: Any, step_size: Any) -> Any:
    """Return the mean number of steps of a trajectory, between 1 and 511."""
    return jnp.clip(length / step_size, 1.0, _MAX_STEPS // 2)


def _n_steps(uniform: jax.Array, mean_steps: Any) -> jax.Array:
    """Map a uniform random number to the number of steps of a trajectory.

    The number is the smallest integer above y u. If y lies between Y and Y + 1,
    the mean is (Y + 1) (y - Y / 2) / y, which is solved for y.
    """
    most = jnp.floor(2 * mean_steps - 1)
    width = most * (most + 1) / (2 * (most + 1 - mean_steps))
    return jnp.maximum(jnp.ceil(uniform * width), 1).astype(int)


def _correlation_times(draws: npt.NDArray[np.float64]) -> npt.NDArray[Any]:
    """Estimate autocorrelation times from short chains, for tuning only.

    The sums of the correlations at the lags 2 k and 2 k + 1 are positive and
    decrease with k in a reversible chain. The estimate stops at the first
    negative sum and enforces the decrease (Geyer, 1992). Unlike
    `diagnostics.autocorrelation_time` it always gives a number, which can be
    much too small if the chains are short.

    Args:
        draws: Positions, shape (C, n, D).

    Returns:
        The times in units of draws, shape (D,), and at least 1 / log10(C n) as
        usual, because they can be underestimated for alternating draws.
    """
    n_chains, n_draws, _ = draws.shape
    centered = draws - draws.mean((0, 1))
    spectrum = abs(np.fft.rfft(centered, 2 * n_draws, axis=1)) ** 2
    covariance = np.fft.irfft(spectrum, axis=1)[:, :n_draws].mean(0)
    correlation = covariance / covariance[0]
    n_pairs = n_draws // 2
    sums = correlation[: 2 * n_pairs].reshape(n_pairs, 2, -1).sum(1)
    sums = np.minimum.accumulate(np.maximum(sums, 0), axis=0)
    return np.maximum(2 * sums.sum(0) - 1, 1 / math.log10(n_chains * n_draws))


def _least(target_acceptance: float) -> float:
    """Allow twice as many rejections as the target of the tuning."""
    return 1 - 2 * (1 - target_acceptance)


def _check_warm_up(lengths: dict[str, int], target_acceptance: float) -> None:
    """Raise an error that names an argument with a wrong value."""
    for name, length in lengths.items():
        if length < 10:
            raise ValueError(f"need at least 10 trajectories: {name}={length}")
    if not 0 < target_acceptance < 1:
        raise ValueError(
            f"target_acceptance must be between 0 and 1: {target_acceptance=}"
        )
