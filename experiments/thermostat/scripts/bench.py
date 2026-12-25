"""Samplers for the comparisons and the measurement of their variances.

All samplers use the same data, batch size, step size and refresh friction, and
they start from the same states. They differ only in how they treat the noise of
the batches. The recorded numbers are averages over blocks of the squared
whitened coordinates z = W (x - mean), whose expectation is 1 in every
direction for a sampler with the correct variances.
"""

from __future__ import annotations

from collections.abc import Callable
import time
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import baselines
from rtsampler import chains
from rtsampler import core
from rtsampler import directional
from rtsampler import kicks
from rtsampler import steps

import problems

FRICTION = 0.7
MAX_INPUTS = 10_000


class Sampler(NamedTuple):
    """A sampler of the comparison.

    Attributes:
        name: Key in the result files.
        label: Name in the figures.
        kernel: Maps a model to the kernel.
        state: Maps positions and velocities, shape (C, D), and the three
            numbers that `params` takes to the initial states.
        params: Maps step size h, friction g and the mean noise variance V of
            the score per coordinate to the parameters.
    """

    name: str
    label: str
    kernel: Callable[[core.Model], core.Step]
    state: Callable[[Any, Any, float, float, float], Any]
    params: Callable[[float, float, float], Any]


def _plain(x: Any, v: Any, *_: float) -> Any:
    return steps.ThermostatState(x, v)


def _nose_hoover(x: Any, v: Any, *numbers: float) -> Any:
    friction = numbers[1]
    return baselines.NoseHooverState(x, v, jnp.full(x.shape[0], friction))


def _balanced(x: Any, v: Any, h: float, g: float, noise: float) -> Any:
    # The usual initial friction g is far too small if the noise is strong, and
    # the thermostat would need most of the run to cool the chain. The friction
    # therefore starts at the value that balances the mean noise.
    return _nose_hoover(x, v, h, g + noise * h / 2, noise)


SAMPLERS = [
    Sampler(
        "ours",
        "this paper",
        steps.directional,
        _plain,
        lambda h, g, _: steps.ThermostatParams(h, g),
    ),
    Sampler(
        "undamped",
        "no friction for the noise",
        lambda model: steps.directional(model, damped=False),
        _plain,
        lambda h, g, _: steps.ThermostatParams(h, g),
    ),
    Sampler(
        "sghmc",
        "SGHMC, calibrated",
        baselines.sghmc,
        _plain,
        lambda h, g, v: baselines.SghmcParams(h, g + v * h / 2, v * h / 2),
    ),
    Sampler(
        "sgnht",
        "SGNHT",
        baselines.sgnht,
        _balanced,
        lambda h, g, _: baselines.NoseHooverParams(h, g),
    ),
    Sampler(
        "mccadl",
        "mCCAdL",
        baselines.mccadl,
        _nose_hoover,
        lambda h, g, _: baselines.NoseHooverParams(h, g),
    ),
    Sampler(
        "nogin",
        "NOGIN",
        baselines.nogin,
        _plain,
        lambda h, g, _: steps.ThermostatParams(h, g),
    ),
]
BY_NAME = {sampler.name: sampler for sampler in SAMPLERS}


def mean_noise(
    model: core.Model, positions: jax.Array, batch_size: int, key: jax.Array
) -> float:
    """Measure the variance V of the mean score of a batch per coordinate.

    This is the pilot that a sampler with one calibrated friction needs. It
    uses 4,000 batches at positions of the chains.
    """
    n_chains = positions.shape[0]
    n_each = 4000 // n_chains

    def one(position: jax.Array, chain_key: jax.Array) -> jax.Array:
        chosen = core.independent_batches(
            chain_key, n_each, model.n_data, batch_size
        )

        def trace(indices: jax.Array) -> jax.Array:
            gram = kicks.centered_gram(model.batch(position, indices))
            return jnp.trace(gram) / (batch_size * (batch_size - 2))

        return jax.lax.map(trace, chosen).mean()

    traces = jax.jit(jax.vmap(one))(positions, jax.random.split(key, n_chains))
    return float(traces.mean()) / model.dim


def predicted_passes(
    problem: problems.Problem,
    positions: jax.Array,
    key: jax.Array,
    batch_size: int = 16,
) -> np.ndarray:
    """Predict the passes per draw that the data cost in every direction.

    The prediction is c S / N along each principal direction, where c is the
    posterior variance and S the variance of the score estimate from one datum,
    averaged over 4,000 batches at positions of the chains.

    Returns:
        One number per principal direction, shape (D,).
    """
    model = problem.model
    # The rows of the whitener are the directions over the standard deviations.
    whitener = np.asarray(problem.whitener())
    scaled = jnp.asarray(whitener / (whitener**2).sum(1, keepdims=True))
    n_chains = positions.shape[0]
    n_each = 4000 // n_chains

    def one(position: jax.Array, chain_key: jax.Array) -> jax.Array:
        chosen = core.independent_batches(
            chain_key, n_each, model.n_data, batch_size
        )

        def variances(indices: jax.Array) -> jax.Array:
            batch = model.batch(position, indices)
            return jnp.var(jax.vmap(batch.mv)(scaled), axis=1, ddof=1)

        return jax.lax.map(variances, chosen).mean(0)

    found = jax.jit(jax.vmap(one))(positions, jax.random.split(key, n_chains))
    return np.asarray(found.mean(0)) / model.n_data


def several(kernel: core.Step, number: int) -> core.Step:
    """Combine consecutive steps into one that records the last position."""

    def step(state: Any, params: Any, inputs: Any, key: jax.Array) -> Any:
        keys = jax.random.split(key, number)

        def one(carry: Any, xs: Any) -> tuple[Any, core.Info]:
            chosen, step_key = xs
            return kernel(carry, params, chosen, step_key)

        state, info = jax.lax.scan(one, state, (inputs, keys))
        return state, core.Info(
            jax.tree.map(lambda rows: rows[-1], info.record),
            jnp.sum(jnp.asarray(info.cost)),
            jnp.mean(jnp.asarray(info.thermometer)),
            jnp.mean(jnp.asarray(info.diagnostic)),
        )

    return step


def measure(
    problem: problems.Problem,
    sampler: Sampler,
    states: Any,
    params: Any,
    key: jax.Array,
    *,
    batch_size: int,
    n_steps: int,
    n_blocks: int = 40,
    every: int = 1,
    batches: Callable[..., jax.Array] = core.independent_batches,
) -> dict[str, Any]:
    """Run C chains and average the squared whitened coordinates over blocks.

    Every `every`-th position enters the averages. `batches` draws the indices.

    Returns:
        A dictionary with "squares", shape (C, n_blocks, D), "means" of the
        same shape for z itself, the thermometer and the wall time in seconds.
    """
    whitener = jnp.asarray(problem.whitener())
    mean = jnp.asarray(problem.mean)

    def observe(position: jax.Array) -> tuple[jax.Array, jax.Array]:
        z = whitener @ (position - mean)
        return z, z**2

    # The indices of the batches between two recorded averages are drawn at
    # once, so a long block consists of several pieces.
    whole = n_steps // (n_blocks * every)
    pieces = min(whole, -(-whole * every // MAX_INPUTS))
    thin = whole // pieces
    kernel = sampler.kernel(problem.model)
    if every > 1:
        kernel = several(kernel, every)

    def inputs(inputs_key: jax.Array, count: int) -> jax.Array:
        n_data = problem.model.n_data
        chosen = batches(inputs_key, count * every, n_data, batch_size)
        shape = (count, every, batch_size)
        return chosen.reshape(shape) if every > 1 else chosen

    begin = time.time()
    _, trace = chains.run_chains(
        kernel,
        states,
        params,
        inputs,
        key,
        thin * pieces * n_blocks,
        observe=observe,
        thin=thin,
        average=True,
        block_length=max(thin, 1000),
    )
    first, second = (
        kept.reshape(kept.shape[0], n_blocks, pieces, -1).mean(2)
        for kept in trace.draws
    )
    return {
        "means": first,
        "squares": second,
        "thermometer": trace.thermometer,
        "excess": trace.diagnostic,
        "diverged": trace.diverged,
        "seconds": time.time() - begin,
        "steps_per_block": thin * pieces * every,
    }


def relaxation_steps(
    data_passes: np.ndarray,
    spread: np.ndarray,
    params: Any,
    data_per_batch: float,
) -> np.ndarray:
    """Return the slowest relaxation time of every direction in steps.

    Along a direction with the posterior variance s^2 and the variance sigma^2
    of the noise of a batch, the chain is close to a Langevin equation with the
    friction f = gamma + h sigma^2 / 2. Its correlations decay like
    exp(-f t / 2) if f s < 2, and otherwise like exp(-r t) with the smaller
    root r of r^2 - f r + 1 / s^2 = 0.

    Args:
        data_passes: Price of the data in passes, shape (D,). It equals
            s^2 sigma^2 B / N.
        spread: Posterior variances s^2, shape (D,).
        params: Step size h and friction gamma.
        data_per_batch: N / B.

    Returns:
        The relaxation times, shape (D,).
    """
    step_size, friction = float(params[0]), float(params[1])
    noise = data_passes * data_per_batch / spread
    total = friction + step_size * noise / 2
    root = np.sqrt(np.maximum(total**2 - 4 / spread, 0.0))
    return 2 / (total - root) / step_size


def long_run_variance(
    blocks: np.ndarray, lags: np.ndarray | int = 1
) -> np.ndarray:
    """Estimate the variance of long averages from consecutive block averages.

    The estimate is the variance of a block average plus twice its covariances
    with the next blocks, up to a number of lags. The variance alone is wrong by
    a relative amount of the order of the autocorrelation time over the length
    of a block. The lags have to span several relaxation times.

    Args:
        blocks: Block averages, shape (C, n_blocks, D).
        lags: Number of covariances, one for all directions or shape (D,).

    Returns:
        The variance of the average over n blocks times n, shape (D,).
    """
    centered = blocks - blocks.mean((0, 1))
    n_values = blocks.shape[0] * blocks.shape[1]
    total = (centered**2).sum((0, 1)) / (n_values - 1)
    wanted = np.broadcast_to(lags, total.shape)
    for lag in range(1, int(wanted.max()) + 1):
        covariance = (centered[:, lag:] * centered[:, :-lag]).mean((0, 1))
        total = total + 2 * covariance * (lag <= wanted)
    return total


def lags_for(relaxation: np.ndarray, block: float) -> np.ndarray:
    """Return the numbers of lags that span five relaxation times."""
    return np.maximum(1, np.ceil(5 * relaxation / block)).astype(int)


def summarize(
    result: dict[str, Any],
    skip: float = 0.2,
    relaxation: np.ndarray | None = None,
) -> dict[str, Any]:
    """Turn block averages into variance ratios with errors.

    The second moment about the reference mean is used, so an error of the mean
    counts as well. The first part of the run is left out. The steps per draw
    need the relaxation times in steps, shape (D,), if a block is not much
    longer than these.
    """
    squares = np.asarray(result["squares"])
    first = int(round(skip * squares.shape[1]))
    per_chain = squares[:, first:].mean(1)
    n_chains = per_chain.shape[0]
    ratio = per_chain.mean(0)
    error = per_chain.std(0, ddof=1) / np.sqrt(n_chains)
    pooled = per_chain.mean(1)
    # Steps per draw of z from the block averages of z.
    blocks = np.asarray(result["means"])[:, first:]
    size = result["steps_per_block"]
    lags = 1 if relaxation is None else lags_for(relaxation, size)
    steps_per_draw = long_run_variance(blocks, lags) * size / ratio
    # Effective draws per direction from the scatter of the chain averages:
    # the average of n independent z^2 has the variance 2 / n.
    effective = 2 * ratio**2 / np.maximum(error**2, 1e-300)
    return {
        "ratio": ratio,
        "error": error,
        "pooled": float(pooled.mean()),
        "pooled_error": float(pooled.std(ddof=1) / np.sqrt(n_chains)),
        "low": float(ratio.min()),
        "high": float(ratio.max()),
        "effective": float(np.median(effective)),
        "steps_per_draw": steps_per_draw,
        "thermometer": float(np.nanmean(result["thermometer"])),
        "diverged": int(np.sum(result["diverged"])),
        "seconds": result["seconds"],
    }


def warm(
    problem: problems.Problem,
    key: jax.Array,
    *,
    batch_size: int,
    n_chains: int,
    friction: float = FRICTION,
    start: Any = None,
) -> directional.WarmUp:
    """Run the warm-up of the paper with its default settings."""
    return directional.warm_up(
        problem.model,
        key,
        batch_size=batch_size,
        n_chains=n_chains,
        friction=friction,
        start=start,
    )
