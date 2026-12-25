"""Autocorrelation times of the noisy ray tracer on product targets.

The coordinates of a product target are exchangeable, so the autocorrelation
time of x_1 is estimated from all coordinates at once. The estimate uses the
variances of block means at two block lengths,

    tau = 2 T(2 b) - T(b),    T(b) = b Var(mean over b steps) / Var(f),

which removes the error of the order 1 / b. The remainder is exponentially
small in b. Standard errors come from the spread over pairs of blocks, which
count as independent. Coordinates of the same chain do not.
"""

from __future__ import annotations

from collections.abc import Callable
import math
import time
from typing import NamedTuple

import jax
import numpy as np
import numpy.typing as npt
from rtsampler import chains
from rtsampler import kicks
from rtsampler import laws
from rtsampler import steps

import normal_noise

# The package keeps all records of a group of steps before it averages them.
# With 16 chains in 400 dimensions 4,000 steps need 0.4 GB.
LARGEST_GROUP = 4000

Array = npt.NDArray[np.float64]


class Setting(NamedTuple):
    """One run of the ray tracer.

    Attributes:
        step_size: Step h.
        noise_friction: Friction gamma_n = sigma^2 h / 2.
        refresh_friction: Friction gamma_r of a partial refresh in every step.
        block_time: Length of a block in units of time.
        n_chains: Number C of chains.
        n_blocks: Even number of blocks of each chain. One more goes before.
        seed: Seed of the run.
    """

    step_size: float
    noise_friction: float
    refresh_friction: float
    block_time: float
    n_chains: int
    n_blocks: int
    seed: int


def block_estimate(means: Array, length: int, variance: float) -> Array:
    """Estimate an autocorrelation time from block means.

    Args:
        means: Block means minus the expectation, for Q exchangeable
            quantities, shape (C, n_blocks, Q) with an even number of blocks.
        length: Number b of steps in a block.
        variance: Variance of the quantity in one step.

    Returns:
        The estimate in steps and its standard error, shape (2,).
    """
    pairs = means.reshape(means.shape[0], -1, 2, means.shape[2])
    single = length * (pairs**2).mean((2, 3))
    double = 2 * length * (pairs.mean(2) ** 2).mean(2)
    values = (2 * double - single).ravel() / variance
    error = values.std(ddof=1) / math.sqrt(values.size)
    return np.array([values.mean(), error])


def group_length(length: int) -> int:
    """Choose the largest divisor of a block length up to `LARGEST_GROUP`."""
    largest = min(length, LARGEST_GROUP)
    return next(n for n in range(largest, 0, -1) if length % n == 0)


def measure(
    loss: Callable[[jax.Array], jax.Array],
    start: Callable[[jax.Array, tuple[int, int]], jax.Array],
    dim: int,
    setting: Setting,
) -> dict[str, object]:
    """Run the ray tracer on a symmetric product target.

    Args:
        loss: Maps x with the shape (D,) to L(x) = l(x_1) + ... + l(x_D), with
            an even function l.
        start: Draws positions of a given shape (C, D) from the target.
        dim: Number D of coordinates.
        setting: The run.

    Returns:
        Autocorrelation times of x_1, x_1^2 and |x|^2 in units of time with
        their errors, each of the shape (2,), and a description of the run.
    """
    begin = time.time()
    step_size = setting.step_size
    sigma = math.sqrt(2 * setting.noise_friction / step_size)
    strength = laws.refresh_strength(setting.refresh_friction, step_size, dim)
    length = round(setting.block_time / step_size)
    group = group_length(length)
    keys = jax.random.split(jax.random.key(setting.seed), 3)
    shape = setting.n_chains, dim
    directions = jax.vmap(kicks.unit)(jax.random.normal(keys[1], shape))
    _, trace = chains.run_chains(
        steps.ray(normal_noise.noisy_model(dim, loss, sigma)),
        steps.RayState(start(keys[0], shape), directions),
        steps.RayParams(step_size, strength),
        normal_noise.noise_words,
        keys[2],
        (setting.n_blocks + 1) * length,
        observe=lambda x: (x, x**2, (x**4).mean(), (x @ x / dim) ** 2),
        thin=group,
        average=True,
        block_length=length,
    )
    first, square, fourth, radius = (
        draws.reshape(len(draws), -1, length // group, *draws.shape[2:]).mean(
            2
        )[:, 1:]
        for draws in trace.draws
    )
    second = square.mean()
    centered = square - second
    spread = fourth.mean() - second**2
    total = centered.mean(2, keepdims=True)
    wide = radius.mean() - second**2
    result = {
        "first": step_size * block_estimate(first, length, second),
        "square": step_size * block_estimate(centered, length, spread),
        "radius": step_size * block_estimate(total, length, wide),
        "variance": second,
        "diverged": bool(trace.diverged.any()),
        "steps": setting.n_blocks * length,
        "seconds": time.time() - begin,
    }
    return setting._asdict() | {"dim": dim} | result
