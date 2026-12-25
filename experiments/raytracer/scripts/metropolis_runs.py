"""Runs for the figure `metropolis`: what a Metropolis test costs.

Usage: python metropolis_runs.py acceptance|cost|start

* `acceptance`: energy errors of trajectories that start from exact draws, on
  four targets in 16 to 65,536 dimensions, at the step h = l D^(-1/4) in units
  of the target.
* `cost`: gradients per independent draw of the ray tracer on the standard
  normal law, with full gradients and a test, and with batches and no test.
* `start`: chains that start at the mode, with and without the test.
"""

from __future__ import annotations

from collections.abc import Callable
import math
import pathlib
import sys
import time
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
import rtsampler
from rtsampler import chains
from rtsampler import core
from rtsampler import diagnostics
from rtsampler import kicks
from rtsampler import raytrace
from rtsampler import steps

import uneven_noise

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

# Length of a trajectory in units of the target.
ANGLE = 1.5
# The best step of the tested sampler in high dimension is 1.386 D^(-1/4).
BEST_SCALE = 1.386


class Target(NamedTuple):
    """A posterior of which exact draws are available.

    Attributes:
        dim: Number D of parameters.
        loss: Maps x, shape (D,), and data y, shape (M,), to L(x).
        draw: Maps a key and a number n to n exact draws, shape (n, D), and the
            data of each of them, shape (n, M). M is 0 if there are no data.
    """

    dim: int
    loss: Callable[[jax.Array, jax.Array], jax.Array]
    draw: Callable[[jax.Array, int], tuple[jax.Array, jax.Array]]


def normal(dim: int) -> Target:
    """Build the standard normal law."""

    def draw(key: jax.Array, n: int) -> tuple[jax.Array, jax.Array]:
        return jax.random.normal(key, (n, dim)), jnp.zeros((n, 0))

    return Target(dim, lambda x, _: x @ x / 2, draw)


def ridge(dim: int) -> Target:
    """Build L(x) = psi(z_1) + ... + psi(z_D) with z = Q diag(d) x.

    Here psi(z) = z^2 / 2 + 1.5 cos(z), which has two minima, Q is a random
    orthogonal matrix, and the scales d go from 0.5 to 1.5. Every coordinate of
    x acts on all z, so the coordinates of x are dependent.
    """
    rng = np.random.default_rng(6000 + dim)
    rotation = np.linalg.qr(rng.standard_normal((dim, dim)))[0]
    scales = np.linspace(0.5, 1.5, dim)
    grid = np.linspace(-9.0, 9.0, 200_001)
    weights = np.exp(-(grid**2) / 2 - 1.5 * np.cos(grid))
    levels = np.cumsum(weights) / weights.sum()
    matrix, shares = jnp.asarray(rotation * scales), jnp.asarray(levels)

    def loss(x: jax.Array, _: jax.Array) -> jax.Array:
        z = matrix @ x
        return jnp.sum(z**2 / 2 + 1.5 * jnp.cos(z))

    def draw(key: jax.Array, n: int) -> tuple[jax.Array, jax.Array]:
        uniform = jax.random.uniform(key, (n, dim))
        z = jnp.interp(uniform, shares, jnp.asarray(grid))
        return z @ jnp.asarray(rotation) / scales, jnp.zeros((n, 0))

    return Target(dim, loss, draw)


def mixture(dim: int) -> Target:
    """Build two normal laws whose variances are 1 and 2 in turn."""
    first = 1.0 + jnp.arange(dim) % 2
    second = 3.0 - first

    def loss(x: jax.Array, _: jax.Array) -> jax.Array:
        # The determinants of the two covariances differ if D is odd.
        parts = [-jnp.sum(x**2 / v + jnp.log(v)) / 2 for v in (first, second)]
        return -jnp.logaddexp(*parts)

    def draw(key: jax.Array, n: int) -> tuple[jax.Array, jax.Array]:
        label_key, key = jax.random.split(key)
        chosen = jax.random.bernoulli(label_key, shape=(n, 1))
        spread = jnp.sqrt(jnp.where(chosen, first, second))
        return spread * jax.random.normal(key, (n, dim)), jnp.zeros((n, 0))

    return Target(dim, loss, draw)


def logistic(dim: int) -> Target:
    """Build logistic regression with a normal prior and N = 2 D data.

    The covariates are independent normal numbers of variance 4 / D, so the
    linear predictors have the standard deviation 2. Each draw is a parameter
    from the prior with labels from the model, and is therefore an exact draw
    from the posterior given its own labels.
    """
    rng = np.random.default_rng(6000 + dim)
    covariates = jnp.asarray(rng.standard_normal((2 * dim, dim)))
    covariates = covariates * 2 / math.sqrt(dim)

    def loss(x: jax.Array, y: jax.Array) -> jax.Array:
        predictor = covariates @ x
        return x @ x / 2 + jnp.sum(jax.nn.softplus(predictor) - y * predictor)

    def draw(key: jax.Array, n: int) -> tuple[jax.Array, jax.Array]:
        label_key, key = jax.random.split(key)
        x = jax.random.normal(key, (n, dim))
        uniform = jax.random.uniform(label_key, (n, 2 * dim))
        chances = jax.nn.sigmoid(x @ covariates.T)
        return x, (uniform < chances).astype(float)

    return Target(dim, loss, draw)


TARGETS = {
    "normal": normal,
    "ridge": ridge,
    "mixture": mixture,
    "logistic": logistic,
}


def energy_errors(
    target: Target, scale: float, key: jax.Array, n_blocks: int, size: int
) -> tuple[np.ndarray, float, float]:
    """Run trajectories of K steps from exact draws and return their errors.

    The unit u of the target is (E|grad L|^2 / D)^(-1/2), the inverse of the
    root mean square of its score. The number K of steps is the integer next to
    1.5 D^(1/4) / l, and h = 1.5 u / K.

    Args:
        target: The posterior.
        scale: The number l.
        key: Random key.
        n_blocks: Number of blocks of trajectories.
        size: Number of trajectories in a block.

    Returns:
        The energy errors W, shape (n_blocks, size), the step size h, and the
        unit u.
    """
    n_steps = round(ANGLE * target.dim**0.25 / scale)

    @core.compiled
    def mean_square(key: jax.Array) -> jax.Array:
        x, y = target.draw(key, size)
        return jnp.mean(jax.vmap(jax.grad(target.loss))(x, y) ** 2)

    @core.compiled
    def block(key: jax.Array, step_size: jax.Array) -> jax.Array:
        draw_key, key = jax.random.split(key)
        params = steps.TrajectoryParams(step_size)
        inputs = steps.TrajectoryInputs(n_steps)

        def one(x: jax.Array, y: jax.Array, key: jax.Array) -> jax.Array:
            model = core.Model(target.dim, 1, lambda x: target.loss(x, y), None)
            return steps.trajectory(model)(x, params, inputs, key)[1].diagnostic

        starts = target.draw(draw_key, size)
        return jax.vmap(one)(*starts, jax.random.split(key, size))

    unit_key, key = jax.random.split(key)
    squares = [mean_square(k) for k in jax.random.split(unit_key, 4)]
    unit = float(np.mean(squares)) ** -0.5
    step_size = ANGLE * unit / n_steps
    errors = [block(k, step_size) for k in jax.random.split(key, n_blocks)]
    return np.stack(errors), step_size, unit


def summarize(errors: np.ndarray, step: float) -> dict[str, float]:
    """Compute the scaled rejection rate, and the mean of exp(-W).

    Args:
        errors: Energy errors W.
        step: The number l = h D^(1/4) / u.

    Returns:
        Both numbers with their standard errors.
    """
    weights = np.exp(-errors).ravel()
    rejected = -np.expm1(-np.maximum(errors, 0.0)).ravel() / step**2
    root = math.sqrt(errors.size)
    return {
        "rate": rejected.mean(),
        "rate_error": rejected.std(ddof=1) / root,
        "identity": weights.mean(),
        "identity_error": weights.std(ddof=1) / root,
    }


def acceptance() -> dict[str, np.ndarray]:
    """Measure the rejection rates of all targets.

    The main runs have l = 1/2. The others have l = 1/24, which is small enough
    for the condition of the theorem on the ridge and the logistic target.

    Returns:
        One entry per run for the target, D, l, h, u, the number of
        trajectories, and the results of `summarize`.
    """
    dims = (16, 81, 256, 1296, 4096)
    runs = []
    for name in TARGETS:
        runs += [(name, dim, 0.5) for dim in dims]
    for name in ("ridge", "logistic"):
        runs += [(name, dim, 1 / 24) for dim in (16, 256, 1296)]
    rows = []
    for number, (name, dim, scale) in enumerate(runs):
        n_blocks = 40 if scale == 0.5 else 10
        size = 1000 if dim < 1000 else 200
        if dim > 4000 and name in ("ridge", "logistic"):
            n_blocks = 10
        start = time.perf_counter()
        errors, step_size, unit = energy_errors(
            TARGETS[name](dim),
            scale,
            jax.random.key(6000 + number),
            n_blocks,
            size,
        )
        row = {
            "target": name,
            "dim": dim,
            "scale": step_size * dim**0.25 / unit,
            "step_size": step_size,
            "unit": unit,
            "n_trajectories": errors.size,
            **summarize(errors, step_size * dim**0.25 / unit),
            "seconds": time.perf_counter() - start,
        }
        print(*(f"{key}={value}" for key, value in row.items()), flush=True)
        rows.append(row)
    return {key: np.array([row[key] for row in rows]) for key in rows[0]}


def observables(position: jax.Array) -> jax.Array:
    """Return up to 64 coordinates, their squares, and |x|^2 / D."""
    few = position[:64]
    square = position @ position / position.size
    return jnp.concatenate([few, few**2, square[None]])


def worst_time(draws: np.ndarray) -> tuple[float, float]:
    """Estimate the largest autocorrelation time of the three observables.

    All coordinates have the same law, so their estimates are averaged.

    Args:
        draws: Values of `observables`, shape (C, T, 2 Q + 1).

    Returns:
        The largest time in recorded steps, and its standard error.
    """
    found = diagnostics.autocorrelation_time(draws)
    n_kept = draws.shape[2] // 2
    groups = [slice(n_kept), slice(n_kept, 2 * n_kept), slice(-1, None)]
    return max(
        (
            float(found.time[group].mean()),
            float(np.linalg.norm(found.error[group]) / found.time[group].size),
        )
        for group in groups
    )


def trajectory_cost(
    dim: int, step_size: float, test: bool, key: jax.Array
) -> tuple[float, float]:
    """Measure the cost of an independent draw with full gradients.

    The target is N(0, I_D), and every trajectory makes a quarter turn. 64
    chains start from exact draws and make 2,000 trajectories.

    Args:
        dim: Number D of parameters.
        step_size: Step h.
        test: Whether the trajectories have a Metropolis test.
        key: Random key.

    Returns:
        The cost in passes for the slowest observable, and its error.
    """
    model = core.Model(dim, 1, lambda x: x @ x / 2, None)
    start_key, key = jax.random.split(key)
    _, trace = chains.run_chains(
        steps.trajectory(model, test=test),
        jax.random.normal(start_key, (64, dim)),
        steps.TrajectoryParams(step_size),
        raytrace.quarter_turns(step_size),
        key,
        2_000,
        observe=observables,
    )
    n_steps = round(math.pi / 2 / step_size)
    correlation, error = worst_time(trace.draws)
    return n_steps * correlation, n_steps * error


def batch_cost(dim: int, key: jax.Array) -> tuple[float, float]:
    """Measure the cost of an independent draw with batches and no test.

    The noise friction is 1, and nothing refreshes the direction. With h = 0.06
    the noise raises the variances by h / 6 = 1%. If the error of a single datum
    has the variance N, a step with an error of the variance sigma^2 uses
    N / sigma^2 data. 8 chains make 32,000 steps after 4,000 steps of burn-in.

    Args:
        dim: Number D of parameters.
        key: Random key.

    Returns:
        The cost in passes for the slowest observable, and its error.
    """
    step_size = 0.06
    variance = 2 / step_size
    model = uneven_noise.model(dim, variance)
    keys = jax.random.split(key, 4)
    states = steps.RayState(
        jax.random.normal(keys[0], (8, dim)),
        jax.vmap(kicks.unit)(jax.random.normal(keys[1], (8, dim))),
    )
    for part_key, length in ((keys[2], 4_000), (keys[3], 32_000)):
        states, trace = chains.run_chains(
            steps.ray(model),
            states,
            steps.RayParams(step_size, 0.0),
            chains.batch_indices(model, uneven_noise.BATCH_SIZE),
            part_key,
            length,
            observe=observables,
        )
    correlation, error = worst_time(trace.draws)
    return correlation / variance, error / variance


def cost() -> dict[str, np.ndarray]:
    """Measure the costs in 49 to 12,569 dimensions.

    The dimensions are chosen such that K = 3, 4, 6, 9 and 12 steps of the size
    1.386 D^(-1/4) make a quarter turn. Without a test the step is
    0.06^(1/2) = 0.245, which lowers the variances by 1%.

    Returns:
        The dimensions, and the costs of the three samplers with their errors,
        each with the shape (5, 2).
    """
    names = ("dim", "tested", "full", "batch")
    found: dict[str, list[Any]] = {name: [] for name in names}
    for number, n_steps in enumerate((3, 4, 6, 9, 12)):
        step_size = math.pi / 2 / n_steps
        dim = round((BEST_SCALE / step_size) ** 4)
        keys = jax.random.split(jax.random.key(6100 + number), 3)
        found["dim"].append(dim)
        found["tested"].append(trajectory_cost(dim, step_size, True, keys[0]))
        found["full"].append(trajectory_cost(dim, 0.06**0.5, False, keys[1]))
        found["batch"].append(batch_cost(dim, keys[2]))
        print(*(f"{key}={rows[-1]}" for key, rows in found.items()), flush=True)
    return {key: np.array(rows) for key, rows in found.items()}


def start() -> dict[str, np.ndarray]:
    """Start 100 chains at the mode of N(0, I_D) with D = 10,000.

    Returns:
        The distances |x| / D^(1/2) from the mode after each of 12 trajectories
        of 16 steps, shape (100, 12), with and without the test.
    """
    dim, step_size = 10_000, math.pi / 32
    model = core.Model(dim, 1, lambda x: x @ x / 2, None)
    found = {"dim": np.array(dim), "step_size": np.array(step_size)}
    for name, test in (("tested", True), ("untested", False)):
        _, trace = chains.run_chains(
            steps.trajectory(model, test=test),
            jnp.zeros((100, dim)),
            steps.TrajectoryParams(step_size),
            raytrace.quarter_turns(step_size),
            jax.random.key(6200),
            12,
            observe=lambda x: jnp.linalg.norm(x) / math.sqrt(dim),
        )
        found[name] = trace.draws
        print(name, trace.draws.mean(0).round(4), trace.draws.std(0).round(4))
    return found


def main() -> None:
    """Make one part of the runs and store it with its settings."""
    part = sys.argv[1]
    begin = time.perf_counter()
    found = {"acceptance": acceptance, "cost": cost, "start": start}[part]()
    seconds = time.perf_counter() - begin
    np.savez(
        DATA / f"metropolis_{part}.npz",
        **found,
        package=PACKAGE,
        wall_seconds=seconds,
    )
    print(f"{part}: {seconds:.0f} s")


if __name__ == "__main__":
    main()
