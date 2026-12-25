# SPDX-License-Identifier: MIT
"""The noise of the scores in the bulk of a posterior, from a pilot run.

A short chain with exact gradients reaches the bulk of the posterior. The
covariance of the score estimates from single data, averaged over some of its
positions, then tells the level of the noise and how much it depends on the
direction. The self-tuned ray tracer needs both numbers.
"""

import functools
import math
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt

from rtsampler import chains
from rtsampler import core
from rtsampler import kicks
from rtsampler import laws
from rtsampler import steps
from rtsampler import whitening

# The run has 500 steps. Every eighth of the last 400 gives a position.
N_STEPS = 500
_N_POSITIONS = 50
_THIN = 8
_ROWS_AT_ONCE = 256


class Noise(NamedTuple):
    """Covariance of the scores of single data.

    Attributes:
        covariance: The covariance, averaged over the positions, shape (D, D).
        dilution: Ratio of the number D of parameters and the effective number
            of gradients in the estimate, 0 if all data were used.
        n_gradients: Number of gradients of single data.
    """

    covariance: npt.NDArray[np.float64]
    dilution: float
    n_gradients: int


def find_positions(
    model: core.Model, key: jax.Array, start: jax.Array, step_size: float
) -> jax.Array:
    """Run a ray with exact gradients and with partial refreshes.

    The refreshes have the friction 1, at which the coordinates of a normal
    posterior with unit variances forget their start fastest.

    Args:
        model: The posterior in the coordinates of `whitening.whiten`.
        key: Random key.
        start: Initial position, shape (D,).
        step_size: Step h per coordinate, at most 2 epsilon_0^(1/2) / omega with
            the largest eigenvalue omega^2 of the Hessian at the mode, see
            `raytrace.choose_settings`.

    Returns:
        Positions of the chain, shape (50, D). They cost 500 N datum-gradients.
    """
    exact = _with_exact_batches(model)
    direction_key, burn_in_key, kept_key = jax.random.split(key, 3)
    noise = jax.random.normal(direction_key, start.shape, start.dtype)
    states = steps.RayState(start[None], kicks.unit(noise)[None])
    strength = laws.refresh_strength(1.0, step_size, model.dim)
    move = functools.partial(
        chains.run_chains,
        steps.ray(exact),
        params=steps.RayParams(step_size, strength),
        inputs=chains.batch_indices(exact, 2),
    )
    n_kept = _N_POSITIONS * _THIN
    states, _ = move(states, key=burn_in_key, n_steps=N_STEPS - n_kept)
    _, trace = move(states, key=kept_key, n_steps=n_kept, thin=_THIN)
    return jnp.asarray(trace.draws[0])


def measure_noise(
    model: core.Model,
    key: jax.Array,
    positions: jax.Array,
    accuracy: float,
) -> Noise:
    """Average the covariance of the noise over some positions.

    The largest eigenvalue of a covariance that is estimated from M normal
    vectors is too large by the factor 1 + 2 (D / M)^(1/2) for large D. With
    M = 4 D / accuracy^2 this is 1 + accuracy. Vectors with larger fourth
    moments need more gradients by the factor kappa of `_Sums.kurtosis`, which
    the first M of them give. If all data at all positions cost less, they are
    used, and the average is exact.

    Args:
        model: The posterior.
        key: Random key.
        positions: Points in the bulk of the posterior, shape (P, D).
        accuracy: Relative accuracy of the largest eigenvalue.

    Returns:
        The covariance and the number of gradients.
    """
    n_needed = math.ceil(4 * model.dim / accuracy**2)
    n_all = len(positions) * model.n_data
    if n_all <= n_needed:
        return _exact_noise(model, positions)
    keys = jax.random.split(key)
    sums = _sample_noise(model, keys[0], positions, n_needed)
    n_missing = math.ceil(sums.kurtosis() * n_needed) - sums.degrees
    if n_all <= n_missing:
        noise = _exact_noise(model, positions)
        return noise._replace(n_gradients=n_all + sums.n_gradients)
    if n_missing > 0:
        sums = sums.plus(_sample_noise(model, keys[1], positions, n_missing))
    return Noise(
        covariance=sums.scatter / sums.degrees,
        dilution=sums.kurtosis() * model.dim / sums.degrees,
        n_gradients=sums.n_gradients,
    )


class _Sums(NamedTuple):
    """Sums over the deviations d of random score estimates from their means.

    Attributes:
        scatter: Sum of d d', shape (D, D).
        products: Sum of d_i^2 d_j^2 over all pairs of different coordinates.
        degrees: Number of vectors d, less one for each mean.
        n_gradients: Number of vectors d.
    """

    scatter: npt.NDArray[np.float64]
    products: float
    degrees: int
    n_gradients: int

    def plus(self, other: "_Sums") -> "_Sums":
        """Add the sums over other vectors."""
        return _Sums(
            scatter=self.scatter + other.scatter,
            products=self.products + other.products,
            degrees=self.degrees + other.degrees,
            n_gradients=self.n_gradients + other.n_gradients,
        )

    def kurtosis(self) -> float:
        """Return kappa, the mean of d_i^2 d_j^2 for i != j over sigma^4.

        It is 1 for independent coordinates with the variance sigma^2.
        """
        dim = self.scatter.shape[0]
        variance = np.trace(self.scatter) / (self.degrees * dim)
        mean = self.products / (self.n_gradients * dim * (dim - 1))
        return float(mean / variance**2)


def _with_exact_batches(model: core.Model) -> core.Model:
    """Treat all data as a single datum, so that its batches have no noise."""

    def batch(position: jax.Array, indices: jax.Array) -> core.Batch:
        score = -jax.grad(model.loss)(position)
        return core.dense_batch(jnp.tile(score, (indices.shape[0], 1)))

    return core.Model(model.dim, 1, model.loss, batch)


def _exact_noise(model: core.Model, positions: jax.Array) -> Noise:
    """Average the covariance over all data at every position."""
    moments = whitening.score_moments(model)
    total = np.zeros((model.dim, model.dim))
    for position in positions:
        mean, second = moments(position)
        total += second - np.outer(mean, mean)
    n_positions = len(positions)
    return Noise(total / n_positions, 0.0, n_positions * model.n_data)


def _sample_noise(
    model: core.Model, key: jax.Array, positions: jax.Array, n_wanted: int
) -> _Sums:
    """Collect at least `n_wanted` deviations of the scores of random data.

    The data come in groups. Each group belongs to one position, and its own
    mean takes the place of the exact score, which would cost N more gradients.
    """
    per_position = math.ceil(n_wanted / len(positions))
    n_groups = math.ceil(per_position / (_ROWS_AT_ONCE - 1))
    n_rows = math.ceil(per_position / n_groups) + 1

    def add(sums: Any, item: Any) -> tuple[Any, None]:
        position, group_key = item
        indices = jax.random.randint(group_key, (n_rows,), 0, model.n_data)
        rows = whitening.single_scores(model, position, indices)
        rows = rows - rows.mean(0)
        squares = rows**2
        products = (squares.sum(1) ** 2 - (squares**2).sum(1)).sum()
        scatter = core.full_precision(jnp.matmul)(rows.T, rows)
        return (sums[0] + scatter, sums[1] + products), None

    n_total = n_groups * len(positions)
    items = jnp.tile(positions, (n_groups, 1)), jax.random.split(key, n_total)
    start = jnp.zeros((model.dim, model.dim)), jnp.zeros(())
    collect = core.compiled(lambda items: jax.lax.scan(add, start, items)[0])
    scatter, products = collect(items)
    return _Sums(
        scatter=np.asarray(scatter, np.float64),
        products=float(products),
        degrees=n_total * (n_rows - 1),
        n_gradients=n_total * n_rows,
    )
