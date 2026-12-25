# SPDX-License-Identifier: MIT
"""Exact stationary laws of the samplers on Gaussian posteriors.

If the score errors of the data do not depend on x, one step with a given batch
is an affine map of the state and of its Gaussian random numbers. This module
reads that map off the kernel by evaluating it at unit vectors, averages over a
finite list of batches, and solves the linear equation for the stationary
second moments. No Monte Carlo is involved.
"""

from typing import Any, NamedTuple

import jax
from jax import flatten_util
import jax.numpy as jnp
import numpy as np
import pytest

from rtsampler import core


class AffineMaps(NamedTuple):
    """Maps z' = state z + noise xi + shift, one for each batch.

    Attributes:
        state: Shape (n_batches, S + D, S). The last D rows give the recorded
            position.
        noise: Shape (n_batches, S + D, R) for R random numbers.
        shift: Shape (n_batches, S + D).
    """

    state: np.ndarray
    noise: np.ndarray
    shift: np.ndarray


def gaussian_model(precision: np.ndarray, errors: np.ndarray) -> core.Model:
    """Build the posterior N(0, precision^-1) with constant score errors.

    Args:
        precision: Matrix H, shape (D, D).
        errors: Errors e_i with the sum zero, shape (N, D). The estimate of the
            score from datum i is -H x + e_i.
    """
    matrix, vectors = jnp.asarray(precision), jnp.asarray(errors)
    n_data, dim = vectors.shape

    def loss(x: jax.Array) -> jax.Array:
        return x @ matrix @ x / 2

    def batch(x: jax.Array, indices: jax.Array) -> core.Batch:
        return core.dense_batch(vectors[indices] - matrix @ x)

    return core.Model(dim, n_data, loss, batch)


def isotropic_errors(dim: int, batch_size: int, variance: float) -> np.ndarray:
    """Return score errors along all axes, shape (2 D, D).

    The mean of B independent draws has the given variance in each coordinate.
    """
    axes = np.concatenate([np.eye(dim), -np.eye(dim)])
    return axes * np.sqrt(dim * batch_size * variance)


def known_noise(
    spread: np.ndarray, repeats: int
) -> tuple[np.ndarray, np.ndarray]:
    """Construct data whose batches all have the same scatter.

    Batch k consists of the errors m_k + c_j, j = 1, ..., B. The means m_k run
    over all sign combinations of the columns of a root of V, so their
    covariance is V, and V is the unbiased estimate of this covariance from any
    single batch. An estimated covariance is then equal to the true one.

    Args:
        spread: Vectors c_j with the sum zero, shape (B / repeats, D).
        repeats: 1 if a sampler uses the scatter of the whole batch, 2 if it
            uses the scatter of each half.

    Returns:
        The errors, shape (N, D), and the batches, shape (n_batches, B).
    """
    size = len(spread)
    values, vectors = np.linalg.eigh(spread.T @ spread / (size * (size - 1)))
    kept = values > 1e-12 * values[-1]
    root = vectors[:, kept] * np.sqrt(values[kept] / repeats)
    signs = np.array(list(np.ndindex(*[2] * kept.sum()))) * 2 - 1
    means = signs @ root.T
    batch = np.tile(spread, (repeats, 1))
    errors = (means[:, None] + batch).reshape(-1, spread.shape[1])
    return errors, np.arange(len(errors)).reshape(len(means), -1)


def affine_maps(
    step: core.Step,
    template: Any,
    params: Any,
    batches: Any,
    n_draws: int,
) -> AffineMaps:
    """Read the affine map of a kernel for every batch.

    Args:
        step: The kernel.
        template: Any state, which fixes the shapes.
        params: Parameters of the kernel.
        batches: Inputs of the kernel with a leading axis over the batches.
        n_draws: Number of normal vectors of the shape (D,) in one step.
    """
    flat, unravel = flatten_util.ravel_pytree(template)
    dim = jax.tree.leaves(template)[0].shape[0]

    def advance(vector: jax.Array, noise: jax.Array, batch: Any) -> jax.Array:
        draws = iter(noise.reshape(n_draws, dim))
        with pytest.MonkeyPatch.context() as patch:
            patch.setattr(jax.random, "normal", lambda *_, **__: next(draws))
            state, info = step(
                unravel(vector), params, batch, jax.random.key(0)
            )
        flat, _ = flatten_util.ravel_pytree(state)
        return jnp.concatenate([flat, info.record])

    n_state, n_noise = flat.size, n_draws * dim
    everywhere = jax.jit(jax.vmap(advance, (None, None, 0)))
    zero_state, zero_noise = jnp.zeros(n_state), jnp.zeros(n_noise)
    shift = everywhere(zero_state, zero_noise, batches)
    of_state = [
        everywhere(unit, zero_noise, batches) - shift
        for unit in jnp.eye(n_state)
    ]
    of_noise = [
        everywhere(zero_state, unit, batches) - shift
        for unit in jnp.eye(n_noise)
    ]
    maps = AffineMaps(
        np.stack(of_state, axis=2),
        np.stack(of_noise, axis=2),
        np.asarray(shift),
    )

    # The map must also hold away from the unit vectors.
    rng = np.random.default_rng(0)
    vector, noise = 3 * rng.normal(size=n_state), 3 * rng.normal(size=n_noise)
    expected = maps.state @ vector + maps.noise @ noise + maps.shift
    np.testing.assert_allclose(
        everywhere(vector, noise, batches), expected, atol=1e-11
    )
    return maps


def compose(maps: AffineMaps, n_steps: int) -> AffineMaps:
    """Combine every group of consecutive steps into one map.

    Args:
        maps: Maps of single steps. The steps of a group follow each other.
        n_steps: Number of steps in a group.

    Returns:
        The maps of the groups. The record is that of the last step.
    """
    size = maps.state.shape[2]
    groups = [array.reshape(-1, n_steps, *array.shape[1:]) for array in maps]
    state, noise, shift = (array[:, 0] for array in groups)
    for index in range(1, n_steps):
        now = groups[0][:, index]
        noise = np.concatenate(
            [now @ noise[:, :size], groups[1][:, index]], axis=2
        )
        moved = np.einsum("bij,bj->bi", now, shift[:, :size])
        shift = moved + groups[2][:, index]
        state = now @ state[:, :size]
    return AffineMaps(state, noise, shift)


def stationary_moments(maps: AffineMaps) -> tuple[np.ndarray, np.ndarray]:
    """Solve for the second moments under the stationary law.

    The batches are drawn independently and with equal probabilities.

    Returns:
        E zz' of the state, shape (S, S), and E xx' of the recorded position,
        shape (D, D).
    """
    size = maps.state.shape[2]
    now = maps.state[:, :size]
    transfer = np.einsum("bij,bkl->ikjl", now, now) / len(now)
    transfer = transfer.reshape(size**2, size**2)
    assert np.abs(np.linalg.eigvals(transfer)).max() < 1

    # Terms of E z'z'' that do not contain the second moments of z.
    mean = np.linalg.solve(
        np.eye(size) - now.mean(0), maps.shift.mean(0)[:size]
    )
    drift = np.einsum("bij,j,bk->ik", maps.state, mean, maps.shift)
    known = drift + drift.T + maps.shift.T @ maps.shift
    known += np.einsum("bij,bkj->ik", maps.noise, maps.noise)
    known /= len(now)
    moments = np.linalg.solve(
        np.eye(size**2) - transfer, known[:size, :size].ravel()
    ).reshape(size, size)

    record = maps.state[:, size:]
    recorded = np.einsum("bij,jk,blk->il", record, moments, record) / len(now)
    return moments, recorded + known[size:, size:]


def spectrum_relative_to(
    moments: np.ndarray, precision: np.ndarray
) -> np.ndarray:
    """Return the eigenvalues of H^(1/2) S H^(1/2), all 1 if S = H^-1."""
    root = np.linalg.cholesky(precision)
    return np.linalg.eigvalsh(root.T @ moments @ root)
