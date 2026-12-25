"""Predict the price of a draw along every principal direction of a posterior.

The price of the data is w'C S C w / (w'C w) and that of the refresh is
4 B tanh(gamma h / 2) / h^2 times |C w|^2 / (w'C w), both over the number of
data. Here C is the posterior covariance from the reference, w a principal
direction and S the covariance of the score estimate from one datum, averaged
over batches at the positions at which the run of `bands.py` starts. We repeat
its warm-up with the same key and find the same positions.

If C comes from draws, its errors add up in C w. We then take the two factors C
in each formula from different chains, which removes this bias.

Usage: price.py NAME [seed=1] [batch_size=16]
"""

from __future__ import annotations

import sys

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import core

import bench
import problems

N_BATCHES = 4000


def covariances(name: str, exact: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Return two estimates of the covariance with independent errors.

    Args:
        name: Name of the posterior.
        exact: Reference covariance, shape (D, D), returned twice if there are
            no stored draws.

    Returns:
        Two matrices of shape (D, D).
    """
    paths = sorted((problems.DATA / "chains").glob(f"{name}_[0-9].npz"))
    if len(paths) < 2:
        return exact, exact
    draws = [np.load(path)["draws"] for path in paths]
    middle = len(draws) // 2
    halves = [np.concatenate(draws[:middle]), np.concatenate(draws[middle:])]
    first, second = (np.cov(half, rowvar=False) for half in halves)
    return first, second


def data_price(
    model: core.Model,
    positions: jax.Array,
    key: jax.Array,
    first: np.ndarray,
    second: np.ndarray,
    batch_size: int,
) -> np.ndarray:
    """Average the products u'g g'v of centered scores of single data.

    Args:
        model: Posterior.
        positions: Positions of the chains, shape (C, D).
        key: Random key.
        first: Vectors u, shape (n, D).
        second: Vectors v, shape (n, D).
        batch_size: Number of data per batch.

    Returns:
        One number per pair of vectors, shape (n,).
    """
    n_chains = positions.shape[0]
    n_each = N_BATCHES // n_chains
    left, right = jnp.asarray(first), jnp.asarray(second)

    def one(position: jax.Array, chain_key: jax.Array) -> jax.Array:
        chosen = core.independent_batches(
            chain_key, n_each, model.n_data, batch_size
        )

        def products(indices: jax.Array) -> jax.Array:
            batch = model.batch(position, indices)
            u = jax.vmap(batch.mv)(left)
            v = jax.vmap(batch.mv)(right)
            u = u - u.mean(1, keepdims=True)
            return (u * v).sum(1) / (u.shape[1] - 1)

        return jax.lax.map(products, chosen).mean(0)

    run = jax.jit(lambda pair: one(*pair))
    keys = jax.random.split(key, n_chains)
    return np.mean(
        [np.asarray(run(pair)) for pair in zip(positions, keys, strict=True)],
        axis=0,
    )


def main() -> None:
    """Compute the prices and store them."""
    name = sys.argv[1]
    seed = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    batch_size = int(sys.argv[3]) if len(sys.argv) > 3 else 16
    path = problems.DATA / f"bands_{name}_B{batch_size}_s{seed}.npz"
    run = np.load(path)
    problem = problems.ALL[name]()
    model = problem.model
    keys = jax.random.split(jax.random.key(seed), 3 + len(bench.SAMPLERS))
    n_chains = int(run["n_chains"])
    found = bench.warm(
        problem, keys[0], batch_size=batch_size, n_chains=n_chains
    )
    step_size, friction = found.params
    if not np.isclose(step_size, run["step_size"], rtol=1e-9):
        raise ValueError("The warm-up differs from the stored run.")
    whitener = np.asarray(problem.whitener())
    axes = whitener / np.linalg.norm(whitener, axis=1, keepdims=True)
    first, second = covariances(name, problem.covariance)
    spread = np.einsum("nd,nd->n", axes @ problem.covariance, axes)
    left, right = axes @ first, axes @ second
    data = data_price(
        model, found.states.position, keys[2], left, right, batch_size
    )
    data = data / spread / model.n_data
    refresh = (
        4
        * np.tanh(friction * step_size / 2)
        / step_size**2
        * (left * right).sum(1)
        / spread
        * batch_size
        / model.n_data
    )
    old = run["data_passes"] + run["refresh_passes"]
    new = data + refresh
    measured = run["ours_steps_per_draw"] * batch_size / model.n_data
    for label, values in (("diagonal", old), ("full", new)):
        ratio = measured / values
        print(
            f"{name:16s} {label:8s} median {np.median(ratio):.3f}, range "
            f"{ratio.min():.3f} to {ratio.max():.3f}, quantiles "
            f"{np.quantile(ratio, [0.05, 0.95]).round(3)}, predicted "
            f"{values.min():.3g} to {values.max():.3g}, measured "
            f"{measured.min():.3g} to {measured.max():.3g}",
            flush=True,
        )
    np.savez(
        problems.DATA / f"price_{name}_B{batch_size}_s{seed}.npz",
        data_passes=data,
        refresh_passes=refresh,
        measured_passes=measured,
    )


if __name__ == "__main__":
    main()
