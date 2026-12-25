"""Shift of the posterior means that skewed gradient errors cause.

mCCAdL and NOGIN multiply the noise n of a batch by a friction that comes from
the same batch. If e is the error of a score estimate from one datum, then
E[Z n] = h^3 E[e |e|^2] / B^2, which acts like a constant force and moves the
mean of a normal posterior with the precision matrix H by c h^2 / B^2 times
H^-1 E[e |e|^2], with c = 1/2 for mCCAdL and c = 1/4 for NOGIN.

Usage: skew.py NAME ...
Writes data/skew_NAME.npz with H^-1 E[e |e|^2] in units of the posterior
standard deviations of the principal directions, averaged over positions from a
normal approximation of the posterior, and prints the predicted shifts at the
step sizes of the comparison next to the measured errors of the means.
"""

from __future__ import annotations

import sys

import jax
import jax.numpy as jnp
import numpy as np

import problems

BATCH_SIZE = 16
CHUNK = 256
N_POSITIONS = 6
FACTORS = {"mccadl": 0.5, "nogin": 0.25}


def third_moment(problem: problems.Problem) -> np.ndarray:
    """Return the mean of E[e |e|^2] over random positions, shape (D,)."""
    model = problem.model
    root = np.linalg.pinv(np.asarray(problem.whitener()))
    rng = np.random.default_rng(3)

    @jax.jit
    def estimates(position: jax.Array, indices: jax.Array) -> jax.Array:
        batch = model.batch(position, indices)
        return jax.vmap(batch.mv)(jnp.eye(model.dim)).T

    starts = range(0, model.n_data // CHUNK * CHUNK, CHUNK)
    total = np.zeros(model.dim)
    for _ in range(N_POSITIONS):
        draw = root @ rng.standard_normal(model.dim)
        position = jnp.asarray(np.asarray(problem.mean) + draw)
        parts = [estimates(position, jnp.arange(k, k + CHUNK)) for k in starts]
        errors = np.concatenate([np.asarray(part) for part in parts])
        errors -= errors.mean(0)
        weights = (errors**2).sum(1)
        total += weights @ errors / len(errors) / N_POSITIONS
    return total


def main() -> None:
    """Compute, store and compare the shifts."""
    for name in sys.argv[1:]:
        problem = problems.ALL[name]()
        whitener = np.asarray(problem.whitener())
        root = np.linalg.pinv(whitener)
        shift = whitener @ (root @ (root.T @ third_moment(problem)))
        np.savez(problems.DATA / f"skew_{name}.npz", shift=shift)
        for sampler, factor in FACTORS.items():
            pattern = f"race_{name}_{sampler}_x*_B{BATCH_SIZE}.npz"
            for path in sorted(problems.DATA.glob(pattern)):
                with np.load(path) as run:
                    step_size = float(run["step_size"])
                    measured = float(run["means"][-1])
                    multiple = float(run["multiple"])
                moved = factor * step_size**2 / BATCH_SIZE**2 * shift
                print(
                    f"{name:16s} {sampler:7s} x{multiple:<5g} predicted "
                    f"{np.sqrt(np.mean(moved**2)):.3f} measured {measured:.3f}",
                    flush=True,
                )


if __name__ == "__main__":
    main()
