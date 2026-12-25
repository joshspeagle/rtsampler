"""Runs for the figure `directions`, panel b: a chain without noise in E^perp.

The target is N(0, I_D) with D = 10. The noise of a kick acts in the first
k = 5 coordinates only, with the variance sigma^2 D / k in each of them, and
the ray tracer runs without a refresh. The noise friction is one.
"""

from __future__ import annotations

import pathlib
import time

import jax
import numpy as np
import rtsampler
from rtsampler import chains
from rtsampler import kicks
from rtsampler import steps

import uneven_noise

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

DIM, NOISY = 10, 5
STEP_SIZE = 0.02
NOISE_FRICTION = 1.0
N_CHAINS = 64


def run(n_steps: int, thin: int, key: jax.Array) -> np.ndarray:
    """Run chains from draws of the target.

    Args:
        n_steps: Number of steps.
        thin: Number of steps between two records.
        key: Random key.

    Returns:
        Positions at the records, shape (N_CHAINS, n_steps // thin, DIM).
    """
    shares = np.repeat([DIM / NOISY, 0.0], [NOISY, DIM - NOISY])
    model = uneven_noise.model(DIM, 2 * NOISE_FRICTION / STEP_SIZE, shares)
    keys = jax.random.split(key, 3)
    states = steps.RayState(
        jax.random.normal(keys[0], (N_CHAINS, DIM)),
        jax.vmap(kicks.unit)(jax.random.normal(keys[1], (N_CHAINS, DIM))),
    )
    _, trace = chains.run_chains(
        steps.ray(model),
        states,
        steps.RayParams(STEP_SIZE, 0.0),
        chains.batch_indices(model, uneven_noise.BATCH_SIZE),
        keys[2],
        n_steps,
        observe=lambda x: x,
        thin=thin,
    )
    return np.asarray(trace.draws, dtype=float)


def main() -> None:
    """Run the chains, print a summary and store the paths."""
    begin = time.perf_counter()
    # Paths of the figure: one record per 0.1 units of time, 200 units.
    paths = run(10_000, 5, jax.random.key(7100))
    # Long runs for the variances after the collapse.
    long = run(200_000, 50, jax.random.key(7101))
    still = np.abs(np.diff(paths[..., NOISY:], axis=1)).max(axis=2)
    moving = still > 1e-3
    last = moving.shape[1] - moving[:, ::-1].argmax(axis=1)
    last = np.where(moving.any(axis=1), last, 0) * 5 * STEP_SIZE
    late = long[:, 1_000:]
    blocks = (late[..., :NOISY] ** 2).mean(axis=(1, 2))
    variance, error = blocks.mean(), blocks.std(ddof=1) / N_CHAINS**0.5
    rest = np.abs(late[..., NOISY:]).max()
    print(
        f"time of the last motion: median {np.median(last):.1f}, "
        f"largest {last.max():.1f}"
    )
    print(
        f"variance with noise after the collapse {variance:.4f}({error:.4f}), "
        f"law {(DIM - 1) / (NOISY - 1):.4f}"
    )
    print(f"largest coordinate without noise after time 1000: {rest:.2e}")
    seconds = time.perf_counter() - begin
    np.savez(
        DATA / "collapse.npz",
        paths=paths[:8],
        spacing=5 * STEP_SIZE,
        last_motion=last,
        variance=variance,
        variance_error=error,
        largest_rest=rest,
        dim=DIM,
        noisy=NOISY,
        step_size=STEP_SIZE,
        noise_friction=NOISE_FRICTION,
        package=PACKAGE,
        wall_seconds=seconds,
    )
    print(f"{seconds:.0f} s")


if __name__ == "__main__":
    main()
