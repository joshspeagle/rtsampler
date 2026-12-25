"""Runs for the figure `directions`: temperature against share of the noise.

The target is N(0, I_D) with D = 2,000. The noise of a kick is normal and has
the variance sigma^2 C_i along axis i. Eight groups of axes have the shares C
from 0 to 5, and their mean over all axes is 1. The ray tracer runs without a
refresh and with a partial refresh whose friction equals the one of the noise.
"""

from __future__ import annotations

import pathlib
import time
from typing import Any

import jax
import jax.numpy as jnp
import numpy as np
import rtsampler
from rtsampler import chains
from rtsampler import kicks
from rtsampler import laws
from rtsampler import steps

import uneven_noise

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

SHARES = np.array([0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 5.0])
COUNTS = np.array([390, 680, 400, 200, 160, 80, 50, 40])
STEP_SIZE = 0.02
NOISE_FRICTION = 1.0


def temperatures(
    refresh_friction: float,
    key: jax.Array,
    n_chains: int = 8,
    n_steps: int = 40_000,
) -> tuple[np.ndarray, np.ndarray]:
    """Measure the mean of x_i^2 in each group of axes.

    Args:
        refresh_friction: Friction gamma_r of the partial refresh.
        key: Random key.
        n_chains: Number of chains, which start from draws of the target.
        n_steps: Number of steps per chain after a burn-in of 4,000 steps.

    Returns:
        The temperatures of the groups, followed by the mean over all axes, and
        their standard errors from ten blocks per chain, shape (9,) each.
    """
    dim = COUNTS.sum()
    model = uneven_noise.model(
        dim, 2 * NOISE_FRICTION / STEP_SIZE, np.repeat(SHARES, COUNTS)
    )
    ends = np.cumsum(COUNTS)

    def observe(x: jax.Array) -> jax.Array:
        sums = jnp.cumsum(x**2)[ends - 1]
        groups = jnp.diff(sums, prepend=0.0) / COUNTS
        return jnp.append(groups, sums[-1] / dim)

    keys = jax.random.split(key, 4)
    states = steps.RayState(
        jax.random.normal(keys[0], (n_chains, dim)),
        jax.vmap(kicks.unit)(jax.random.normal(keys[1], (n_chains, dim))),
    )
    strength = laws.refresh_strength(refresh_friction, STEP_SIZE, dim)
    for part_key, length in ((keys[2], 4_000), (keys[3], n_steps)):
        states, trace = chains.run_chains(
            steps.ray(model),
            states,
            steps.RayParams(STEP_SIZE, strength),
            chains.batch_indices(model, uneven_noise.BATCH_SIZE),
            part_key,
            length,
            observe=observe,
            thin=n_steps // 100 if length == n_steps else 4_000,
            average=True,
        )
    blocks = trace.draws.reshape(n_chains * 10, 10, -1).mean(1)
    return blocks.mean(0), blocks.std(0, ddof=1) / len(blocks) ** 0.5


def main() -> None:
    """Run both cases and store the temperatures."""
    begin = time.perf_counter()
    found: dict[str, Any] = {}
    for number, (name, friction) in enumerate(
        (("none", 0.0), ("partial", NOISE_FRICTION))
    ):
        measured, error = temperatures(friction, jax.random.key(7000 + number))
        law = [laws.temperature(c, NOISE_FRICTION, friction) for c in SHARES]
        found |= {name: measured, f"{name}_error": error, f"{name}_law": law}
        print(f"refresh {name}, mean {measured[-1]:.5f}({error[-1]:.5f})")
        for row in zip(SHARES, measured, error, law, strict=False):
            print("  C {:.1f}  T {:.5f}({:.5f})  law {:.5f}".format(*row))
    seconds = time.perf_counter() - begin
    np.savez(
        DATA / "directions.npz",
        **found,
        shares=SHARES,
        counts=COUNTS,
        step_size=STEP_SIZE,
        noise_friction=NOISE_FRICTION,
        package=PACKAGE,
        wall_seconds=seconds,
    )
    print(f"{seconds:.0f} s")


if __name__ == "__main__":
    main()
