"""Small-step simulation of the Langevin equation for the two-mode target.

It checks the exact autocorrelation times of `langevin_line.py`, which are the
curves of the figure `strong_noise`. The integrator alternates half a kick,
half a drift, the exact friction step, half a drift and half a kick.
"""

from __future__ import annotations

import math
import time

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt

import correlation_runs
import strong_noise_runs

FRICTIONS = (0.25, 1.0, 4.0)
CHAINS = 6400
BLOCKS = 30


def force(x: jax.Array) -> jax.Array:
    """Give the score of one coordinate of the two-mode target."""
    mode = strong_noise_runs.MODE
    return mode * jnp.tanh(mode * x) - x


def block_means(
    friction: float, step: float, length: int, seed: int
) -> npt.NDArray[np.float64]:
    """Average x and x^2 over blocks of independent paths.

    Args:
        friction: Friction of the equation.
        step: Step size.
        length: Number of steps in a block.
        seed: Seed of the run.

    Returns:
        The means of (x, x^2, x^4), shape (3, CHAINS, BLOCKS).
    """
    kept = math.exp(-friction * step)
    fresh = math.sqrt(1 - kept**2)

    def advance(index: jax.Array, carry: tuple) -> tuple:
        x, v, key, sums = carry
        noise = jax.random.normal(jax.random.fold_in(key, index), x.shape)
        x = x + step / 2 * v
        v = kept * v + fresh * noise
        x = x + step / 2 * v
        v = v + step * force(x)
        return x, v, key, sums + jnp.stack([x, x**2, x**4])

    def block(state: tuple, key: jax.Array) -> tuple:
        x, v = state
        start = (x, v, key, jnp.zeros((3, CHAINS)))
        x, v, _, sums = jax.lax.fori_loop(0, length, advance, start)
        return (x, v), sums / length

    keys = jax.random.split(jax.random.key(seed), 3)
    x = strong_noise_runs.modes_start(keys[0], (CHAINS, 1))[:, 0]
    v = jax.random.normal(keys[1], (CHAINS,)) + step / 2 * force(x)
    keys = jax.random.split(keys[2], BLOCKS + 1)
    _, means = jax.jit(lambda s: jax.lax.scan(block, s, keys))((x, v))
    return np.asarray(means[1:]).transpose(1, 2, 0)


def main() -> None:
    """Compare the simulation with the exact times and store both."""
    rows = []
    for number, friction in enumerate(FRICTIONS):
        begin = time.time()
        known = strong_noise_runs.known_times("modes", friction)[:2]
        step = strong_noise_runs.step_for(friction)
        length = round(4 * known[0] / step)
        seed = 4020 + number
        first, square, fourth = block_means(friction, step, length, seed)
        second = square.mean()
        spread = fourth.mean() - second**2
        estimates = [
            step
            * correlation_runs.block_estimate(first[..., None], length, second),
            step
            * correlation_runs.block_estimate(
                square[..., None] - second, length, spread
            ),
        ]
        rows.append(
            {
                "friction": friction,
                "step": step,
                "times": np.array(estimates),
                "known": np.array(known),
                "variance": second,
                "seed": seed,
                "seconds": time.time() - begin,
            }
        )
        print(f"gamma {friction} variance {second:.5f}")
        for (value, error), exact in zip(estimates, known):
            print(
                f"  {value:.4f}({error:.4f}) exact {exact:.4f} "
                f"z {(value - exact) / error:+.2f}",
                flush=True,
            )
    np.savez(
        strong_noise_runs.DATA / "strong_noise_langevin.npz",
        chains=CHAINS,
        blocks=BLOCKS,
        **{name: np.array([row[name] for row in rows]) for name in rows[0]},
    )


if __name__ == "__main__":
    main()
