"""Runs for the figure `price`: autocorrelation times with refreshes.

The target is the normal law in 400 dimensions. Partial refreshes in every step
raise the total friction to 1. Full refreshes come at the first zero of the
autocorrelation function of x_1, and only the ends of the trajectories count as
draws. The runs without a refresh are those of `strong_noise_runs.py`, with the
same step, so all rules have the same bias at the same friction.
"""

from __future__ import annotations

import math
import pathlib
import time

import jax
import numpy as np
from rtsampler import chains
from rtsampler import laws
from rtsampler import steps

import correlation_runs
import limit_chain
import normal_noise
import strong_noise_runs

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
DIM = strong_noise_runs.DIM
PARTIAL = (0.125, 0.25, 0.5)
FULL = (0.125, 0.25, 0.5, 1.0)
CHAINS = 16
BLOCKS = 100
PER_BLOCK = 8


def partial(friction: float, seed: int) -> dict[str, object]:
    """Measure the times with partial refreshes up to the total friction 1."""
    setting = correlation_runs.Setting(
        step_size=strong_noise_runs.STEP,
        noise_friction=friction,
        refresh_friction=1 - friction,
        block_time=16.0,
        n_chains=CHAINS,
        n_blocks=BLOCKS,
        seed=seed,
    )
    row = correlation_runs.measure(
        strong_noise_runs.normal_loss,
        strong_noise_runs.normal_start,
        DIM,
        setting,
    )
    finite = limit_chain.autocorrelation_times(
        strong_noise_runs.STEP, friction, 1 - friction
    )
    return {
        "rule": "partial",
        "friction": friction,
        "step": strong_noise_runs.STEP,
        "first": row["first"],
        "square": row["square"],
        "variance": row["variance"],
        "finite_step": np.array(finite[:2]),
        "seconds": row["seconds"],
        "seed": seed,
    }


def full(friction: float, seed: int) -> dict[str, object]:
    """Measure the times of the ends of trajectories with full refreshes."""
    begin = time.time()
    angle = laws.refresh_angle(friction)
    n_steps = round(angle / strong_noise_runs.STEP)
    step = angle / n_steps
    sigma = math.sqrt(2 * friction / step)
    keys = jax.random.split(jax.random.key(seed))
    model = normal_noise.noisy_model(DIM, strong_noise_runs.normal_loss, sigma)
    _, trace = chains.run_chains(
        steps.trajectory(model, test=False, full_gradient=False),
        strong_noise_runs.normal_start(keys[0], (CHAINS, DIM)),
        steps.TrajectoryParams(step),
        normal_noise.trajectory_words(n_steps),
        keys[1],
        (BLOCKS + 1) * PER_BLOCK,
        observe=lambda x: (x, x**2, (x**4).mean()),
        thin=PER_BLOCK,
        average=True,
        block_length=PER_BLOCK,
    )
    first, square, fourth = (draws[:, 1:] for draws in trace.draws)
    second = square.mean()
    spread = fourth.mean() - second**2
    estimate = correlation_runs.block_estimate
    left = limit_chain.end_correlation(step, n_steps, sigma**2)
    known = [angle * (1 + r) / (1 - r) for r in (left, left**2)]
    return {
        "rule": "full",
        "friction": friction,
        "step": step,
        "first": angle * estimate(first, PER_BLOCK, second),
        "square": angle * estimate(square - second, PER_BLOCK, spread),
        "variance": second,
        "finite_step": np.array(known),
        "seconds": time.time() - begin,
        "seed": seed,
    }


def main() -> None:
    """Run all settings and store the times."""
    rows = [partial(g, 5000 + n) for n, g in enumerate(PARTIAL)]
    rows += [full(g, 5010 + n) for n, g in enumerate(FULL)]
    for row in rows:
        print(
            f"{row['rule']} gamma_n {row['friction']} h {row['step']:.4f} "
            f"variance {row['variance']:.5f} {row['seconds']:.0f} s"
        )
        for name, known in zip(("first", "square"), row["finite_step"]):
            value, error = row[name]
            print(
                f"  {name} {value:.4f}({error:.4f}) known {known:.4f} "
                f"z {(value - known) / error:+.2f}"
            )
    np.savez(
        DATA / "price.npz",
        dim=DIM,
        chains=CHAINS,
        blocks=BLOCKS,
        package=strong_noise_runs.PACKAGE,
        **{name: np.array([row[name] for row in rows]) for name in rows[0]},
    )


if __name__ == "__main__":
    main()
