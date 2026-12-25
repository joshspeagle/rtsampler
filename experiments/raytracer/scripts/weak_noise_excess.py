"""Two further runs for the excess of the slope in the figure `weak_noise`.

Usage: python weak_noise_excess.py

In panel (a) the shift of L on the logistic regression is larger than predicted.
Both runs change the settings of the figure such that a term of higher order
would grow. The first one has twice the step and the same sigma h, and the
second one has the same step and twice the noise. The settings were fixed before
the runs, and the predictions come from the reference run of the figure.
"""

from __future__ import annotations

import math
import pathlib
import time

import jax
import numpy as np
import rtsampler

import normal_noise
import weak_noise_runs as runs
import weak_noise_targets

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name
BLOCKS = 10
NAMES = ("L", "exp", "x", "x^2", "cos")

# Step, number of steps, variance of the noise and seed.
SETTINGS = {"step": (0.2, 8, 3.0, 3090), "noise": (0.1, 15, 48.0, 3091)}


def run(
    target: weak_noise_targets.Target,
    step_size: float,
    n_steps: int,
    variance: float,
    seed: int,
) -> tuple[np.ndarray, np.ndarray, float]:
    """Measure the shifts that the noise causes, with common random numbers.

    Args:
        target: The logistic regression.
        step_size: Step h.
        n_steps: Number of steps in a trajectory.
        variance: Variance sigma^2 of the noise.
        seed: Seed of the run.

    Returns:
        The shifts of the functions, shape (5,), their standard errors, shape
        (5,), and the predicted relative rise of the temperature.
    """
    start_key, run_key = jax.random.split(jax.random.key(seed))
    setup = (
        runs.moving("constant_speed"),
        target.start(start_key, runs.CHAINS),
        runs.steps.TrajectoryParams(step_size),
        normal_noise.trajectory_words(n_steps),
        runs.BLOCK,
    )
    draws, failed = runs.paired(
        setup,
        lambda s: normal_noise.noisy_model(target.dim, target.loss, s),
        math.sqrt(variance),
        run_key,
        BLOCKS,
        weak_noise_targets.functions(target),
    )
    if failed:
        raise RuntimeError("a chain left the range of finite numbers")
    means = draws.mean(axis=2)
    change = means[1] - means[0]
    error = change.std(axis=0, ddof=1) / math.sqrt(runs.CHAINS)
    rise = target.dim / (target.dim - 1) * variance * step_size**2 / 12
    return change.mean(axis=0), error, rise


def main() -> None:
    """Run both settings and store the ratios to the prediction."""
    target = weak_noise_targets.TARGETS["logistic"]()
    # The reference run of the figure, with its key.
    key = jax.random.split(jax.random.key(3003), 3)[2]
    moments, _ = runs.reference(target, key)
    spread = np.sqrt(moments[1] - moments[0] ** 2)
    stored = {}
    for name, settings in SETTINGS.items():
        begin = time.perf_counter()
        change, error, rise = run(target, *settings)
        predicted = rise * moments[2]
        stored |= {
            f"{name}_shift": change / spread,
            f"{name}_error": error / spread,
            f"{name}_predicted": predicted / spread,
        }
        for label, c, e, p in zip(NAMES, change, error, predicted, strict=True):
            print(
                f"{name} {label}: shift {c:+.5f}({e:.5f}) predicted {p:+.5f}",
                f"ratio {c / p:.3f}({abs(e / p):.3f})",
                flush=True,
            )
        stored[f"{name}_seconds"] = time.perf_counter() - begin
    np.savez(DATA / "weak_noise_excess.npz", **stored, package=PACKAGE)


if __name__ == "__main__":
    main()
