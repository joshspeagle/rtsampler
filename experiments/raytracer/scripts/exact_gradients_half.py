"""Runs for Section 8.3: the tested ray tracer with its step and with half.

Usage: python exact_gradients_half.py

On two posteriors chains with the step of the default rule stay at some points
in the tails for a long time. The script repeats the race of
`exact_gradients_runs.py` for the ray tracer with a test, with the step of the
rule and with half of it, and stores the longest stay of a chain at one point.
"""

from __future__ import annotations

import pathlib
import time

import jax
import numpy as np
import rtsampler
from rtsampler import diagnostics
from rtsampler import raytrace
from rtsampler import whitening

import exact_gradients_runs as runs
import posteriors

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

# Budgets whose first step is accepted: the step of the rule and half of it.
BUDGETS = {"curved": (0.01 / 16, 0.01 / 64), "survey": (0.01, 0.01 / 4)}


def longest_stay(draws: np.ndarray) -> int:
    """Return the largest number of repeated draws in a row over all chains.

    Args:
        draws: Positions, shape (C, T, D).
    """
    same = np.all(draws[:, 1:] == draws[:, :-1], axis=2)
    longest = 0
    for chain in same:
        ends = np.flatnonzero(np.diff(np.concatenate([[0], chain, [0]])))
        if len(ends):
            longest = max(longest, int((ends[1::2] - ends[::2]).max()))
    return longest


def run(name: str, budget: float) -> dict[str, np.ndarray]:
    """Run the sampler with one budget for the first step.

    Args:
        name: Name in `posteriors.ALL`.
        budget: Budget for the error of the steps, which sets the first step.

    Returns:
        The step, the gradients per trajectory, the acceptance rate, the cost
        until the goal with its bootstrap interval, the gradients per effective
        square, and the longest stay.
    """
    n_chains, lengths = runs.SETTINGS[name]
    seed = 9000 + 10 * list(posteriors.ALL).index(name)
    model, moments = posteriors.ALL[name]().model, posteriors.moments(name)
    pilot_key, key = jax.random.split(jax.random.key(seed))
    coordinates, starts, _ = runs.pilot(model, pilot_key, n_chains)
    found = raytrace.sample_tested(
        whitening.transformed(model, coordinates),
        jax.random.fold_in(key, 77),
        n_steps=lengths[runs.SAMPLERS.index("tested")],
        n_chains=n_chains,
        start=starts,
        step_budget=budget,
        observe=lambda x: coordinates.to_original(x).astype("float32"),
    )
    draws = np.asarray(found.draws, np.float64)
    needed, resampled = runs.draws_needed(runs.errors(draws, moments), seed + 7)
    squares = (draws - moments.mean) ** 2
    times = diagnostics.autocorrelation_time(squares, 2).time
    low, high = np.percentile(resampled, [2.5, 97.5])
    n_gradients = found.mean_steps
    return {
        "step_size": np.array(float(found.step_size.mean())),
        "gradients": np.array(n_gradients),
        "acceptance": np.array(float(found.acceptance.mean())),
        "cost": np.array(needed * n_gradients),
        "low": np.array(low * n_gradients),
        "high": np.array(high * n_gradients),
        "per_effective": np.array(np.nanmax(times) * n_gradients),
        "longest_stay": np.array(longest_stay(draws)),
    }


def main() -> None:
    """Run both steps on both posteriors and store the results."""
    for name, budgets in BUDGETS.items():
        begin = time.perf_counter()
        stored = {}
        for label, budget in zip(("full", "half"), budgets, strict=True):
            row = run(name, budget)
            stored |= {f"{label}_{key}": value for key, value in row.items()}
            text = " ".join(f"{key}={float(v):.4g}" for key, v in row.items())
            print(f"{name} {label}: {text}", flush=True)
        seconds = time.perf_counter() - begin
        np.savez(
            DATA / f"exact_gradients_half_{name}.npz",
            **stored,
            package=PACKAGE,
            wall_seconds=seconds,
        )


if __name__ == "__main__":
    main()
