"""Find the best step of a rival in the race by a search from the middle out.

Usage: race_search.py NAME SAMPLER PASSES
The search runs the middle of the grid and its two neighbors, a factor of two
away. It then goes on by factors of two around the best step so far until this
step has a worse neighbor on both sides. If the last error has one minimum as a
function of the step, this finds the best step of the full grid, also if the
grid would have ended before it. Runs that exist and are newer than the
comparison directions of the posterior are not repeated.
"""

from __future__ import annotations

import pathlib
import subprocess
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
MIDDLE = {"sgld_cv": 0.25}
MAX_RUNS = 9


def last_error(name: str, sampler: str, multiple: float, passes: str) -> float:
    """Return the last error of the variances, and run the sampler if needed."""
    path = DATA / f"race_{name}_{sampler}_x{multiple:g}_B16.npz"
    axes = DATA / f"axes_{name}.npz"
    fresh = path.exists() and (
        not axes.exists() or path.stat().st_mtime > axes.stat().st_mtime
    )
    if not fresh:
        command = [sys.executable, "-u", "race.py", name, sampler, passes]
        subprocess.run([*command, f"{multiple:g}"], check=True, cwd=HERE)
    with np.load(path) as run:
        error = float(run["variances"][-1])
    return error if np.isfinite(error) else np.inf


def main() -> None:
    """Search the best multiple and print all of them."""
    name, sampler, passes = sys.argv[1:4]
    middle = MIDDLE.get(sampler, 1.0)
    errors = {
        m: last_error(name, sampler, m, passes)
        for m in (middle, 2 * middle, middle / 2)
    }
    while len(errors) < MAX_RUNS:
        best = min(errors, key=lambda m: errors[m])
        missing = [m for m in (2 * best, best / 2) if m not in errors]
        if not missing:
            break
        errors[missing[0]] = last_error(name, sampler, missing[0], passes)
    best = min(errors, key=lambda m: errors[m])
    inside = 2 * best in errors and best / 2 in errors
    row = ", ".join(f"x{m:g} {errors[m]:.4f}" for m in sorted(errors))
    print(
        f"{name} {sampler}: best x{best:g}, "
        f"{'inside' if inside else 'NOT INSIDE'} the grid: {row}",
        flush=True,
    )


if __name__ == "__main__":
    main()
