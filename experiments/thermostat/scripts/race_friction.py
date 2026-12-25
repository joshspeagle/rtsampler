"""Find the best step and the best friction of SGHMC in the race.

Usage: race_friction.py NAME PASSES
In the other runs of the race SGHMC has the added friction 0.7 of our sampler.
A larger one makes all temperatures more equal, because it comes with noise of
the same size in all directions, but it slows the chain down. This script tunes
it together with the step and with knowledge of the truth. The friction is a
multiple, the ratio, of the friction that balances the mean noise. The search
starts at the step of our sampler and the ratio 4, compares the point with its
neighbors at half and twice the step and at half and twice the ratio, moves to
the best one, and stops if all four neighbors are worse. SGNHT is not tuned in
this way, because its errors agree with those of SGHMC in three digits.
"""

from __future__ import annotations

import pathlib
import subprocess
import sys

import numpy as np

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
START = (1.0, 4.0)
MAX_RUNS = 25


def last_error(name: str, passes: str, multiple: float, ratio: float) -> float:
    """Return the last error of the variances, and run SGHMC if needed."""
    setting = f"x{multiple:g}_r{ratio:g}"
    path = DATA / f"race_{name}_sghmc_tuned_{setting}_B16.npz"
    if not path.exists():
        command = [sys.executable, "-u", "race.py", name, "sghmc_tuned", passes]
        subprocess.run(
            [*command, f"{multiple:g}", "16", f"{ratio:g}"],
            check=True,
            cwd=HERE,
        )
    with np.load(path) as run:
        error = float(run["variances"][-1])
    return error if np.isfinite(error) else np.inf


def main() -> None:
    """Search the best point and print all of them."""
    name, passes = sys.argv[1:3]
    errors = {START: last_error(name, passes, *START)}
    best = START
    while len(errors) < MAX_RUNS:
        step, ratio = best
        neighbors = (
            (step, 2 * ratio),
            (step, ratio / 2),
            (2 * step, ratio),
            (step / 2, ratio),
        )
        for point in neighbors:
            if point not in errors:
                errors[point] = last_error(name, passes, *point)
        found = min(errors, key=lambda point: errors[point])
        if found == best:
            break
        best = found
    row = ", ".join(f"x{m:g} r{r:g} {e:.4f}" for (m, r), e in errors.items())
    state = "all neighbors worse" if len(errors) < MAX_RUNS else "NOT FINISHED"
    print(f"{name}: best x{best[0]:g} r{best[1]:g}, {state}: {row}", flush=True)


if __name__ == "__main__":
    main()
