"""Add up the computing time of all runs of the paper.

The times of the reference chains of two posteriors come from their data files,
because their logs do not contain the start of the run. Writes
numbers/compute.tex with the total time, the time of the reference runs with
full gradients, the largest split R-hat of these references, and the effective
numbers of draws of the references from importance sampling.
"""

from __future__ import annotations

import math
import pathlib

import numpy as np
import runtimes

import problems

HERE = pathlib.Path(__file__).resolve().parent
# Scripts whose every run is a reference with full gradients.
REFERENCES = ("nuts_whitened.py",)
# Posteriors whose reference comes from NUTS.
CHAINS = ("amazon", "binary")
# Posteriors whose reference comes from importance sampling.
WEIGHTED = ("cancer", "doctor", "housing_student", "covertype")


def is_reference(script: str, arguments: str) -> bool:
    """Whether a run computed reference values with full gradients."""
    is_network = script == "network_runs.py"
    return script in REFERENCES or (
        is_network and arguments.startswith("reference")
    )


def main() -> None:
    """Write the times in hours, and print the time of each script."""
    runs = runtimes.final_runs(HERE.parent / "logs", HERE)
    references = {
        name: dict(np.load(problems.DATA / f"reference_{name}.npz"))
        for name in CHAINS
    }
    reference = sum(float(references[name]["seconds"].sum()) for name in CHAINS)
    totals = {"nuts_reference.py": reference}
    for (script, arguments), seconds in runs.items():
        totals[script] = totals.get(script, 0.0) + seconds
        if is_reference(script, arguments):
            reference += seconds
    for script, seconds in sorted(totals.items()):
        print(f"{script:24s} {seconds / 3600:7.2f} h")
    rhat = max(float(found["rhat"].max()) for found in references.values())
    effective = [
        float(np.load(problems.DATA / f"reference_{name}.npz")["effective"])
        for name in WEIGHTED
    ]
    least = math.floor(min(effective) / 1000)
    most = math.ceil(max(effective) / 1000)
    macros = {
        "ReferenceEffectiveLeast": f"{least:d}{{,}}000",
        "ReferenceEffectiveMost": f"{most:d}{{,}}000",
        "ComputeHours": f"{sum(totals.values()) / 3600:.0f}",
        "ComputeReference": f"{reference / 3600:.0f}",
        "ReferenceRhat": f"{math.ceil(1000 * rhat) / 1000:.3f}",
    }
    lines = ["% Written by scripts/compute.py from the logs of the runs."]
    for name, value in macros.items():
        lines.append(f"\\newcommand{{\\{name}}}{{{value}}}")
        print(name, value)
    path = HERE.parent / "numbers" / "compute.tex"
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
