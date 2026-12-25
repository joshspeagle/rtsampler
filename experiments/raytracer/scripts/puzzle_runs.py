"""Collect the critical noise of two published codes for the figure `puzzle`.

The runs use the unmodified C file raytrace.c on N(0, I) with D = 10,000. At
each step size several chains with different noise share the fresh velocities,
the choices of the scheme and the noise vectors. The critical noise comes from
a fit of -a sigma^2 to the change of the median of log pi, averaged over the
gradient evaluations of a trajectory, and its error from a block bootstrap over
10,000 trajectories. The folder `published_driver` contains the driver, the
settings of all runs and the analysis.
"""

from __future__ import annotations

import json
import pathlib

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
NAMES = {"RT": "ray", "HMC": "hmc"}


def main() -> None:
    """Write the points of the figure to one file."""
    path = DATA / "published_code" / "fits.json"
    points = [
        {
            "sampler": NAMES[fit["sampler"]],
            "nominal_step": fit["dphi"],
            "noise": fit["sigma_c"],
            "error": fit["se_sigma_c"],
            "source": fit["prefix"],
        }
        for fit in json.loads(path.read_text(encoding="utf-8"))["fits"]
        if fit["record"] == "cyc" and fit["statistic"] == "median"
    ]
    points.sort(key=lambda row: (row["sampler"], row["nominal_step"]))
    settings = {
        "code": "raytrace.c, commit 0184db2, unmodified",
        "dimension": 10_000,
        "trajectories": 10_000,
        "burn_in": 200,
    }
    text = json.dumps({"settings": settings, "points": points}, indent=1)
    (DATA / "puzzle.json").write_text(text, encoding="utf-8")
    print(text)


if __name__ == "__main__":
    main()
