"""Add up the computing time of all runs of the paper."""

from __future__ import annotations

import json
import pathlib

import runtimes

import macros

HERE = pathlib.Path(__file__).resolve().parent


def published_code_seconds() -> float:
    """Return the time of the runs with the published code."""
    path = HERE.parent / "data" / "published_code" / "runs.jsonl"
    rows = map(json.loads, path.read_text(encoding="utf-8").splitlines())
    return sum({row["prefix"]: row["wall_s"] for row in rows}.values())


def main() -> None:
    """Write the total time in hours, and print the time of each script."""
    runs = runtimes.final_runs(HERE.parent / "logs", HERE)
    totals = {"published code": published_code_seconds()}
    for (script, _), seconds in runs.items():
        totals[script] = totals.get(script, 0.0) + seconds
    for script, seconds in sorted(totals.items()):
        print(f"{script:28s} {seconds / 3600:7.2f} h")
    hours = sum(totals.values()) / 3600
    print(f"{len(runs)} runs, {hours:.2f} h")
    macros.write("compute", {"Hours": f"{hours:.0f}"})


if __name__ == "__main__":
    main()
