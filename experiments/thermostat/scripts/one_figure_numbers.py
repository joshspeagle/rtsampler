"""Numbers of the ablation with one estimate of the noise.

The runs of `one_estimate.py` repeat those of `bands.py` with the same steps,
batches and random numbers, but the friction comes from one estimate of the
noise in place of two halves. The script compares the ratios of the sampled to
the true variances of both versions at the automatic step. Reads
data/one_estimate_*.npz and data/bands_*.npz, prints a table and writes
numbers/one.tex.
"""

from __future__ import annotations

import pathlib

import numpy as np

import labels
import limits

ROOT = pathlib.Path(__file__).resolve().parent.parent
# The posterior on which the noise acts in many directions.
MAIN = "binary"


def compare(name: str) -> dict[str, float] | None:
    """Return the numbers of both versions, or None if there is no run.

    The keys `single` and `halves` hold the average ratio over the directions,
    and `shift` holds the increase of this average in percent if one estimate
    replaces the two halves. `trace` is the trace of the noise matrix Z of a
    kick, which determines the fluctuations of the friction.
    """
    single_path = ROOT / "data" / f"one_estimate_{name}.npz"
    if not single_path.exists():
        return None
    found = {}
    with (
        np.load(single_path) as single,
        np.load(ROOT / "data" / f"bands_{name}_B16_s1.npz") as halves,
    ):
        for version, ratio, error, thermometer in (
            (
                "single",
                single["ratio"],
                single["pooled_error"],
                single["thermometer"],
            ),
            (
                "halves",
                halves["ours_ratio"],
                np.nan,
                halves["ours_thermometer"],
            ),
        ):
            found[version] = float(ratio.mean())
            found[f"{version}_low"] = float(ratio.min())
            found[f"{version}_high"] = float(ratio.max())
            found[f"{version}_error"] = float(error)
            found[f"{version}_thermometer"] = float(thermometer)
        kick = float(halves["step_size"]) ** 2 * float(halves["noise"])
        found["trace"] = kick * int(halves["dim"])
    found["shift"] = 100 * (found["single"] / found["halves"] - 1)
    return found


def main() -> None:
    """Print the table and write the macros."""
    rows = {name: compare(name) for name, _ in labels.ROWS}
    macros = {}
    print("posterior | one estimate: mean, range, thermometer | two halves")
    for name, row in rows.items():
        if row is None:
            print(f"{name:16s} no data")
            continue
        print(
            f"{name:16s} {row['single']:.4f}({row['single_error']:.4f}) "
            f"{row['single_low']:.3f}-{row['single_high']:.3f} "
            f"{row['single_thermometer']:.3f} | {row['halves']:.4f} "
            f"{row['halves_low']:.3f}-{row['halves_high']:.3f} "
            f"{row['halves_thermometer']:.3f} | increase {row['shift']:.2f}% "
            f"| trace {row['trace']:.3g}"
        )
        short = labels.SHORT[name]
        for version in ("single", "halves"):
            title = version.capitalize()
            macros[f"{short}{title}"] = f"{row[version]:.3f}"
            macros[f"{short}{title}Low"] = f"{row[f'{version}_low']:.2f}"
            macros[f"{short}{title}High"] = f"{row[f'{version}_high']:.2f}"
        macros[f"{short}Shift"] = f"{row['shift']:.1f}"
    others = [
        abs(row["shift"])
        for name, row in rows.items()
        if row is not None and name != MAIN
    ]
    # The text says "at most", so this number is rounded up.
    macros["OtherShift"] = limits.at_most(max(others), 1)
    macros["OtherCount"] = labels.NUMBERS[len(others)]
    traces = [
        row["trace"]
        for name, row in rows.items()
        if row is not None and name != MAIN
    ]
    macros["OtherTrace"] = limits.at_most(max(traces), 1)
    macros["Trace"] = f"{rows[MAIN]['trace']:.1f}"
    text = ["% Written by scripts/one_figure_numbers.py. Do not edit."]
    text += [f"\\newcommand{{\\One{k}}}{{{v}}}" for k, v in macros.items()]
    (ROOT / "numbers" / "one.tex").write_text("\n".join(text) + "\n")
    print("\n".join(text))


if __name__ == "__main__":
    main()
