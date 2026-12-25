"""Supplement IV.3 figure (Paper 2): batch-size sensitivity on three posteriors.

Panel (a) shows the automatic step over the one for batches of 16 observations.
Panel (b) shows the cost of an effective draw along the principal direction with
the largest predicted cost, in passes through the data. The dashed lines are the
predictions of the theorem on the cost. Reads data/bands_NAME_B*_s1.npz and
data/price_NAME_B*_s1.npz. Writes figures/batch_size.pdf and
numbers/batch_size.tex.
"""

from __future__ import annotations

import math
import pathlib

import figkit
from matplotlib import axes
import matplotlib.pyplot as plt
import numpy as np
import plotstyle

import labels
import limits
import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent
SIZES = (4, 8, 16, 32, 64, 128)
MARKERS = {"gauss_unequal": "o", "housing_student": "s", "binary": "^"}
# The posteriors in which the noise limits the step for every batch size.
REGRESSIONS = ("housing_student", "binary")


def load(name: str) -> dict[str, np.ndarray]:
    """Collect the runs of one posterior.

    Args:
        name: Key of the posterior.

    Returns:
        One entry per batch size: the batch size, its share of the data, the
        step, the largest cost with its prediction and its relative standard
        error, and the smallest and the largest ratio of a variance.
    """
    rows = []
    for size in SIZES:
        path = ROOT / "data" / f"bands_{name}_B{size}_s1.npz"
        cost_path = ROOT / "data" / f"price_{name}_B{size}_s1.npz"
        if not cost_path.exists():
            print(f"{name}: no runs with batches of {size}")
            continue
        run, cost = np.load(path), np.load(cost_path)
        predicted = cost["data_passes"] + cost["refresh_passes"]
        dearest = int(np.argmax(predicted))
        lags = math.ceil(
            5
            * float(run["relaxation_steps"][dearest])
            / float(run["steps_per_block"])
        )
        n_blocks = np.prod(run["ours_blocks"].shape[:2])
        rows.append(
            (
                size,
                size / float(run["n_data"]),
                float(run["step_size"]),
                float(cost["measured_passes"][dearest]),
                float(predicted[dearest]),
                math.sqrt(2 * (2 * max(lags, 1) + 1) / n_blocks),
                float(run["ours_ratio"].min()),
                float(run["ours_ratio"].max()),
            )
        )
    keys = "size share step cost predicted error low high".split()
    columns = zip(*rows, strict=True)
    return {k: np.array(v) for k, v in zip(keys, columns, strict=True)}


def draw(left: axes.Axes, right: axes.Axes, runs: dict[str, dict]) -> None:
    """Draw both panels."""
    names = dict(labels.ROWS)
    sizes = np.array(SIZES, dtype=float)
    left.plot(sizes, sizes / 16, **marks.LAW)
    for name, run in runs.items():
        style = {
            "color": figkit.OURS,
            "marker": MARKERS[name],
            "ms": 4.5,
            "lw": 1.2,
        }
        step = run["step"] / run["step"][run["size"] == 16]
        left.plot(run["size"], step, label=names[name], **style)
        right.plot(run["size"], run["predicted"], zorder=2, **marks.LAW)
        right.errorbar(
            run["size"],
            run["cost"],
            run["cost"] * run["error"],
            zorder=3,
            **(style | {"lw": 0, "elinewidth": 1.0}),
        )
    left.legend(
        loc="upper left",
        frameon=False,
        fontsize=figkit.SMALL - 0.8,
        handlelength=1.5,
        borderpad=0.1,
    )
    left.text(7.0, 0.22, "proportional to $B$", ha="left", va="center")
    for ax in (left, right):
        ax.set_xscale("log", base=2)
        ax.set_yscale("log")
        ax.set_xlim(3.2, 160)
        ax.set_xticks(SIZES, [str(size) for size in SIZES])
        ax.minorticks_off()
        ax.set_xlabel("Batch Size $B$")
    left.set_ylim(0.12, 40)
    left.set_yticks([0.25, 1, 4, 16], ["0.25", "1", "4", "16"])
    right.set_ylim(0.8, 30)
    right.set_yticks([1, 2, 5, 10, 20], ["1", "2", "5", "10", "20"])
    left.set_ylabel("Automatic Step Relative to $B = 16$")
    right.set_ylabel("Passes per Effective Sample")


def numbers(runs: dict[str, dict]) -> dict[str, str]:
    """Return the numbers of the text.

    `Least` and `Most` are the extreme ratios of a sampled to a true variance
    over all runs. `Change` is the largest deviation of the cost of the two
    regressions from the cost at 16, in percent. `Error` is the largest standard
    error of a cost, in percent.
    """
    changes = []
    for name in REGRESSIONS:
        run = runs[name]
        reference = run["cost"][run["size"] == 16]
        changes.append(np.abs(run["cost"] / reference - 1).max())
    errors = [run["error"].max() for run in runs.values()]
    return {
        "Least": limits.at_least(min(r["low"].min() for r in runs.values()), 2),
        "Most": limits.at_most(max(r["high"].max() for r in runs.values()), 2),
        "Change": limits.at_most(100 * max(changes)),
        "Error": limits.at_most(100 * max(errors)),
        "Runs": str(sum(len(run["size"]) for run in runs.values())),
    }


def main() -> None:
    """Draw the figure and write the macros of its numbers."""
    plotstyle.use_style(journal="jmlr")
    plotstyle.verify_style()
    runs = {name: load(name) for name in MARKERS}
    fig, (left, right) = plt.subplots(
        1, 2, figsize=plotstyle.figsize("text", 2.5 / 6.0)
    )
    draw(left, right, runs)
    figkit.panel(left, "a", "automatic step")
    figkit.panel(right, "b", "most expensive direction")
    fig.tight_layout(w_pad=2.0)
    figkit.save(fig, ROOT / "figures" / "batch_size")
    for name, run in runs.items():
        for row in zip(*run.values(), strict=True):
            print(name, " ".join(f"{value:.4g}" for value in row))
    text = ["% Written by scripts/batch_size.py. Do not edit."]
    text += [
        f"\\newcommand{{\\BatchSize{k}}}{{{v}}}"
        for k, v in numbers(runs).items()
    ]
    path = ROOT / "numbers" / "batch_size.tex"
    path.write_text("\n".join(text) + "\n", encoding="utf-8")
    print("\n".join(text))


if __name__ == "__main__":
    main()
