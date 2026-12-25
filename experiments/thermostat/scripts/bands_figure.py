"""Principal-axis variance accuracy at h_auto (Paper 2, Section 5.4).

Both panels have one row per posterior (standardized names matching prose, with
parameter dimension D; redundant N column omitted). A bar spans minimum to
maximum variance ratio across all principal directions. Panel (a) compares our
directional friction against SGNHT on a wide log scale; panel (b) zooms into
our sampler alongside same-batch mCCAdL and NOGIN (row daggers mark the two
largest posteriors where mCCAdL and NOGIN were not run).

Reads data/bands_*.npz and data/multiples_gauss_unequal_B16.npz and writes
figures/bands.pdf and numbers/bands.tex.
"""

from __future__ import annotations

from collections.abc import Iterable
import pathlib
from typing import Any

import figkit
from matplotlib import axes
from matplotlib import patches
import matplotlib.pyplot as plt
import numpy as np
import plotstyle
from scipy import optimize
from scipy import stats

import labels
import limits
import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent
BAND = (0.716, 1.267)
WIDE = (0.04, 20.0)
NARROW = (0.68, 1.64)
WIDE_BARS = (("ours", -0.2), ("sgnht", 0.2))
NARROW_BARS = (("ours", -0.29), ("mccadl", 0.0), ("nogin", 0.29))
DAMPED = ("mccadl", "nogin")
SHIFTS = {"mccadl": 2.2, "nogin": -2.5}
AFFECTED = {"housing": "House", "doctor": "Doctor", "binary": "Binary"}
# Left end of standardized names and right end of D column, in inches.
PLACES = (0.01, 2.08)


def load_runs() -> dict[str, dict[str, np.ndarray]]:
    """Load the runs of all posteriors that are ready, in the common order."""
    runs = {}
    for name, _ in labels.ROWS:
        path = ROOT / "data" / f"bands_{name}_B16_s1.npz"
        if path.exists():
            with np.load(path) as run:
                runs[name] = dict(run)
    return runs


def exact_range(errors: Iterable[np.ndarray]) -> tuple[float, float]:
    """Return the median extremes of the ratios for a sampler without bias."""
    groups = [(float(np.median(group)), len(group)) for group in errors]

    def surplus(margin: float) -> float:
        logs = [d * stats.norm.logcdf(margin / e) for e, d in groups]
        return float(sum(logs) - np.log(0.5))

    largest = max(error for error, _ in groups)
    margin = optimize.brentq(surplus, 0.0, 10 * largest, xtol=1e-12)
    return 1 - margin, 1 + margin


def relative_errors(run: dict[str, np.ndarray]) -> np.ndarray:
    """Return the relative standard errors of our ratios, shape (D,)."""
    return run["ours_error"] / run["ours_ratio"]


def epoch_of(run: dict[str, np.ndarray]) -> tuple[float, float]:
    """Return the duration of an epoch and the heat that shuffling leaves."""
    step, friction = float(run["step_size"]), float(run["friction"])
    per_epoch = float(run["n_data"]) / float(run["batch_size"])
    refresh = 4 * np.tanh(friction * step / 2) / step**2
    spread = np.sqrt(run["refresh_passes"].min() * per_epoch / refresh)
    duration = step * per_epoch / spread
    return duration, 1 - 2 * (1 - np.cos(duration)) / duration**2


def draw_range(
    ax: axes.Axes, sampler: str, ratio: np.ndarray, y: float
) -> None:
    """Draw the bar of a sampler, with a mark at each end."""
    look = marks.points(sampler, size=3.6)
    low, high = float(ratio.min()), float(ratio.max())
    right = ax.get_xlim()[1]
    is_inside = high <= right
    ax.plot(
        [low, high if is_inside else right],
        [y, y],
        color=look["color"],
        lw=1.4,
        zorder=3,
    )
    ends = [low, high] if is_inside else [low]
    ax.plot(ends, [y] * len(ends), zorder=4, **look)
    if not is_inside:
        ax.plot(
            right, y, ">", color=look["color"], ms=4.5, clip_on=False, zorder=4
        )
        ax.annotate(
            f"{high:.2f}",
            (right, y),
            (5.5, SHIFTS.get(sampler, 0.0)),
            textcoords="offset points",
            va="center",
            fontsize=figkit.SMALL - 0.5,
            annotation_clip=False,
        )


def draw_panel(
    ax: axes.Axes,
    runs: dict[str, dict[str, np.ndarray]],
    bars: Iterable[tuple[str, float]],
) -> None:
    """Draw one row for each posterior."""
    marks.prepare_rows(ax, len(runs))
    ax.minorticks_off()
    for value in BAND:
        ax.axvline(value, zorder=2, **marks.LAW)
    for row, run in enumerate(runs.values()):
        low, high = exact_range([relative_errors(run)])
        ax.fill_betweenx(
            [row - 0.42, row + 0.42],
            low,
            high,
            color=figkit.LIGHT,
            lw=0,
            zorder=1,
        )
        for sampler, offset in bars:
            if f"{sampler}_ratio" in run:
                draw_range(ax, sampler, run[f"{sampler}_ratio"], row + offset)


def write_names(ax: axes.Axes, runs: dict[str, dict[str, np.ndarray]]) -> None:
    """Write standardized names (with dagger if mCCAdL/NOGIN not run) and D."""
    names = dict(labels.ROWS)
    row_labels = []
    for name, run in runs.items():
        text = names[name]
        if not any(f"{s}_ratio" in run for s in DAMPED):
            text += r"$^\dagger$"
        row_labels.append(text)
    dims = [labels.count(int(run["dim"])) for run in runs.values()]
    marks.write_column(ax, row_labels, PLACES[0])
    marks.write_column(ax, dims, PLACES[1], "right", "$D$")


def draw_legend(fig: Any) -> None:
    """Name all marks in one line above the panels."""
    entries = [
        marks.key(text, **{**marks.points(sampler, 3.6), "linestyle": "-"})
        for sampler, text in (
            ("ours", "ours"),
            ("sgnht", "SGNHT"),
            ("mccadl", "mCCAdL"),
            ("nogin", "NOGIN"),
        )
    ]
    entries.append(
        patches.Patch(color=figkit.LIGHT, lw=0, label="MC range (unbiased)")
    )
    entries.append(marks.key("theorem band", **marks.LAW))
    fig.legend(
        handles=entries,
        loc="upper center",
        bbox_to_anchor=(0.5, 1.005),
        ncols=len(entries),
        frameon=False,
        fontsize=figkit.SMALL - 0.3,
        handlelength=1.4,
        columnspacing=1.0,
        handletextpad=0.35,
    )


def multiples_macros() -> dict[str, str]:
    """Return the numbers on larger steps for the first posterior."""
    run = np.load(ROOT / "data" / "multiples_gauss_unequal_B16.npz")
    macros = {}
    for name, multiple in (("Twice", 2.0), ("Thrice", 3.0)):
        k = int(np.flatnonzero(run["multiples"] == multiple)[0])
        macros[f"{name}Low"] = f"{run['ratio'][k].min():.2f}"
        macros[f"{name}High"] = f"{run['ratio'][k].max():.2f}"
        macros[f"{name}Thermometer"] = f"{run['thermometer'][k]:.2f}"
        macros[f"{name}Excess"] = f"{run['excess'][k]:.1f}"
    return macros


def range_macros(runs: dict[str, dict[str, np.ndarray]]) -> dict[str, str]:
    """Return the ranges of all samplers as text."""
    ours = [run["ours_ratio"] for run in runs.values()]
    rival = [run["sgnht_ratio"] for run in runs.values()]
    damped = {
        name: [run[f"{sampler}_ratio"] for sampler in DAMPED]
        for name, run in runs.items()
        if f"{DAMPED[0]}_ratio" in run
    }
    others = np.concatenate(
        [np.ravel(r) for name, r in damped.items() if name not in AFFECTED]
    )
    low, high = exact_range([relative_errors(run) for run in runs.values()])
    duration, share = epoch_of(runs["wide"])
    far = [
        np.abs(run["ours_ratio"] - 1) > 3 * run["ours_error"]
        for run in runs.values()
    ]
    macros = {
        "Low": limits.at_least(min(r.min() for r in ours), 2),
        "High": limits.at_most(max(r.max() for r in ours), 2),
        "RivalLow": f"{min(r.min() for r in rival):.2f}",
        "RivalHigh": f"{max(r.max() for r in rival):.1f}",
        "RivalMeanLow": limits.at_least(min(r.mean() for r in rival), 2),
        "RivalMeanHigh": limits.at_most(max(r.mean() for r in rival), 2),
        "DampedLow": f"{others.min():.2f}",
        "DampedHigh": f"{others.max():.2f}",
        "DampedCount": labels.NUMBERS[len(damped)],
        "SkewedMccadl": f"{damped['doctor'][0].max():.2f}",
        "SkewedNogin": f"{damped['doctor'][1].max():.2f}",
        "UnbiasedLow": f"{low:.2f}",
        "UnbiasedHigh": f"{high:.2f}",
        "WideEpoch": f"{duration:.2f}",
        "WideHeat": f"{100 * share:.1f}",
        "Problems": labels.NUMBERS[len(runs)],
        "Directions": f"{sum(len(r) for r in ours):,}",
        "Far": f"{sum(int(flags.sum()) for flags in far)}",
    }
    student = runs["housing_student"]
    _, free = exact_range([relative_errors(student)])
    macros["StudentMost"] = f"{100 * (student['ours_ratio'].max() - 1):.1f}"
    macros["StudentUnbiased"] = f"{100 * (free - 1):.1f}"
    for name, short in AFFECTED.items():
        macros[f"{short}Mccadl"] = f"{damped[name][0].max():.2f}"
        macros[f"{short}Nogin"] = f"{damped[name][1].max():.2f}"
    return macros


def main() -> None:
    """Draw the figure and write the macros of its numbers."""
    figkit.use("jmlr")
    runs = load_runs()
    height = 0.80 + 0.265 * len(runs)
    fig = plt.figure(figsize=plotstyle.figsize("text", height / 6.0))
    bottom, top = 0.45 / height, 1 - 0.46 / height
    # Extra room on right margin (0.58 in) so off-axis arrows & values clear cleanly
    left = fig.add_axes((2.20 / 6, bottom, 1.56 / 6, top - bottom))
    right = fig.add_axes((3.90 / 6, bottom, 1.52 / 6, top - bottom))
    left.set_xscale("log")
    left.set_xlim(WIDE)
    left.set_xticks([0.1, 0.3, 1, 3, 10])
    right.set_xlim(NARROW)
    right.set_xticks([0.8, 1.0, 1.2, 1.4, 1.6])
    figkit.plain_ticks(left.xaxis)
    figkit.plain_ticks(right.xaxis)
    draw_panel(left, runs, WIDE_BARS)
    draw_panel(right, runs, NARROW_BARS)
    write_names(left, runs)
    draw_legend(fig)
    figkit.panel(left, "a", "wide scale")
    figkit.panel(right, "b", "narrow scale")
    fig.text(3.82 / 6, 0.03, "Sampled over True Variance", ha="center")
    fig.text(
        0.01 / 6,
        0.03,
        r"$^\dagger$mCCAdL, NOGIN not run",
        ha="left",
        fontsize=figkit.SMALL - 1.0,
        color=figkit.GREY,
        style="italic",
    )
    figkit.save(fig, ROOT / "figures" / "bands")

    macros = multiples_macros() | range_macros(runs)
    text = ["% Written by scripts/bands_figure.py. Do not edit."]
    text += [f"\\newcommand{{\\Bands{k}}}{{{v}}}" for k, v in macros.items()]
    (ROOT / "numbers" / "bands.tex").write_text("\n".join(text) + "\n")
    print("\n".join(text))


if __name__ == "__main__":
    main()
