"""Measured vs predicted passes per effective sample (Paper 2, Section 6.1).

Both panels share standardized posterior names (matching prose) with one dot per
principal direction. Panel (a) plots measured passes per ESS with a vertical
1-pass reference line, per-row black predicted median ticks alongside blue
measured median ticks, and a light tint behind the four well-specified
regressions (Diabetes, Linear California Housing, 200D simulated logistic,
Forest Covertype). Panel (b) plots measured over predicted cost against the
[0.707, 1.361] theorem band.

Reads data/price_*.npz and data/bands_*.npz, writes figures/price.pdf and
numbers/price.tex.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
from matplotlib import lines
from matplotlib import patches
import matplotlib.pyplot as plt
import numpy as np
import plotstyle

import labels
import limits
import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent
EXACT = ("gauss_unequal", "gauss_rare")
WELL_SPECIFIED = ("diabetes", "housing", "binary", "covertype")
BAND = (0.707, 1.361)
GOLDEN = (np.sqrt(5) - 1) / 2


def relative_error(path: pathlib.Path) -> np.ndarray:
    """Return the relative standard errors of the measured costs of a run."""
    run = np.load(path)
    n_chains, n_blocks, _ = run["ours_blocks"].shape
    n_blocks -= n_blocks // 5
    lags = np.ceil(5 * run["relaxation_steps"] / float(run["steps_per_block"]))
    return np.sqrt(2 * (2 * np.maximum(lags, 1) + 1) / (n_chains * n_blocks))


def scatter(
    ax: axes.Axes,
    row: int,
    values: np.ndarray,
    *,
    predicted_median: float | None = None,
) -> None:
    """Draw one dot per direction in a row, plus median tick(s)."""
    order = np.argsort(values)
    heights = 0.56 * ((np.arange(len(values)) * GOLDEN) % 1 - 0.5)
    ax.plot(
        values[order],
        row + heights,
        "o",
        ms=2.3,
        mew=0,
        alpha=0.35 if len(values) > 100 else 0.6,
        color=figkit.OURS,
        zorder=3,
    )
    if predicted_median is not None:
        # Per-row black predicted median tick (panel a)
        ax.plot(
            [predicted_median, predicted_median],
            [row - 0.38, row + 0.38],
            color=figkit.INK,
            lw=1.7,
            solid_capstyle="butt",
            zorder=5,
        )
    else:
        # Measured ratio median tick (panel b)
        ax.plot(
            [np.median(values)] * 2,
            [row - 0.38, row + 0.38],
            color=figkit.INK,
            lw=1.6,
            solid_capstyle="butt",
            zorder=4,
        )


def cost_macros(
    measured: dict[str, np.ndarray], quotients: dict[str, np.ndarray]
) -> dict[str, str]:
    """Return the medians of the costs and the ranges of the quotients."""
    macros = {}
    pooled = {
        "Exact": [name for name in quotients if name in EXACT],
        "Other": [name for name in quotients if name not in EXACT],
    }
    for group, names in pooled.items():
        values = np.concatenate([quotients[name] for name in names])
        for suffix, value in (
            ("", np.median(values)),
            ("Low", np.quantile(values, 0.05)),
            ("High", np.quantile(values, 0.95)),
            ("Least", values.min()),
            ("Most", values.max()),
        ):
            text = f"{value:.2f}"
            if suffix in ("Low", "Least"):
                text = limits.at_least(value, 2)
            elif suffix:
                text = limits.at_most(value, 2)
            macros[f"{group}{suffix}"] = text
    for name, values in measured.items():
        middle = f"{np.median(values):#.2g}".rstrip(".")
        macros[f"Median{labels.SHORT[name]}"] = middle
    return macros


def main() -> None:
    """Draw the figure and write the macros of its numbers."""
    figkit.use("jmlr")
    measured, predicted_map, quotients, errors = {}, {}, {}, []
    largest = {}
    for name, _ in labels.ROWS:
        path = ROOT / "data" / f"price_{name}_B16_s1.npz"
        if not path.exists():
            print(f"{name:16s} missing")
            continue
        cost = np.load(path)
        predicted = cost["data_passes"] + cost["refresh_passes"]
        measured[name] = cost["measured_passes"]
        predicted_map[name] = predicted
        quotients[name] = cost["measured_passes"] / predicted
        largest[name] = float(predicted.max())
        run = ROOT / "data" / f"bands_{name}_B16_s1.npz"
        errors.append(relative_error(run))

    height = 0.96 + 0.215 * len(measured)
    fig = plt.figure(figsize=plotstyle.figsize("text", height / 6.0))
    bottom, top = 0.46 / height, 1 - 0.48 / height
    left = fig.add_axes((1.92 / 6, bottom, 1.94 / 6, top - bottom))
    right = fig.add_axes((4.02 / 6, bottom, 1.90 / 6, top - bottom))

    marks.prepare_rows(left, len(measured))
    marks.prepare_rows(right, len(quotients))
    left.set_xscale("log")
    right.set_xscale("log")

    # Light tint behind the four well-specified regression rows in panel (a)
    for row, name in enumerate(measured):
        if name in WELL_SPECIFIED:
            left.axhspan(
                row - 0.48,
                row + 0.48,
                color=figkit.OURS,
                alpha=0.065,
                lw=0,
                zorder=0,
            )
        scatter(
            left,
            row,
            measured[name],
            predicted_median=float(np.median(predicted_map[name])),
        )
        scatter(right, row, quotients[name])

    names = dict(labels.ROWS)
    marks.write_column(left, [names[name] for name in measured], 0.01)

    # Vertical 1-pass reference line in panel (a)
    left.axvline(1.0, zorder=2, **marks.LAW)
    left.set_xlim(8e-4, 55)
    left.set_xticks(
        [0.001, 0.01, 0.1, 1, 10],
        [r"$10^{-3}$", "0.01", "0.1", "1", "10"],
    )

    right.axvspan(*BAND, color=figkit.LIGHT, alpha=0.6, lw=0, zorder=0)
    right.axvline(1.0, zorder=2, **marks.LAW)
    right.set_xlim(0.42, 2.1)
    right.set_xticks([0.5, 0.7, 1, 1.4, 2])
    right.minorticks_off()
    left.minorticks_off()
    figkit.plain_ticks(right.xaxis)

    fig.legend(
        handles=[
            lines.Line2D(
                [], [], color=figkit.INK, lw=1.7, label="predicted / ratio median"
            ),
            patches.Patch(
                color=figkit.OURS, alpha=0.14, lw=0, label="well-specified"
            ),
            patches.Patch(
                color=figkit.LIGHT, alpha=0.6, lw=0, label="theorem band"
            ),
        ],
        loc="upper center",
        bbox_to_anchor=(0.64, 1.005),
        ncols=3,
        frameon=False,
        fontsize=figkit.SMALL - 0.5,
        handlelength=1.4,
        columnspacing=1.1,
        handletextpad=0.4,
    )
    left.set_xlabel("Passes per Effective Sample")
    right.set_xlabel("Measured over Predicted Cost")
    figkit.panel(left, "a", "measured cost (1-pass line)")
    figkit.panel(right, "b", "measured / predicted")
    figkit.save(fig, ROOT / "figures" / "price")

    macros = cost_macros(measured, quotients)
    error = 100 * np.median(np.concatenate(errors))
    macros |= {"Error": f"{error:.0f}", "Wide": f"{largest['wide']:.0f}"}
    macros["UnequalCheap"] = f"{np.sum(measured['gauss_unequal'] < 0.1):d}"
    text = ["% Written by scripts/price_figure.py. Do not edit."]
    text += [f"\\newcommand{{\\Price{k}}}{{{v}}}" for k, v in macros.items()]
    (ROOT / "numbers" / "price.tex").write_text("\n".join(text) + "\n")
    print("\n".join(text))


if __name__ == "__main__":
    main()
