"""Paper 1 Section 8.1 Fig B (promoted from Supp): local spectral isotropy guard.

Reads real stored data from data/noise_check_{houses,doctor,survey,additive,cubic}.npz
and data/batches_price_{houses,doctor,survey,additive,cubic}.npz.
Panel (a) shows the median range [lambda_min, lambda_max] of local whitened
score-scatter eigenvalues across posterior draws for all five regressions: the
four certified benchmarks stay tightly within [0.96, 1.05], whereas the
165-parameter cubic-interaction model explodes across [0.35, 155].
Panel (b) shows the resulting principal-axis posterior variance ratios at
B = 64, proving why the Algorithm 2 spectral guard prevents catastrophic
variance distortion ([0.56, 877], 143 of 165 axes off by > 10%).
Writes figures/supp_spectral_guard.pdf and .png at JMLR width (6.0 in).
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
import numpy as np

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "data"

TARGETS = (
    ("houses", "Houses ($D{=}9$)", True),
    ("doctor", "Doctor ($D{=}10$)", True),
    ("survey", "Survey ($D{=}17$)", True),
    ("additive", "Additive ($D{=}153$)", True),
    ("cubic", "Cubic ($D{=}165$)", False),
)


def load_ranges() -> tuple[list[tuple[float, float]], list[tuple[float, float, int, int]]]:
    """Load real median local eigenvalue ranges and B=64 variance ratio ranges."""
    eig_ranges = []
    var_ranges = []
    for key, _, _ in TARGETS:
        with np.load(DATA / f"noise_check_{key}.npz") as stored:
            vals = stored["eigenvalues"]
            eig_ranges.append(
                (float(np.median(vals[:, 0])), float(np.median(vals[:, -1])))
            )
        with np.load(DATA / f"batches_price_{key}.npz") as stored:
            dim = int(stored["widths"].size)
            sizes = stored["batch_size"]
            idx = int(np.flatnonzero(sizes == 64)[0])
            ratios = stored["ratio"][idx, :dim]
            n_wrong = int(np.sum(np.abs(ratios - 1.0) > 0.1))
            var_ranges.append((float(ratios.min()), float(ratios.max()), n_wrong, dim))
    return eig_ranges, var_ranges


def draw_panel(
    ax: axes.Axes,
    ranges: list[tuple[float, float]],
    labels: list[str],
    accepted: list[bool],
    xlim: tuple[float, float],
    xticks: list[float],
    xtick_labels: list[str],
    annotations: list[str | None],
) -> None:
    """Draw horizontal range bars for the five regressions."""
    n = len(ranges)
    ax.axvspan(0.9, 1.1, color=figkit.LIGHT, alpha=0.55, lw=0, zorder=0)
    ax.axvline(1.0, **{**marks.LAW, "zorder": 1})
    for row, ((lo, hi), ok, note) in enumerate(
        zip(ranges, accepted, annotations, strict=True)
    ):
        color = figkit.OURS if ok else figkit.RIVAL
        marker = "o" if ok else "X"
        ms = 4.6 if ok else 5.2
        ax.plot([lo, hi], [row, row], color=color, lw=2.0, zorder=3)
        ax.plot([lo, hi], [row, row], marker, color=color, ms=ms, zorder=4)
        if note:
            ax.annotate(
                note,
                (hi, row),
                xytext=(-2, 9),
                textcoords="offset points",
                ha="right",
                va="bottom",
                fontsize=figkit.SMALL - 0.9,
                color=color,
            )
    for row in range(1, n):
        ax.axhline(row - 0.5, color="#E6E6E6", lw=0.6, zorder=0)
    ax.set_xscale("log")
    ax.set_xlim(*xlim)
    ax.set_ylim(n - 0.5, -0.5)
    ax.set_xticks(xticks, xtick_labels)
    ax.minorticks_off()
    ax.set_yticks(range(n), labels)
    ax.tick_params(axis="y", length=0)


def main() -> None:
    """Draw the spectral guard figure at JMLR width (6.0 in) and save PDF + PNG."""
    figkit.use("jmlr")
    eig_ranges, var_info = load_ranges()
    var_ranges = [(lo, hi) for lo, hi, _, _ in var_info]
    labels = [lbl for _, lbl, _ in TARGETS]
    accepted = [ok for _, _, ok in TARGETS]

    eig_notes: list[str | None] = [None] * 4 + [
        f"[{eig_ranges[-1][0]:.2f}, {eig_ranges[-1][1]:.0f}]"
    ]
    lo_c, hi_c, wrong_c, dim_c = var_info[-1]
    var_notes: list[str | None] = [None] * 4 + [
        f"[{lo_c:.2f}, {hi_c:.0f}] ({wrong_c}/{dim_c} > 10% off)"
    ]

    fig, (left, right) = figkit.subplots(1, 2, height=2.38, sharey=True)
    draw_panel(
        left,
        eig_ranges,
        labels,
        accepted,
        xlim=(0.2, 320.0),
        xticks=[0.3, 1, 10, 100],
        xtick_labels=["0.3", "1", "10", "100"],
        annotations=eig_notes,
    )
    draw_panel(
        right,
        var_ranges,
        labels,
        accepted,
        xlim=(0.3, 1800.0),
        xticks=[0.5, 1, 10, 100, 1000],
        xtick_labels=["0.5", "1", "10", "100", r"$10^3$"],
        annotations=var_notes,
    )
    right.tick_params(labelleft=False)

    # Nudge "guard (±10%)" cleanly off the Houses row into open space between rows 1 and 2
    left.annotate(
        r"guard ($\pm 10\%$)",
        (1.12, 1.5),
        xytext=(2.6, 1.5),
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 0.9,
        color=figkit.GREY,
        arrowprops={"arrowstyle": "->", "color": figkit.GREY, "lw": 0.75},
    )
    left.set_xlabel("Local Whitened Eigenvalues")
    right.set_xlabel("Variance Ratios ($B = 64$)")
    figkit.panel(left, "a", "spectral isotropy diagnostic")
    figkit.panel(right, "b", "resulting variance accuracy")
    figkit.save(fig, ROOT / "figures" / "supp_spectral_guard")


if __name__ == "__main__":
    main()
