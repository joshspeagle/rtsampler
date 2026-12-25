"""Figure geometry, colors and export shared by the two papers.

Both papers use the journal class `jmlr2e`, whose text width is 6 in.
All figures are drawn at the size at which they are placed, so the type in a
figure has the size that the script asks for: 10 pt for labels and 9 pt for
ticks and annotations. Call `use("jmlr")` once per script (`"jrssb"` remains
registered only for backward compatibility).

Unified two-paper visual encoding contract (colors keep their meaning across
Paper 1 `raytracer` and Paper 2 `thermostat`):

* `OURS` (`#0072B2`): the focal method proposed by the paper (ray tracer / directional friction).
* `RIVAL` (`#D55E00`): scalar-balance rivals (HMC, SGHMC, SGNHT).
* `SAME_BATCH` (`#009E73`): same-batch matrix dampers (mCCAdL, NOGIN) and P1 `diag(J)`.
* `EPOCH` (`#CC79A7`): shuffled epochs.
* `SUBSPACE_NOISY` (`#56B4E9`): noisy subspace S.
* `SUBSPACE_QUIET` (`#444444`): noiseless subspace S^perp (never orange).
* `DARK_GREY`, `GREY`, `LIGHT`: undamped, baselines, context.
* Black dashed lines (`INK`): exact values and theorems.
"""

from __future__ import annotations

import pathlib
from typing import Any

import matplotlib as mpl

mpl.use("Agg")
from matplotlib import figure
from matplotlib import font_manager
from matplotlib import ticker
import matplotlib.pyplot as plt
import plotstyle

# The class sets \textwidth to 6 true in, which is 433.62 pt.
plotstyle.register_journal("jmlr", column_pt=216.81, text_pt=433.62)
# The JRSS-B layout of the ray tracer paper sets \textwidth to 5.8 in.
plotstyle.register_journal("jrssb", column_pt=209.58, text_pt=419.17)
SMALL = plotstyle.SMALL_SIZE

OURS = "#0072B2"
RIVAL = "#D55E00"
SAME_BATCH = "#009E73"
EPOCH = "#CC79A7"
SUBSPACE_NOISY = "#56B4E9"
SUBSPACE_QUIET = "#444444"
HALF_ONE = "#56B4E9"
HALF_TWO = "#E69F00"
DARK_GREY = "#444444"
GREY = "#7F7F7F"
LIGHT = "#C8C8C8"
INK = "#000000"


def _pin_optical_size() -> None:
    """Keep only the 10 pt cut of Latin Modern Roman.

    The family has cuts for 5 to 17 pt under one name, and matplotlib picks
    any of them. The small ones have very wide letters.
    """
    manager = font_manager.fontManager
    manager.ttflist = [
        entry
        for entry in manager.ttflist
        if entry.name != "Latin Modern Roman"
        or "lmroman10" in pathlib.Path(entry.fname).name.lower()
    ]


_pin_optical_size()


def use(journal: str = "jmlr") -> None:
    """Apply the house style with the width of the journal.

    Args:
      journal: "jmlr" (6 in, canonical for both papers). `"jrssb"` (5.8 in) is
        retained only for backward compatibility.
    """
    plotstyle.use_style(journal=journal)
    plotstyle.verify_style()


def text_width() -> float:
    """Return the text width of the active journal in inches."""
    return plotstyle.journal().text_width


def subplots(
    rows: int = 1, columns: int = 1, height: float = 2.0, **options: Any
) -> tuple[figure.Figure, object]:
    """Return a figure of the full text width and its axes.

    Args:
      rows: Number of rows of panels.
      columns: Number of columns of panels.
      height: Height of the figure in inches.
      **options: Passed on to `matplotlib.pyplot.subplots`.
    """
    options.setdefault("constrained_layout", True)
    size = plotstyle.figsize("text", height / text_width())
    return plt.subplots(rows, columns, figsize=size, **options)


def panel(ax: Any, letter: str, title: str = "") -> None:
    """Write the letter and the title of a panel above its left corner."""
    text = f"({letter}) {title}" if title else f"({letter})"
    ax.set_title(text, loc="left", fontsize=plotstyle.SMALL_SIZE, pad=4)


def plain_ticks(axis: Any) -> None:
    """Label a logarithmic axis with 0.01, 1, 100 in place of powers."""
    axis.set_major_formatter(ticker.FuncFormatter(lambda x, _: f"{x:g}"))


def bare(ax: Any) -> None:
    """Remove ticks and frame from a schematic panel."""
    ax.set_xticks([])
    ax.set_yticks([])
    for side in ax.spines.values():
        side.set_visible(False)


def tag(
    ax: Any,
    label: str,
    x: float = 0.03,
    y: float = 0.96,
    ha: str = "left",
    va: str = "top",
) -> None:
    """Place a small gray epistemic tag (SCHEMATIC, ANALYTIC, TOY MODEL)."""
    ax.text(
        x,
        y,
        label,
        transform=ax.transAxes,
        fontsize=6.5,
        fontweight="bold",
        color=GREY,
        ha=ha,
        va=va,
        bbox={"boxstyle": "round,pad=0.18", "facecolor": "white", "edgecolor": "none", "alpha": 0.78},
    )


def save(fig: figure.Figure, stem: str | pathlib.Path) -> None:
    """Write `stem.pdf` for the paper and `stem.png` for the eye.

    The canvas has the placed width, so the files are not cropped.
    """
    stem = pathlib.Path(stem)
    stem.parent.mkdir(parents=True, exist_ok=True)
    with plt.rc_context({"savefig.bbox": "standard", "pdf.fonttype": 42}):
        fig.savefig(stem.with_suffix(".pdf"))
        fig.savefig(stem.with_suffix(".png"), dpi=300)
    plt.close(fig)
