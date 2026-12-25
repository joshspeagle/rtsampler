"""Colors, line styles and marks of the samplers in all figures.

One color belongs to one kind of sampler in the whole paper. Two samplers of the
same kind share the color and differ in the line style and in the mark, so no
figure depends on the color alone:

* blue: the directional thermostat;
* vermilion: one friction for all directions, SGHMC and SGNHT;
* green: a friction from the estimated noise, mCCAdL and NOGIN;
* reddish purple: epochs in random order, the undamped step and SMS-UBU;
* dark gray: control variates without the directional friction, SGLD-CV;
* black: NUTS, and dashed black lines for known answers.
"""

from __future__ import annotations

from collections.abc import Iterable, Mapping
import types
from typing import Any

import figkit
from matplotlib import axes
from matplotlib import lines

GREEN = "#009E73"
PURPLE = "#CC79A7"
DARK = "#4D4D4D"
_ROW_LINE = "#E6E6E6"

LAW = types.MappingProxyType(
    {"color": figkit.INK, "linestyle": (0, (4, 3)), "linewidth": 0.9}
)
"""Style of known answers and of the limits of a theorem."""


def _look(
    color: str, linestyle: Any, marker: str, *, is_open: bool = False
) -> Mapping[str, Any]:
    """Collect the options of a line with marks."""
    return types.MappingProxyType(
        {
            "color": color,
            "linestyle": linestyle,
            "marker": marker,
            "markerfacecolor": "white" if is_open else color,
        }
    )


# The keys are the names of the samplers in the data files.
LOOKS = types.MappingProxyType(
    {
        "ours": _look(figkit.OURS, "-", "o"),
        "ours_cv": _look(figkit.OURS, (0, (2.6, 1.1)), "o", is_open=True),
        "sgnht": _look(figkit.RIVAL, (0, (6, 1.4, 1.2, 1.4)), "s"),
        "sghmc": _look(figkit.RIVAL, (0, (3, 1.4)), "s", is_open=True),
        "mccadl": _look(GREEN, (0, (6, 1.6)), "^"),
        "nogin": _look(GREEN, (0, (2.4, 1.4)), "v", is_open=True),
        "undamped": _look(PURPLE, "-", "D"),
        "ubu": _look(PURPLE, (0, (1.1, 1.1)), "D", is_open=True),
        "sgld_cv": _look(DARK, (0, (5, 1.4, 1.1, 1.4, 1.1, 1.4)), "X"),
        "nuts": _look(figkit.INK, (0, (1, 1.6)), "P"),
    }
)
"""Look of every sampler. Use `line` or `points` to take a part of it."""


def line(sampler: str) -> dict[str, Any]:
    """Return the color and the line style of a sampler, without a mark."""
    look = LOOKS[sampler]
    return {name: look[name] for name in ("color", "linestyle")}


def points(sampler: str, size: float = 4.5) -> dict[str, Any]:
    """Return the options of the marks of a sampler, without a line.

    Args:
        sampler: Key of `LOOKS`.
        size: Size of the mark in points.
    """
    look = LOOKS[sampler]
    return {
        "color": look["color"],
        "linestyle": "none",
        "marker": look["marker"],
        "markerfacecolor": look["markerfacecolor"],
        "markersize": size,
        "markeredgewidth": 1.0,
    }


def key(label: str, **options: Any) -> lines.Line2D:
    """Return an entry for a legend."""
    return lines.Line2D([], [], label=label, **options)


def prepare_rows(ax: axes.Axes, n_rows: int) -> None:
    """Give a panel one row per posterior, with faint lines between the rows.

    Row k has the height k on the vertical axis, and the first one is on top.
    """
    ax.set_ylim(n_rows - 0.5, -0.5)
    ax.set_yticks([])
    for row in range(1, n_rows):
        ax.axhline(row - 0.5, color=_ROW_LINE, lw=0.6, zorder=0)


def write_column(
    ax: axes.Axes,
    texts: Iterable[str],
    place: float,
    side: str = "left",
    header: str = "",
) -> None:
    """Write one text per row, and a header at the height of the panel title.

    Args:
        ax: A panel after `prepare_rows`.
        texts: The texts from top to bottom.
        place: Distance from the left edge of the figure in inches.
        side: Side of the texts at this place, "left" or "right".
        header: Text above the column.
    """
    inches = ax.figure.dpi_scale_trans
    for row, text in enumerate(texts):
        ax.annotate(
            text,
            (place, row),
            xycoords=(inches, "data"),
            ha=side,
            va="center",
            fontsize=figkit.SMALL,
            annotation_clip=False,
        )
    ax.annotate(
        header,
        (place, 1.0),
        (0, 4),
        xycoords=(inches, "axes fraction"),
        textcoords="offset points",
        ha=side,
        va="baseline",
        fontsize=figkit.SMALL,
        annotation_clip=False,
    )
