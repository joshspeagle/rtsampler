"""Marks that the figures share.

Every sampler has one color and one shape in all figures. Open marks belong to a
variant of a sampler that the caption names, for example with a Metropolis test.
"""

from __future__ import annotations

import math
from typing import Any

import figkit
from matplotlib import axes

# Line style of known answers.
DASHES = (0, (4, 3))
LAW = {"color": figkit.INK, "linewidth": 1.0, "linestyle": DASHES, "zorder": 1}

RAY = {"color": figkit.OURS, "marker": "o", "markersize": 4.5}
HMC = {"color": figkit.RIVAL, "marker": "s", "markersize": 4.2}
SGHMC = {"color": figkit.RIVAL, "marker": "D", "markersize": 3.9}
LANGEVIN = {"color": figkit.GREY, "marker": "^", "markersize": 4.6}
MAMS = {"color": figkit.GREY, "marker": "X", "markersize": 5.0}
NUTS = {"color": figkit.INK, "marker": "P", "markersize": 4.8}


def opened(style: dict[str, Any]) -> dict[str, Any]:
    """Return the style of a variant, with white marks."""
    return {**style, "markerfacecolor": "white"}


def slope_triangle(
    ax: axes.Axes,
    start: tuple[float, float],
    factor: float,
    slope: float,
    label: str,
    corner: str = "right",
) -> None:
    """Draw a slope triangle on two logarithmic axes.

    Args:
        ax: The panel.
        start: Left end of the triangle.
        factor: Ratio of the horizontal coordinates of its two ends.
        slope: Slope of the line.
        label: Text at the vertical side. The horizontal side carries a 1.
        corner: Side of the right angle, "left" or "right".
    """
    x, y = start
    end, high = factor * x, y * factor**slope
    right = corner == "right"
    level = y if right else high
    ax.plot(
        [x, end if right else x, end], [y, level, high], color=figkit.GREY, lw=1
    )
    above = right == (slope < 0)
    ax.annotate(
        "1",
        (math.sqrt(x * end), level),
        (0, 2 if above else -2),
        textcoords="offset points",
        ha="center",
        va="bottom" if above else "top",
    )
    ax.annotate(
        label,
        (end if right else x, math.sqrt(y * high)),
        (4 if right else -4, 0),
        textcoords="offset points",
        ha="left" if right else "right",
        va="center",
    )
