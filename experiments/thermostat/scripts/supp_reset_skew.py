"""Supplement companion visual (Paper 2, Section S5): tail-excursion reset ball.

Illustrates the phase-space tail-excursion reset ball
|x|^2 + |v|^2 <= A (log(1/h))^{3/2} used in Theorem `thm:s-models` (Supplement
Section S5): typical posterior orbits remain deep inside the ball while a rare
heavy-tailed excursion crossing the boundary is reset cleanly into the bulk
without perturbing the O(h^2) stationary law.

The former panel (b) (skewed-gradient mean shift) has been promoted into the
main paper as `figures/prekick_skew_mechanism.pdf`.

Writes figures/supp_reset_ball.pdf and figures/supp_reset_ball.png.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
from matplotlib import patches
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent


def draw_reset_ball(ax: axes.Axes) -> None:
    """Draw the single-panel phase-space tail-excursion reset ball schematic."""
    ax.set_xlim(-3.2, 3.6)
    ax.set_ylim(-2.55, 2.55)
    ax.set_aspect("equal")
    figkit.bare(ax)

    # Outer reset ball |x|^2 + |v|^2 <= R_h^2
    r_reset = 1.98
    ax.add_patch(
        patches.Circle(
            (0.0, 0.0),
            r_reset,
            facecolor=figkit.LIGHT,
            alpha=0.22,
            edgecolor=figkit.INK,
            lw=1.2,
            ls="--",
            zorder=1,
        )
    )
    # Typical posterior bulk
    ax.add_patch(
        patches.Circle(
            (0.0, 0.0),
            0.94,
            facecolor=figkit.OURS,
            alpha=0.14,
            edgecolor=figkit.OURS,
            lw=1.2,
            zorder=2,
        )
    )

    # Axes crosshairs
    ax.plot([-2.55, 2.75], [0.0, 0.0], color=figkit.LIGHT, lw=0.8, zorder=0)
    ax.plot([0.0, 0.0], [-2.20, 2.40], color=figkit.LIGHT, lw=0.8, zorder=0)
    ax.text(
        2.78,
        -0.06,
        "$x$",
        ha="left",
        va="top",
        fontsize=figkit.SMALL,
        color=figkit.DARK_GREY,
    )
    ax.text(
        -0.12,
        2.42,
        "$v$",
        ha="right",
        va="top",
        fontsize=figkit.SMALL,
        color=figkit.DARK_GREY,
    )

    # Smooth typical orbit inside posterior bulk
    t = np.linspace(0.0, 1.85 * np.pi, 140)
    r_orb = 0.66 + 0.11 * np.sin(3.0 * t)
    ax.plot(
        r_orb * np.cos(t),
        r_orb * np.sin(t),
        color=figkit.OURS,
        lw=1.35,
        zorder=3,
    )

    # Rare heavy-tail excursion exiting the reset boundary and resetting
    exc_x = np.array([0.72, 1.24, 1.82, 2.28])
    exc_y = np.array([0.28, 0.66, 1.05, 1.42])
    ax.plot(exc_x, exc_y, color=figkit.RIVAL, lw=1.6, zorder=4)
    ax.plot(
        exc_x[-1],
        exc_y[-1],
        "x",
        color=figkit.RIVAL,
        ms=6.0,
        mew=1.5,
        zorder=5,
    )

    # Reset arrow cleanly curving back inside the bulk
    ax.add_patch(
        patches.FancyArrowPatch(
            (exc_x[-1], exc_y[-1]),
            (0.26, 0.16),
            arrowstyle="-|>,head_length=5.5,head_width=3.0",
            connectionstyle="arc3,rad=-0.28",
            color=figkit.RIVAL,
            lw=1.3,
            ls="--",
            zorder=5,
        )
    )

    # Non-overlapping annotations (clearing v-axis and orbit completely)
    ax.text(
        2.42,
        1.60,
        "rare tail excursion\n& reset to bulk",
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 0.9,
        color=figkit.RIVAL,
    )
    ax.annotate(
        "posterior bulk",
        (-0.55, -0.68),
        xytext=(-2.45, -1.42),
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 0.8,
        color=figkit.OURS,
        arrowprops={
            "arrowstyle": "-",
            "color": figkit.OURS,
            "lw": 0.75,
            "shrinkB": 3,
        },
        zorder=6,
    )
    ax.text(
        0.0,
        -2.26,
        r"reset ball $|x|^2 + |v|^2 \leq A(\log(1/h))^{3/2}$",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 0.7,
        color=figkit.INK,
    )
    figkit.tag(ax, "SCHEMATIC", x=0.02, y=0.98)


def main() -> None:
    """Draw the single-panel tail-excursion reset ball figure and save."""
    figkit.use("jmlr")
    fig, ax = figkit.subplots(1, 1, height=2.65)
    draw_reset_ball(ax)
    ax.set_title(
        "tail-excursion reset ball",
        loc="left",
        fontsize=figkit.SMALL,
        pad=4,
    )
    figkit.save(fig, ROOT / "figures" / "supp_reset_ball")


if __name__ == "__main__":
    main()
