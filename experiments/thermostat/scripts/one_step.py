"""Figure 2: one step of the sampler, seen in the plane of the velocities.

Panel (a) shows what each of eight data would do to the velocity, with a gray
tone for each half of the batch and an ellipse around the tips. The other three
follow a cloud of velocities through the friction and the noise of the kick. The
ellipses have the root second moments as half axes, so the dashed unit circle
means temperature one in every direction.

The noise of the batch mean has the variances 0.4 and 0.02 along two tilted
axes. Along the first one the second moment of the velocity goes from 1 to
(1 - 0.4 / 2)^2 = 0.64, and the kick brings it to 1.04. Without the friction it
is 1.40. The script writes figures/one_step.pdf.
"""

from __future__ import annotations

import pathlib
from typing import Any

import figkit
from matplotlib import axes
from matplotlib import figure
from matplotlib import lines
from matplotlib import patches
import numpy as np
import numpy.typing as npt
import plotstyle

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent
DEGREES = 28.0
ANGLE = np.deg2rad(DEGREES)
# The two axes of the noise are the columns.
AXES = np.array(
    [[np.cos(ANGLE), -np.sin(ANGLE)], [np.sin(ANGLE), np.cos(ANGLE)]]
)
NOISE = np.array([0.4, 0.02])
FORCE = np.array([-0.75, 1.55])
# Errors of the eight data along the two axes, before centering and scaling.
# They are chosen so that no arrow hides another one.
ERRORS = np.array(
    [
        [-1.5, 0.6],
        [-0.8, -1.2],
        [0.55, 1.0],
        [1.45, -0.5],
        [-1.15, -0.4],
        [-0.45, 1.3],
        [0.85, -1.3],
        [1.3, 0.7],
    ]
)
HALF_TONES = (figkit.HALF_ONE, figkit.HALF_TWO)
# Standard deviations from the mean to the ellipse around the tips.
AROUND = 1.75
CLOUD = 160
SEED = 0


def arrow(
    ax: axes.Axes,
    start: npt.ArrayLike,
    end: npt.ArrayLike,
    color: str,
    width: float = 1.2,
    head: float = 7.0,
    **options: Any,
) -> None:
    """Draw an arrow from start to end in the coordinates of the panel."""
    ax.annotate(
        "",
        xy=np.asarray(end),
        xytext=np.asarray(start),
        arrowprops={
            "arrowstyle": "-|>",
            "color": color,
            "lw": width,
            "shrinkA": 0,
            "shrinkB": 0,
            "mutation_scale": head,
        },
        **options,
    )


def outline(
    ax: axes.Axes,
    second_moments: npt.NDArray[np.float64],
    center: npt.ArrayLike = (0.0, 0.0),
    **style: Any,
) -> None:
    """Draw the ellipse with the root second moments as half axes.

    Args:
        ax: The panel.
        second_moments: Second moments along the two axes, shape (2,).
        center: Center of the ellipse, shape (2,).
        **style: Options of the patch.
    """
    width, height = 2.0 * np.sqrt(second_moments)
    ax.add_patch(
        patches.Ellipse(
            np.asarray(center), width, height, angle=DEGREES, **style
        )
    )


def draw_kicks(ax: axes.Axes) -> None:
    """Draw panel (a), the kicks of single data and their spread."""
    batch_size = len(ERRORS)
    errors = ERRORS - ERRORS.mean(axis=0)
    # The covariance of single kicks is B times that of their mean.
    errors *= np.sqrt(batch_size * NOISE) / errors.std(axis=0)
    kicks = FORCE + errors @ AXES.T
    outline(
        ax,
        AROUND**2 * batch_size * NOISE,
        FORCE,
        facecolor="#F0F0F0",
        edgecolor=figkit.GREY,
        lw=0.8,
        zorder=1,
    )
    for half, color in zip(np.split(kicks, 2), HALF_TONES, strict=True):
        for kick in half:
            arrow(ax, (0, 0), kick, color, zorder=3)
    arrow(ax, (0, 0), FORCE, figkit.INK, 2.2, 10, zorder=5)
    ax.set_xlim(-3.9, 2.5)
    ax.set_ylim(-2.0, 4.4)
    ax.annotate(
        r"mean $\bar{g}$",
        FORCE,
        (-1.65, 3.55),
        ha="center",
        fontsize=figkit.SMALL,
        arrowprops={"arrowstyle": "-", "lw": 0.6, "shrinkB": 2},
        zorder=6,
    )
    ax.text(
        -3.75,
        -0.45,
        r"$X_1$",
        va="top",
        fontsize=figkit.SMALL,
        color=figkit.HALF_ONE,
    )
    ax.text(
        -2.65,
        -0.45,
        r"$X_2$",
        va="top",
        fontsize=figkit.SMALL,
        color=figkit.HALF_TWO,
    )
    ax.text(-3.75, -1.25, r"spread ($\hat X_a \preceq \frac{3}{2}I$)", va="top", fontsize=figkit.SMALL - 0.8, color=figkit.GREY)


def draw_cloud(
    ax: axes.Axes,
    cloud: npt.NDArray[np.float64],
    second_moments: npt.NDArray[np.float64],
) -> None:
    """Draw velocities with the ellipse of their second moments.

    Args:
        ax: The panel.
        cloud: Velocities in the axes of the noise, shape (n, 2).
        second_moments: Their second moments along these axes, shape (2,).
    """
    ax.plot(*(cloud @ AXES.T).T, ".", ms=2.2, color=figkit.LIGHT, zorder=1)
    blue = figkit.OURS
    outline(ax, second_moments, fc=blue, ec="none", alpha=0.12, zorder=2)
    outline(ax, second_moments, fill=False, lw=2.0, color=blue, zorder=4)
    ax.add_patch(patches.Circle((0, 0), 1.0, fill=False, zorder=5, **marks.LAW))
    ax.set_xlim(-1.95, 1.95)
    ax.set_ylim(-1.95, 1.95)


def write_moments(
    fig: figure.Figure,
    panels: npt.NDArray[np.object_],
    rows: tuple[tuple[str, str, float, tuple[float, ...]], ...],
) -> None:
    """Write the mean squares along the spread below the last three panels.

    Args:
        fig: The figure.
        panels: The four panels.
        rows: Name, color and width of the line, and the three numbers.
    """
    inch = 1.0 / fig.get_figheight()
    fig.text(
        0.0, 0.40 * inch, "mean square along spread", fontsize=figkit.SMALL
    )
    for level, (name, color, width, numbers) in zip(
        (0.23, 0.06), rows, strict=True
    ):
        fig.add_artist(
            lines.Line2D(
                [0.012, 0.042],
                [(level + 0.045) * inch] * 2,
                color=color,
                lw=width,
            )
        )
        fig.text(0.052, level * inch, name, fontsize=figkit.SMALL)
        for ax, number in zip(panels[1:], numbers, strict=True):
            box = ax.get_position()
            fig.text(
                0.5 * (box.x0 + box.x1),
                level * inch,
                f"{number:.2f}",
                ha="center",
                fontsize=figkit.SMALL,
            )


def main() -> None:
    """Draw the figure."""
    plotstyle.use_style(journal="jmlr")
    plotstyle.verify_style()
    rng = np.random.default_rng(SEED)
    height = 2.2
    fig, panels = figkit.subplots(
        1,
        4,
        height=height,
        constrained_layout=False,
        gridspec_kw={
            "left": 0.0,
            "right": 1.0,
            "bottom": 0.56 / height,
            "top": 1 - 0.2 / height,
            "wspace": 0.06,
        },
    )
    draw_kicks(panels[0])
    # The velocities in (b) to (d), in the axes of the noise.
    start = rng.standard_normal((CLOUD, 2))
    damped = start * (1.0 - NOISE / 2.0)
    kicked = damped + np.sqrt(NOISE) * rng.standard_normal((CLOUD, 2))
    before = np.ones(2)
    after = (1.0 - NOISE / 2.0) ** 2
    draw_cloud(panels[1], start, before)
    draw_cloud(panels[2], damped, after)
    draw_cloud(panels[3], kicked, after + NOISE)
    red = figkit.RIVAL
    outline(panels[3], before + NOISE, fill=False, lw=1.2, color=red, zorder=3)
    # The friction pulls inward and the noise pushes outward, along one axis.
    along = AXES[:, 0]
    for sign in (-1.0, 1.0):
        for ax, tail, tip in ((panels[2], 1.45, 0.86), (panels[3], 0.45, 0.98)):
            arrow(
                ax,
                sign * tail * along,
                sign * tip * along,
                figkit.INK,
                head=8,
                zorder=6,
            )
    titles = (
        "one batch, two halves",
        "velocities",
        r"two-half friction, $\hat{K}v$",
        "kick without its mean",
    )
    for ax, letter, title in zip(panels, "abcd", titles, strict=True):
        ax.set_aspect("equal")
        figkit.bare(ax)
        figkit.panel(ax, letter, title)
    panels[2].text(
        0.0,
        -1.88,
        r"$-\frac{1}{32}(\hat{X}_1{-}\hat{X}_2)^2$ cancels bias",
        ha="center",
        va="bottom",
        fontsize=figkit.SMALL - 1.2,
        color=figkit.GREY,
    )
    with_friction = (before[0], after[0], after[0] + NOISE[0])
    without = (before[0], before[0], before[0] + NOISE[0])
    write_moments(
        fig,
        panels,
        (
            ("with friction", figkit.OURS, 2.0, with_friction),
            ("without friction", figkit.RIVAL, 1.2, without),
        ),
    )
    figkit.save(fig, ROOT / "figures" / "one_step")


if __name__ == "__main__":
    main()
