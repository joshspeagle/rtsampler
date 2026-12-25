"""Paper 1 schematic + data figure (P1-N2): how noiseless directions die.

Section 6.2 (placed right before Theorem collapse):
Panel (a) [SCHEMATIC]: 3 sequential oblique 3D sphere views showing how a noise
kick in S, followed by renormalization back to |v| = sqrt(D), progressively
shrinks v_perp until trajectories collapse into S. Uses SUBSPACE_NOISY (#56B4E9)
for S and SUBSPACE_QUIET (#444444 dark gray, NEVER orange) for S^perp, with
horizontal |v_perp|^2 / |v|^2 share bars beneath each step.
Panel (b) [DATA]: log |v_perp|^2 / |v|^2 versus integration time across 32
replicate chains (D = 10, k = 5, rtsampler 0.2.0) from `data/collapse_velocity.npz`,
with the median freeze time from `data/collapse.npz` and a dashed gamma_r > 0
curve showing that any refresh prevents collapse.
Writes figures/collapse_mechanism.pdf and .png at JMLR width (6.0 in).
"""

from __future__ import annotations

import math
import pathlib

import figkit
from matplotlib import axes
from matplotlib import gridspec
from matplotlib import patches
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
FIGURES = ROOT / "figures"


def _draw_stage_base(ax: axes.Axes, step_title: str, share: float) -> None:
    """Draw the shared oblique 3D sphere, plane S, axis S^perp, and share bar."""
    ax.set_xlim(-1.44, 1.50)
    ax.set_ylim(-1.84, 2.02)
    ax.set_aspect("equal")
    figkit.bare(ax)

    # Perspective noisy subspace plane S (blue tint)
    plane = np.array([[-1.12, -0.30], [0.68, -0.46], [1.14, 0.22], [-0.66, 0.38]])
    ax.add_patch(
        patches.Polygon(
            plane,
            closed=True,
            facecolor=figkit.SUBSPACE_NOISY,
            alpha=0.18,
            edgecolor=figkit.OURS,
            lw=0.8,
            zorder=1,
        )
    )

    # Outer sphere circle |v| = sqrt(D) and equatorial ellipse inside S
    ax.add_patch(
        patches.Circle((0, 0), 0.78, fill=False, edgecolor=figkit.LIGHT, lw=0.95, zorder=2)
    )
    ax.add_patch(
        patches.Ellipse(
            (0, 0),
            width=1.56,
            height=0.46,
            angle=-6.0,
            fill=False,
            edgecolor=figkit.SUBSPACE_NOISY,
            lw=0.85,
            ls="--",
            zorder=2,
        )
    )

    # Vertical noiseless axis S^perp in dark gray (NEVER orange!)
    ax.plot([0.0, 0.0], [-0.62, -0.02], color=figkit.SUBSPACE_QUIET, lw=0.85, ls=":", zorder=2)
    ax.annotate(
        "",
        (0.0, 0.90),
        (0.0, -0.02),
        arrowprops={"arrowstyle": "-|>", "color": figkit.SUBSPACE_QUIET, "lw": 1.15},
        zorder=3,
    )

    # Step title at top
    ax.text(
        0.0,
        1.88,
        step_title,
        ha="center",
        va="center",
        fontsize=figkit.SMALL - 0.6,
        fontweight="bold",
        color=figkit.INK,
    )

    # Horizontal |v_perp|^2 / |v|^2 share bar below the sphere
    bar_x, bar_y, bar_w, bar_h = -0.82, -1.52, 1.02, 0.18
    ax.add_patch(
        patches.Rectangle(
            (bar_x, bar_y),
            bar_w,
            bar_h,
            facecolor="#EFEFEF",
            edgecolor=figkit.GREY,
            lw=0.65,
            zorder=3,
        )
    )
    if share > 0:
        ax.add_patch(
            patches.Rectangle(
                (bar_x, bar_y),
                bar_w * share,
                bar_h,
                facecolor=figkit.SUBSPACE_QUIET,
                edgecolor="none",
                zorder=4,
            )
        )
    ax.text(
        bar_x + bar_w + 0.08,
        bar_y + 0.5 * bar_h,
        f"{share:.2f}",
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 0.9,
        color=figkit.SUBSPACE_QUIET,
    )
    ax.text(
        0.0,
        bar_y - 0.11,
        r"$|v_\perp|^2/|v|^2$",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 1.1,
        color=figkit.GREY,
    )


def draw_step1(ax: axes.Axes) -> None:
    """Stage 1: noise kick inside S pushes v outside the sphere."""
    _draw_stage_base(ax, r"1. kick in $\mathcal{S}$", 0.50)
    v0 = np.array([0.48, 0.61])  # |v0| = 0.776 ~ 0.78
    kick = np.array([0.52, -0.05])
    v_kicked = v0 + kick
    # Initial v
    ax.annotate(
        "",
        v0,
        (0.0, 0.0),
        arrowprops={"arrowstyle": "-|>", "color": figkit.INK, "lw": 1.3},
        zorder=5,
    )
    # Kick arrow in S (blue)
    ax.annotate(
        "",
        v_kicked,
        v0,
        arrowprops={"arrowstyle": "-|>", "color": figkit.OURS, "lw": 1.6},
        zorder=6,
    )
    # Kicked vector protruding outside sphere
    ax.plot([0.0, v_kicked[0]], [0.0, v_kicked[1]], color=figkit.OURS, lw=1.1, ls="--", zorder=4)
    ax.plot(*v_kicked, "o", color=figkit.OURS, ms=3.5, zorder=6)

    ax.text(-0.14, 0.90, r"$\mathcal{S}^\perp$", color=figkit.SUBSPACE_QUIET, fontsize=figkit.SMALL - 0.7, ha="right", va="center")
    ax.text(-1.02, -0.22, r"$\mathcal{S}$", color=figkit.OURS, fontsize=figkit.SMALL - 0.6, ha="left", va="center")
    ax.text(0.80, 0.76, r"$\Delta v \in \mathcal{S}$", color=figkit.OURS, fontsize=figkit.SMALL - 1.0, ha="center", va="bottom")
    ax.text(
        0.05,
        -0.84,
        r"$|v| > \sqrt{D}$",
        color=figkit.GREY,
        fontsize=figkit.SMALL - 1.1,
        ha="center",
        va="top",
        zorder=7,
    )


def draw_step2(ax: axes.Axes) -> None:
    """Stage 2: renormalization pulls v back to the sphere, shrinking v_perp."""
    _draw_stage_base(ax, "2. renormalize", 0.36)
    v_kicked = np.array([1.00, 0.56])
    v_renorm = 0.78 * v_kicked / np.linalg.norm(v_kicked)  # (0.680, 0.381)
    # Faint kicked ghost
    ax.plot(*v_kicked, "o", color=figkit.LIGHT, ms=3.4, zorder=4)
    # Inward shrink arrow along radial line
    ax.annotate(
        "",
        v_renorm + 0.03 * (v_kicked - v_renorm),
        v_kicked,
        arrowprops={"arrowstyle": "-|>", "color": figkit.SUBSPACE_QUIET, "lw": 1.35, "ls": "--"},
        zorder=6,
    )
    # Renormalized velocity on the sphere
    ax.annotate(
        "",
        v_renorm,
        (0.0, 0.0),
        arrowprops={"arrowstyle": "-|>", "color": figkit.OURS, "lw": 1.65},
        zorder=5,
    )
    # Highlight shrunk vertical component v_perp along S^perp
    ax.plot([v_renorm[0], 0.0], [v_renorm[1], v_renorm[1]], color=figkit.SUBSPACE_QUIET, lw=0.8, ls=":", zorder=4)
    ax.annotate(
        "",
        (-0.18, v_renorm[1]),
        (-0.18, 0.61),
        arrowprops={"arrowstyle": "-|>", "color": figkit.SUBSPACE_QUIET, "lw": 1.15},
        zorder=6,
    )
    ax.text(
        -0.34,
        0.54,
        r"$v_\perp$" "\nshrinks",
        color=figkit.SUBSPACE_QUIET,
        fontsize=figkit.SMALL - 1.1,
        ha="right",
        va="center",
        bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.82, "pad": 0.4},
        zorder=7,
    )


def draw_step3(ax: axes.Axes) -> None:
    """Stage 3: repeated cycles trap v inside S; x_perp freezes."""
    _draw_stage_base(ax, r"3. trapped in $\mathcal{S}$", 0.00)
    # Decaying spiral from upper hemisphere down onto the equator of S
    t = np.linspace(0.0, 3.6 * math.pi, 220)
    elev = 0.48 * np.exp(-0.34 * t)
    rad = np.sqrt(np.maximum(0.78**2 - elev**2, 0.0))
    px = rad * np.cos(t)
    py = 0.29 * rad * np.sin(t) - 0.05 * rad * np.cos(t) + elev
    ax.plot(px, py, color=figkit.OURS, lw=1.2, zorder=4)
    ax.plot(px[0], py[0], "o", color=figkit.SUBSPACE_QUIET, ms=3.2, zorder=5)
    # Final velocity vector lying completely flat in S
    v_final = np.array([0.74, -0.06])
    ax.annotate(
        "",
        v_final,
        (0.0, 0.0),
        arrowprops={"arrowstyle": "-|>", "color": figkit.OURS, "lw": 1.8},
        zorder=6,
    )
    ax.text(
        0.0,
        0.95,
        r"$v_\perp \to 0$" "\n" r"($x_\perp$ frozen)",
        color=figkit.SUBSPACE_QUIET,
        fontsize=figkit.SMALL - 1.1,
        ha="center",
        va="bottom",
        zorder=7,
    )


def draw_data(ax: axes.Axes) -> None:
    """Draw panel (b): 32 replicate chains showing collapse vs refresh plateau."""
    with (
        np.load(DATA / "collapse_velocity.npz") as vel,
        np.load(DATA / "collapse.npz") as col,
    ):
        times = vel["times"]
        no_ref = vel["no_refresh"]
        with_ref = vel["with_refresh"]
        median_freeze = float(np.median(col["last_motion"]))

    # Floor tiny floating-point values for clean log plotting
    floor = 1e-8
    no_ref_clip = np.maximum(no_ref, floor)
    med_no = np.median(no_ref_clip, axis=0)
    med_ref = np.median(with_ref, axis=0)

    # 32 individual no-refresh chains as thin gray traces
    for chain in no_ref_clip:
        ax.plot(times, chain, color=figkit.GREY, alpha=0.25, lw=0.65, zorder=2)

    # Dark gray median for no-refresh collapse
    ax.plot(times, med_no, color=figkit.SUBSPACE_QUIET, lw=2.0, zorder=4)

    # Blue dashed plateau for gamma_r > 0
    ax.plot(times, med_ref, color=figkit.OURS, lw=1.9, ls="--", zorder=5)

    # Median freeze time marker from collapse.npz
    ax.axvline(median_freeze, color=figkit.SUBSPACE_QUIET, lw=0.95, ls=":", zorder=3)
    ax.annotate(
        f"median freeze\n($t = {median_freeze:.0f}$)",
        (median_freeze, 1.4e-3),
        xytext=(17.0, 1.4e-3),
        color=figkit.SUBSPACE_QUIET,
        fontsize=figkit.SMALL - 1.2,
        ha="left",
        va="center",
        bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.88, "pad": 0.8},
        arrowprops={"arrowstyle": "->", "color": figkit.SUBSPACE_QUIET, "lw": 0.85},
        zorder=6,
    )

    # Direct curve labels in clean open whitespace (below the blue plateau!)
    ax.annotate(
        r"any refresh ($\gamma_r > 0$)" "\nprevents collapse",
        (32.5, 0.145),
        xytext=(38.8, 0.048),
        color=figkit.OURS,
        fontsize=figkit.SMALL - 1.2,
        ha="right",
        va="top",
        arrowprops={"arrowstyle": "->", "color": figkit.OURS, "lw": 0.75},
        zorder=6,
    )
    ax.annotate(
        "no refresh\n(32 chains)",
        (8.0, 2.5e-3),
        xytext=(1.5, 1.2e-5),
        color=figkit.SUBSPACE_QUIET,
        fontsize=figkit.SMALL - 1.3,
        ha="left",
        va="center",
        bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.85, "pad": 0.8},
        arrowprops={"arrowstyle": "->", "color": figkit.SUBSPACE_QUIET, "lw": 0.75},
        zorder=6,
    )

    ax.set_yscale("log")
    ax.set_xlim(0.0, 40.0)
    ax.set_ylim(3e-7, 1.8)
    ax.set_xticks([0, 10, 20, 30, 40])
    ax.set_yticks([1e-6, 1e-4, 1e-2, 1.0], [r"$10^{-6}$", r"$10^{-4}$", r"$10^{-2}$", "1"])
    ax.minorticks_off()
    ax.set_xlabel(r"Integration Time $t = nh$")
    ax.set_ylabel(r"Noiseless Share $|v_\perp|^2 / |v|^2$")


def main() -> None:
    """Draw the 2-part collapse mechanism figure at JMLR width (6.0 in)."""
    figkit.use("jmlr")
    fig = figkit.plt.figure(figsize=(figkit.text_width(), 2.58))
    outer = gridspec.GridSpec(
        1,
        2,
        figure=fig,
        width_ratios=[1.48, 1.0],
        left=0.015,
        right=0.985,
        bottom=0.19,
        top=0.87,
        wspace=0.26,
    )
    inner = gridspec.GridSpecFromSubplotSpec(
        1, 3, subplot_spec=outer[0], wspace=0.04
    )
    ax_s1 = fig.add_subplot(inner[0])
    ax_s2 = fig.add_subplot(inner[1])
    ax_s3 = fig.add_subplot(inner[2])
    ax_data = fig.add_subplot(outer[1])

    draw_step1(ax_s1)
    draw_step2(ax_s2)
    draw_step3(ax_s3)
    draw_data(ax_data)

    # Panel (a) title across the three schematic sub-views + SCHEMATIC tag
    fig.text(
        0.02,
        0.92,
        "(a) kick, renormalize, trap",
        fontsize=figkit.SMALL,
        ha="left",
        va="bottom",
    )
    fig.text(
        0.545,
        0.92,
        "SCHEMATIC",
        fontsize=6.5,
        fontweight="bold",
        color=figkit.GREY,
        ha="right",
        va="bottom",
    )
    figkit.panel(ax_data, "b", r"32 chains ($D{=}10$, $k{=}5$)")

    figkit.save(fig, FIGURES / "collapse_mechanism")


if __name__ == "__main__":
    main()
