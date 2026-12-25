"""Schematic B: automatic step-size calibration and post-run diagnostic loop.

Panel (a) plots the three dimensionless spectral constraints of Theorem 4
(curvature stability, mean directional noise damping, and cap exceedance)
against the step size h / h_auto, illustrating how the tightest binding
constraint sets h_auto below the relaxed finite-sample threshold h_+.
Panel (b) lays out the two-tier rtsampler verification workflow pairing the
high-sensitivity cap-exceedance tripwire with the high-specificity directional
thermometer T_hat. Writes figures/step_rule_flow.pdf and .png.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
from matplotlib import patches
import numpy as np
import plotstyle

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent


def draw_constraints(ax: axes.Axes) -> None:
    """Draw panel (a): the three spectral constraint ratios vs step size."""
    h = np.geomspace(0.18, 2.8, 300)
    # Dimensionless ratio (LHS / RHS) for each of the three conditions in eq:rule.
    # Curvature: h^2 lambda_max(H) / 0.16, crossing 1 at h = 2.0.
    curv = (h / 2.0) ** 2
    # Mean noise damping: E[lambda_bar] / 0.4, binding at h = 1.0 (h_auto).
    noise = h**2
    # Cap exceedance: zero below cap activation h_cap = 0.72, then rises steeply
    # relative to 0.41 * tanh(gamma_r * h / 2), crossing 1 at h = 1.32.
    h_cap = 0.72
    raw_exc = np.maximum(h**2 - h_cap**2, 0.0) ** 1.35
    denom = np.tanh(0.35 * h)
    # Normalize so cap exceedance crosses 1 at h = 1.32.
    scale = (1.32**2 - h_cap**2) ** 1.35 / np.tanh(0.35 * 1.32)
    exceed = raw_exc / denom / scale

    h_plus = np.sqrt(4.0 / 3.0)

    ax.axvspan(0.18, 1.0, color=figkit.OURS, alpha=0.07, lw=0, zorder=0)
    ax.axvspan(1.0, h_plus, color=figkit.HALF_TWO, alpha=0.10, lw=0, zorder=0)
    ax.axhline(1.0, zorder=2, **marks.LAW)
    ax.axvline(1.0, color=figkit.OURS, lw=1.0, ls=":", zorder=2)
    ax.axvline(h_plus, color=figkit.HALF_TWO, lw=1.0, ls=":", zorder=2)

    ax.loglog(h, curv, color=figkit.GREY, lw=1.5, ls="--", zorder=3)
    ax.loglog(h, noise, color=figkit.OURS, lw=2.0, zorder=4)
    pos = exceed > 1e-3
    ax.loglog(h[pos], exceed[pos], color=figkit.RIVAL, lw=1.8, zorder=4)
    ax.plot(1.0, 1.0, "o", color=figkit.OURS, ms=5.0, zorder=5)

    ax.text(
        0.21,
        1.15,
        "rule threshold (= 1)",
        va="bottom",
        ha="left",
        fontsize=figkit.SMALL - 0.8,
        color=figkit.INK,
    )
    ax.text(
        0.38,
        0.045,
        r"safe ($[0.841, 1.146]$)",
        va="bottom",
        ha="center",
        fontsize=figkit.SMALL - 1.0,
        color=figkit.OURS,
    )
    ax.text(
        0.95,
        6.2,
        r"$h_{\mathrm{auto}}$",
        ha="right",
        va="top",
        fontsize=figkit.SMALL,
        color=figkit.OURS,
    )
    ax.text(
        h_plus * 1.05,
        6.2,
        r"$h_+$",
        ha="left",
        va="top",
        fontsize=figkit.SMALL,
        color="#B87700",
    )
    ax.annotate(
        r"mean noise $\mathbb{E}[\bar\lambda]/0.4$",
        (0.50, 0.25),
        xytext=(-14, 24),
        textcoords="offset points",
        ha="center",
        fontsize=figkit.SMALL - 0.9,
        color=figkit.OURS,
        arrowprops={"arrowstyle": "-", "color": figkit.OURS, "lw": 0.7},
    )
    ax.annotate(
        r"curvature $h^2\lambda_{\max}(H)/0.16$",
        (1.65, (1.65 / 2.0) ** 2),
        xytext=(-14, -42),
        textcoords="offset points",
        ha="center",
        fontsize=figkit.SMALL - 0.9,
        color=figkit.GREY,
        bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.85, "pad": 0.8},
        arrowprops={"arrowstyle": "-", "color": figkit.GREY, "lw": 0.7},
    )
    ax.annotate(
        "cap\nexceedance",
        (1.65, 2.0),
        xytext=(18, -22),
        textcoords="offset points",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 0.9,
        color=figkit.RIVAL,
        arrowprops={"arrowstyle": "-", "color": figkit.RIVAL, "lw": 0.7},
    )

    ax.set_xlim(0.18, 2.8)
    ax.set_ylim(0.03, 9.0)
    ax.set_xticks([0.25, 0.5, 1, 2], ["0.25", "0.5", "1", "2"])
    ax.set_yticks([0.1, 1, 5], ["0.1", "1", "5"])
    ax.minorticks_off()
    ax.set_xlabel(r"Step Size $h / h_{\mathrm{auto}}$")
    ax.set_ylabel("Constraint Ratio (LHS / RHS)")


def box(
    ax: axes.Axes,
    x: float,
    y: float,
    w: float,
    h: float,
    text: str,
    edge: str,
    face: str,
    text_color: str = figkit.INK,
    fontsize: float | None = None,
) -> None:
    """Draw a rounded flowchart box centered at (x, y)."""
    patch = patches.FancyBboxPatch(
        (x - w / 2, y - h / 2),
        w,
        h,
        boxstyle="round,pad=0.015,rounding_size=0.03",
        facecolor=face,
        edgecolor=edge,
        linewidth=1.1,
        zorder=3,
    )
    ax.add_patch(patch)
    ax.text(
        x,
        y,
        text,
        ha="center",
        va="center",
        fontsize=fontsize or (figkit.SMALL - 0.6),
        color=text_color,
        zorder=4,
    )


def arrow(
    ax: axes.Axes,
    start: tuple[float, float],
    end: tuple[float, float],
    color: str = figkit.INK,
    rad: float = 0.0,
) -> None:
    """Draw a crisp flowchart connector arrow."""
    patch = patches.FancyArrowPatch(
        start,
        end,
        arrowstyle="-|>,head_length=4.5,head_width=2.6",
        connectionstyle=f"arc3,rad={rad}",
        color=color,
        linewidth=1.0,
        zorder=2,
    )
    ax.add_patch(patch)


def draw_flow(ax: axes.Axes) -> None:
    """Draw panel (b): the two-tier post-run diagnostic decision loop."""
    ax.set_xlim(-0.02, 1.05)
    ax.set_ylim(-0.04, 1.02)
    figkit.bare(ax)

    fs = figkit.SMALL - 1.2
    # Row 1: Warm-up
    box(
        ax,
        0.49,
        0.92,
        0.94,
        0.11,
        r"1. Warm-up (Alg. 2): Adam + $R$ batches $\to h_{\mathrm{auto}}$",
        figkit.GREY,
        "#F7F7F7",
        fontsize=fs,
    )
    # Row 2: Production sampling
    box(
        ax,
        0.49,
        0.73,
        0.90,
        0.11,
        r"2. Sample (Alg. 1): record $\hat{T}$ & cap exceedance",
        figkit.OURS,
        "#EDF5FB",
        fontsize=fs,
    )
    # Row 3: Tier 1 (high-sensitivity tripwire)
    box(
        ax,
        0.49,
        0.52,
        0.90,
        0.14,
        "Tier 1 (high sensitivity): cap exceedance\n"
        r"$\leq \frac{4}{3}\cdot 0.41\tanh(\gamma_r h/2)$?",
        "#B87700",
        "#FFF8E8",
        fontsize=fs,
    )
    # Row 4 left: Certified
    box(
        ax,
        0.21,
        0.26,
        0.40,
        0.15,
        "Certified\n" r"$S \in [0.716, 1.267]H^{-1}$",
        figkit.OURS,
        "#E5F2FA",
        text_color=figkit.OURS,
        fontsize=fs,
    )
    # Row 4 right: Tier 2 (high-specificity thermometer)
    box(
        ax,
        0.71,
        0.26,
        0.48,
        0.15,
        "Tier 2 (high specificity):\n" r"$\hat{T} \in [0.716, 1.767]$?",
        figkit.GREY,
        "#F7F7F7",
        fontsize=fs,
    )
    # Row 5 left-mid: Conservative alarm
    box(
        ax,
        0.45,
        0.04,
        0.42,
        0.095,
        "Safe (conservative alarm)",
        figkit.GREY,
        "#F2F2F2",
        fontsize=figkit.SMALL - 1.2,
    )
    # Row 5 right: Halve h and rerun
    box(
        ax,
        0.84,
        0.04,
        0.27,
        0.095,
        r"Halve $h$, rerun",
        figkit.RIVAL,
        "#FDEEE6",
        text_color=figkit.RIVAL,
        fontsize=figkit.SMALL - 1.2,
    )

    arrow(ax, (0.49, 0.85), (0.49, 0.80))
    arrow(ax, (0.49, 0.66), (0.49, 0.605))
    # Tier 1 Yes -> Certified
    arrow(ax, (0.29, 0.435), (0.21, 0.35), color=figkit.OURS)
    ax.text(
        0.20,
        0.40,
        "Yes",
        ha="right",
        va="center",
        fontsize=figkit.SMALL - 1.0,
        color=figkit.OURS,
    )
    # Tier 1 No -> Tier 2
    arrow(ax, (0.69, 0.435), (0.71, 0.35), color="#B87700")
    ax.text(
        0.73,
        0.40,
        "No",
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 1.0,
        color="#B87700",
    )
    # Tier 2 Yes -> Safe
    arrow(ax, (0.58, 0.17), (0.49, 0.10), color=figkit.GREY)
    ax.text(
        0.50,
        0.145,
        "Yes",
        ha="right",
        va="center",
        fontsize=figkit.SMALL - 1.0,
        color=figkit.GREY,
    )
    # Tier 2 No -> Halve h
    arrow(ax, (0.81, 0.17), (0.84, 0.10), color=figkit.RIVAL)
    ax.text(
        0.86,
        0.145,
        "No",
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 1.0,
        color=figkit.RIVAL,
    )
    # Loop back from Halve h to Sample
    arrow(ax, (0.99, 0.06), (0.96, 0.73), color=figkit.RIVAL, rad=0.14)


def main() -> None:
    """Draw the schematic and save PDF + PNG."""
    plotstyle.use_style(journal="jmlr")
    plotstyle.verify_style()
    fig, (left, right) = figkit.subplots(
        1, 2, height=2.65, gridspec_kw={"width_ratios": [1.02, 1.15]}
    )
    draw_constraints(left)
    draw_flow(right)
    figkit.panel(left, "a", "three spectral constraints")
    figkit.panel(right, "b", "post-run diagnostic loop")
    figkit.save(fig, ROOT / "figures" / "step_rule_flow")


if __name__ == "__main__":
    main()
