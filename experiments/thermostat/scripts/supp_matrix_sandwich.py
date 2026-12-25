"""Supplement companion visual 1 (Paper 2): monotone covariance sandwich.

Companion to Supplement Sections S4, S8, and Appendix A (step-rule and
automatic-step covariance theorems).
Panel (a) maps the eigenvalues of the capped two-half damping matrix
K_hat(x1, x2) = 1 - (x1 + x2)/4 - (x1 - x2)^2 / 32 over [0, 3/2]^2, showing
strict contractivity K_hat in [1/4, 1] with zero momentum reversal.
Panel (b) traces the exact scalar covariance iteration S_{k+1} = T(S_k) for a
1D Gaussian target (h = 0.25, z = 0.4, gamma_r = 0.7) from an over-heated
initial form S_0 = 1.85 H^{-1} and a cold initial form S_0 = 0.35 H^{-1},
showing monotone trapping inside the step-rule band [0.841, 1.146] and
automatic-step band [0.716, 1.267].

Writes figures/supp_matrix_sandwich.pdf and figures/supp_matrix_sandwich.png.
"""

from __future__ import annotations

import math
import pathlib

import figkit
from matplotlib import axes
import numpy as np

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent
NAVY = "#003B6F"


def draw_damping_map(ax: axes.Axes) -> None:
    """Draw panel (a): contours of K_hat(x1, x2) on [0, 3/2]^2."""
    grid = np.linspace(0.0, 1.5, 200)
    x1, x2 = np.meshgrid(grid, grid)
    k_hat = 1.0 - 0.25 * (x1 + x2) - ((x1 - x2) ** 2) / 32.0

    levels = [0.25, 0.35, 0.45, 0.55, 0.65, 0.75, 0.85, 0.95, 1.0]
    ax.contourf(x1, x2, k_hat, levels=levels, cmap="Blues_r", alpha=0.80)
    cs = ax.contour(
        x1,
        x2,
        k_hat,
        levels=[0.35, 0.45, 0.55, 0.65, 0.75, 0.85],
        colors=figkit.INK,
        linewidths=0.7,
    )
    # Place contour labels strictly inside frame and clear of corner boxes
    manual_locs = [
        (1.20, 1.39),
        (1.05, 1.05),
        (0.85, 0.85),
        (0.65, 0.65),
        (0.45, 0.45),
        (0.28, 0.28),
    ]
    ax.clabel(
        cs,
        levels=[0.35, 0.45, 0.55, 0.65, 0.75, 0.85],
        fmt="%.2f",
        fontsize=figkit.SMALL - 1.4,
        inline=True,
        manual=manual_locs,
    )

    # Enlarged corner markers with white halos clearing all contour lines
    halo = {
        "boxstyle": "round,pad=0.14",
        "facecolor": "white",
        "edgecolor": "none",
        "alpha": 0.86,
    }
    for pt, text, offset, ha, va, color in (
        ((1.5, 1.5), r"$\hat{K} = 1/4$", (-6, -24), "right", "top", NAVY),
        ((1.5, 0.0), r"$71/128$", (-8, 12), "right", "bottom", figkit.INK),
        ((0.0, 0.0), r"$\hat{K} = 1$", (10, 10), "left", "bottom", figkit.OURS),
    ):
        ax.plot(
            *pt,
            "o",
            color=color,
            mec="white",
            mew=0.9,
            ms=6.2,
            clip_on=False,
            zorder=6,
        )
        ax.annotate(
            text,
            pt,
            xytext=offset,
            textcoords="offset points",
            ha=ha,
            va=va,
            fontsize=figkit.SMALL - 0.8,
            fontweight="bold",
            color=color,
            bbox=halo,
            zorder=7,
        )

    ax.set_xlim(0.0, 1.5)
    ax.set_ylim(0.0, 1.5)
    ax.set_xticks([0, 0.5, 1.0, 1.5], ["0", "0.5", "1", "1.5"])
    ax.set_yticks([0, 0.5, 1.0, 1.5], ["0", "0.5", "1", "1.5"])
    ax.set_aspect("equal")
    ax.set_xlabel(r"Capped Eigenvalue $\hat{x}_1$")
    ax.set_ylabel(r"Capped Eigenvalue $\hat{x}_2$")


def evolve_cov(s0: float, n_steps: int) -> np.ndarray:
    """Exact 2x2 second-moment iteration for 1D Gaussian (H=1, h=0.25, z=0.4)."""
    h = 0.25
    z = 0.4
    gamma_r = 0.7
    c = math.exp(-gamma_r * h)
    d = 1.0 - 0.5 * z
    drift = np.array([[1.0, h / 2.0], [0.0, 1.0]])
    kick = np.array([[1.0, 0.0], [-h, d]])
    refresh = np.array([[1.0, 0.0], [0.0, c]])
    step_a = refresh @ drift @ kick @ drift

    g_kick = refresh @ drift @ np.array([[0.0], [math.sqrt(z)]])
    g_ref = np.array([[0.0], [math.sqrt(1.0 - c**2)]])
    q_noise = g_kick @ g_kick.T + g_ref @ g_ref.T

    cov = np.diag([s0, s0])
    out = [cov[0, 0]]
    for _ in range(n_steps):
        cov = step_a @ cov @ step_a.T + q_noise
        out.append(cov[0, 0])
    return np.array(out)


def draw_sandwich(ax: axes.Axes) -> None:
    """Draw panel (b): monotone trapping inside named theorem bands."""
    steps = np.arange(0, 61)
    upper = evolve_cov(1.85, 60)
    lower = evolve_cov(0.35, 60)

    ax.axhspan(0.716, 1.267, color=figkit.LIGHT, alpha=0.45, lw=0, zorder=0)
    ax.axhspan(0.841, 1.146, color=figkit.OURS, alpha=0.14, lw=0, zorder=1)
    for y in (0.716, 1.267):
        ax.axhline(y, color=figkit.GREY, lw=0.8, ls=":", zorder=2)
    for y in (0.841, 1.146):
        ax.axhline(y, color=figkit.OURS, lw=0.9, ls="--", zorder=2)
    ax.axhline(1.0, zorder=2, **marks.LAW)

    ax.plot(
        steps,
        upper,
        color=figkit.DARK_GREY,
        lw=1.8,
        label=r"upper form ($S_0 = 1.85 H^{-1}$)",
        zorder=4,
    )
    ax.plot(
        steps,
        lower,
        color=figkit.OURS,
        lw=1.8,
        label=r"lower form ($S_0 = 0.35 H^{-1}$)",
        zorder=5,
    )

    ax.text(
        57.5,
        1.16,
        r"step-rule band $[0.841, 1.146]$",
        ha="right",
        va="bottom",
        fontsize=figkit.SMALL - 1.2,
        color=figkit.OURS,
    )
    ax.text(
        57.5,
        0.69,
        r"automatic-step band $[0.716, 1.267]$",
        ha="right",
        va="top",
        fontsize=figkit.SMALL - 1.2,
        color=figkit.DARK_GREY,
    )
    ax.legend(
        loc="upper right",
        frameon=False,
        fontsize=figkit.SMALL - 0.9,
        handlelength=1.5,
        borderpad=0.2,
    )
    ax.set_xlim(0, 60)
    ax.set_ylim(0.30, 1.98)
    ax.set_xlabel("Iteration Step $k$")
    ax.set_ylabel(r"Position Variance $S_k / H^{-1}$")


def main() -> None:
    """Draw the companion visual and save PDF + PNG."""
    figkit.use("jmlr")
    fig, (left, right) = figkit.subplots(
        1, 2, height=2.50, gridspec_kw={"width_ratios": [1.0, 1.35]}
    )
    draw_damping_map(left)
    draw_sandwich(right)
    figkit.panel(left, "a", r"capped damping $\hat{K} \in [1/4, 1]$")
    figkit.panel(right, "b", "monotone covariance trapping")
    figkit.save(fig, ROOT / "figures" / "supp_matrix_sandwich")


if __name__ == "__main__":
    main()
