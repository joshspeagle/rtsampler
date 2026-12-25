"""Supplement companion visual (Paper 1, Supp S22): full-refresh resonance vs partial.

Panel (a) plots the exact continuous-time integrated autocorrelation times of
x_1 and x_1^2 on N(0, I) under full velocity refreshment of trajectory duration
vartheta versus partial refreshment at optimal rate gamma_r = 1 (tau = 2),
showing both the resonance blow-up at vartheta = pi (x_1^2) and the antithetic
dip (tau < 1) for x_1 near vartheta = pi.
Panel (b) shows how adding noise friction gamma_n in {0.02, 0.1, 0.4, 1.0}
(sequential blue ramp) progressively damps the vartheta = pi resonance peak of
x_1^2 toward the tau = 2 partial-refresh reference line.
Writes figures/supp_refresh_resonance.pdf and .png at JMLR width (6.0 in).
"""

from __future__ import annotations

import math
import pathlib

import figkit
from matplotlib import axes
import numpy as np

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent


def full_refresh_times(theta: np.ndarray, gamma_n: float = 0.0) -> tuple[np.ndarray, np.ndarray]:
    """Exact autocorrelation times of x_1 and x_1^2 under full refresh + noise."""
    half = 0.5 * gamma_n
    if half < 1.0:
        omega = math.sqrt(1.0 - half**2)
        c1 = np.exp(-half * theta) * (
            np.cos(omega * theta) + (half / omega) * np.sin(omega * theta)
        )
    elif half == 1.0:
        c1 = np.exp(-theta) * (1.0 + theta)
    else:
        nu = math.sqrt(half**2 - 1.0)
        c1 = np.exp(-half * theta) * (
            np.cosh(nu * theta) + (half / nu) * np.sinh(nu * theta)
        )
    rho_lin = c1
    rho_sq = c1**2
    tau_lin = theta * (1.0 + rho_lin) / np.maximum(1.0 - rho_lin, 1e-6)
    tau_sq = theta * (1.0 + rho_sq) / np.maximum(1.0 - rho_sq, 1e-6)
    return tau_lin, tau_sq


def draw_resonance(ax: axes.Axes) -> None:
    """Panel (a): noiseless resonance blow-up, antithetic dip, and tau = 2 floor."""
    theta = np.linspace(0.18, 2.22 * math.pi, 600)
    tau_lin, tau_sq = full_refresh_times(theta, gamma_n=0.0)

    ax.axhline(1.0, color=figkit.LIGHT, lw=0.85, ls=":", zorder=1)
    ax.axhline(2.0, **{**marks.LAW, "zorder": 2})

    # Clip tau_lin floor gently only at 0 (it dips smoothly to 0 at vartheta = pi)
    ax.plot(theta / math.pi, np.maximum(tau_lin, 1e-4), color=figkit.OURS, lw=1.9, label=r"full refresh ($x_1$)", zorder=4)
    ax.plot(theta / math.pi, tau_sq, color=figkit.DARK_GREY, lw=1.6, ls="--", label=r"full refresh ($x_1^2$)", zorder=3)

    ax.text(
        1.78,
        1.65,
        r"partial ($\gamma_r{=}1$: $\tau{=}2$)",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 1.2,
        color=figkit.INK,
    )
    ax.annotate(
        r"$\vartheta = \pi$" "\n($x_1^2$ diverges)",
        (0.97, 40.0),
        xytext=(0.74, 42.0),
        ha="right",
        va="center",
        fontsize=figkit.SMALL - 1.1,
        color=figkit.DARK_GREY,
        arrowprops={"arrowstyle": "->", "color": figkit.DARK_GREY, "lw": 0.75},
    )
    ax.annotate(
        "antithetic dip\n" r"($x_1$: $\tau < 1$)",
        (0.75, 0.48),
        xytext=(0.10, 0.50),
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 1.2,
        color=figkit.OURS,
        arrowprops={"arrowstyle": "->", "color": figkit.OURS, "lw": 0.75},
    )
    ax.legend(
        loc="lower right",
        bbox_to_anchor=(0.99, 0.02),
        frameon=False,
        fontsize=figkit.SMALL - 1.2,
        handlelength=1.4,
        borderpad=0.1,
        labelspacing=0.25,
    )
    ax.set_yscale("log")
    ax.set_xlim(0.05, 2.22)
    ax.set_ylim(0.22, 130.0)
    ax.set_xticks([0.5, 1.0, 1.5, 2.0], [r"$\pi/2$", r"$\pi$", r"$3\pi/2$", r"$2\pi$"])
    ax.set_yticks([0.3, 1, 3, 10, 30, 100], ["0.3", "1", "3", "10", "30", "100"])
    ax.minorticks_off()
    ax.set_xlabel(r"Trajectory Duration $\vartheta = K h$")
    ax.set_ylabel(r"Autocorrelation Time $\tau$")


def draw_damped(ax: axes.Axes) -> None:
    """Panel (b): sequential blue ramp for gamma_n damping x_1^2 resonance + tau = 2."""
    theta = np.linspace(0.22, 2.18 * math.pi, 500)
    ax.axvline(1.0, color=figkit.LIGHT, lw=0.9, zorder=0)
    ax.axhline(2.0, **{**marks.LAW, "zorder": 2})

    # Sequential blue ramp from pale sky -> focal blue -> deep navy (zero orange)
    specs = (
        (0.02, r"$\gamma_n = 0.02$", "#9ECAE1", "--", 1.5),
        (0.10, r"$\gamma_n = 0.10$", "#4292C6", "-.", 1.65),
        (0.40, r"$\gamma_n = 0.40$", figkit.OURS, "-", 1.85),
        (1.00, r"$\gamma_n = 1.00$", "#08306B", "-", 2.1),
    )
    for gamma_n, label, color, ls, lw in specs:
        _, tau_sq = full_refresh_times(theta, gamma_n=gamma_n)
        ax.plot(theta / math.pi, tau_sq, color=color, ls=ls, lw=lw, label=label, zorder=4)

    ax.text(
        1.60,
        1.68,
        r"$\tau = 2$ (partial refresh)",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 1.1,
        color=figkit.INK,
    )
    ax.legend(
        loc="lower center",
        bbox_to_anchor=(0.50, 0.02),
        ncols=2,
        frameon=False,
        fontsize=figkit.SMALL - 1.1,
        handlelength=1.4,
        columnspacing=1.0,
        borderpad=0.1,
        labelspacing=0.25,
    )
    ax.set_yscale("log")
    ax.set_xlim(0.05, 2.18)
    ax.set_ylim(0.22, 130.0)
    ax.set_xticks([0.5, 1.0, 1.5, 2.0], [r"$\pi/2$", r"$\pi$", r"$3\pi/2$", r"$2\pi$"])
    ax.set_yticks([0.3, 1, 3, 10, 30, 100], ["0.3", "1", "3", "10", "30", "100"])
    ax.minorticks_off()
    ax.set_xlabel(r"Trajectory Duration $\vartheta = K h$")


def main() -> None:
    """Draw the companion visual at JMLR width (6.0 in) and save PDF + PNG."""
    figkit.use("jmlr")
    fig, (left, right) = figkit.subplots(1, 2, height=2.50, sharey=True)
    draw_resonance(left)
    draw_damped(right)
    right.tick_params(labelleft=False)
    figkit.panel(left, "a", "full vs. partial refresh (exact)")
    figkit.panel(right, "b", r"noise damping of $x_1^2$ resonance")
    figkit.save(fig, ROOT / "figures" / "supp_refresh_resonance")


if __name__ == "__main__":
    main()
