"""Supplement companion visual (Paper 1, Supp S14): Metropolis acceptance cliff.

Companion to Supplement Section S14 (mode-start trapping theorem).
Panel (a) of the old figure has been promoted to main-paper Fig B
(`figures/metropolis_coldstart.pdf` in `metropolis.py`). This script exports
the exact quarter-turn acceptance cliff at D = 1,000 as a clean single-panel
figure (`figures/supp_acceptance_cliff.pdf` and `.png`) at JMLR width (6.0 in),
recolored with a sequential blue ramp in step scale c (no orange) and
non-overlapping annotations.
"""

from __future__ import annotations

import math
import pathlib

import figkit
import jax.numpy as jnp
from matplotlib import axes
import numpy as np
from rtsampler import kicks

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent


def draw_acceptance(ax: axes.Axes) -> None:
    """Plot exact quarter-turn Metropolis acceptance vs initial r_0 = |x_0|/sqrt(D)."""
    dim = 1000
    sqrt_d = math.sqrt(dim)
    r0_grid = np.linspace(0.02, 1.66, 65)

    # Sequential blue ramp in c (light -> focal -> deep navy; never orange)
    specs = (
        (0.5, "#6BAED6", "--", 1.8, r"$c = 0.5$"),
        (1.0, figkit.OURS, "-", 2.0, r"$c = 1.0$"),
        (1.386, "#08306B", "-.", 2.1, r"$c = 1.386$ (opt.)"),
    )
    for c_scale, color, ls, lw, label in specs:
        h = c_scale * (dim ** -0.25)
        k_steps = max(2, round(math.pi / (2.0 * h)))
        step = math.pi / (2.0 * k_steps)
        arc = step * sqrt_d
        acc_vals = []
        for r0 in r0_grid:
            x = jnp.zeros(dim).at[0].set(r0 * sqrt_d)
            u = jnp.zeros(dim).at[1].set(1.0)
            sum_log_z = 0.0
            for _ in range(k_steps):
                y = x + 0.5 * arc * u
                u, log_z = kicks.kick(u, -y * (arc / (dim - 1)))
                x = y + 0.5 * arc * u
                sum_log_z += float(log_z)
            l0 = 0.5 * (r0**2) * dim
            l1 = 0.5 * float(jnp.sum(x**2))
            delta_e = l1 - l0 + (dim - 1) * sum_log_z
            acc_vals.append(min(1.0, math.exp(-max(delta_e, 0.0))))
        ax.plot(r0_grid, acc_vals, color=color, ls=ls, lw=lw, label=label, zorder=4)

    ax.axvline(1.0, **marks.LAW)
    ax.axvline(math.pi / 2.0, color=figkit.DARK_GREY, lw=0.95, ls=":", zorder=2)

    ax.text(
        0.96,
        0.16,
        "typical shell\n($r_0 = 1$)",
        ha="right",
        va="bottom",
        fontsize=figkit.SMALL - 0.7,
        color=figkit.GREY,
    )
    ax.annotate(
        "mode overshoot\n" r"($r_0 = \pi/2 \approx 1.57$)",
        (math.pi / 2.0, 0.80),
        xytext=(1.38, 0.83),
        ha="right",
        va="center",
        fontsize=figkit.SMALL - 0.8,
        color=figkit.DARK_GREY,
        arrowprops={"arrowstyle": "->", "color": figkit.DARK_GREY, "lw": 0.75},
    )
    ax.legend(
        loc="lower left",
        bbox_to_anchor=(0.04, 0.06),
        frameon=False,
        fontsize=figkit.SMALL - 0.6,
        handlelength=2.0,
        borderpad=0.1,
        labelspacing=0.35,
    )
    ax.set_xlim(0.0, 1.68)
    ax.set_ylim(-0.05, 1.07)
    ax.set_xlabel(r"Initial Radius $r_0 = |x_0| / \sqrt{D}$")
    ax.set_ylabel("Metropolis Acceptance")
    figkit.tag(ax, r"ANALYTIC ($D = 1{,}000$)", x=0.03, y=0.88)


def main() -> None:
    """Draw the acceptance cliff at JMLR width (6.0 in) and save PDF + PNG."""
    figkit.use("jmlr")
    fig, ax = figkit.subplots(1, 1, height=2.45)
    draw_acceptance(ax)
    figkit.save(fig, ROOT / "figures" / "supp_acceptance_cliff")


if __name__ == "__main__":
    main()
