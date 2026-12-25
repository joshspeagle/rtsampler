"""Schematic E: phase diagram of constant-speed sampling under gradient noise.

Maps regimes across noise friction gamma_n = sigma^2 h / 2 (horizontal) and
noise anisotropy C_max / C_min (vertical):
- Weak isotropic noise (gamma_n << 1): O(sigma^2 h^2) tempering (Sec. 3).
- Strong isotropic noise (gamma_n >= 1): minimax-optimal Langevin limit
  achieving cost sigma_1^2 per effective sample (Secs. 4-5).
- Moderate anisotropy (N > D): static preconditioning / whitening (Secs. 6.1, 8.1).
- Strong anisotropy / rank deficiency: subspace collapse (Sec. 6.2), handing off
  to the directional thermostat of the companion paper.
Writes figures/noise_phase_diagram.pdf and .png.
"""

from __future__ import annotations

import pathlib

import figkit
import numpy as np

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent


def main() -> None:
    """Draw the phase diagram at JRSS-B width (5.8 in) and save PDF + PNG."""
    figkit.use("jrssb")
    fig, ax = figkit.subplots(1, 1, height=2.65)

    x_min, x_max = 1e-3, 1e2
    y_min, y_max = 1.0, 1e3
    y_iso = 4.2
    y_col = 32.0

    # Bottom-left: weak isotropic noise (Sec. 3)
    ax.fill_between(
        [x_min, 1.0],
        y_min,
        y_iso,
        color=figkit.HALF_ONE,
        alpha=0.16,
        lw=0,
        zorder=0,
    )
    # Bottom-right: strong isotropic noise / minimax Langevin limit (Secs. 4-5)
    ax.fill_between(
        [1.0, x_max],
        y_min,
        y_iso,
        color=figkit.OURS,
        alpha=0.18,
        lw=0,
        zorder=0,
    )
    # Middle band: moderate anisotropy / static whitening (Secs. 6.1, 8.1)
    ax.fill_between(
        [x_min, x_max],
        y_iso,
        y_col,
        color=figkit.HALF_TWO,
        alpha=0.13,
        lw=0,
        zorder=0,
    )
    # Top band: severe anisotropy / rank deficiency -> collapse (Sec. 6.2)
    ax.fill_between(
        [x_min, x_max],
        y_col,
        y_max,
        color=figkit.RIVAL,
        alpha=0.13,
        lw=0,
        zorder=0,
    )

    # Boundary lines
    ax.plot([1.0, 1.0], [y_min, y_iso], color=figkit.OURS, lw=1.4, ls="--", zorder=2)
    ax.plot([1.0, 1.0], [y_iso, y_max], color=figkit.GREY, lw=0.8, ls=":", zorder=2)
    ax.axhline(y_iso, **{**marks.LAW, "zorder": 2})
    ax.axhline(y_col, color=figkit.RIVAL, lw=1.0, ls="--", zorder=2)

    # Region labels
    ax.text(
        0.032,
        2.05,
        "Weak-noise tempering (Sec. 3)\n"
        r"shift $O(\sigma^2 h^2)$; refresh sets mixing",
        ha="center",
        va="center",
        fontsize=figkit.SMALL - 0.5,
        color="#005580",
    )
    ax.text(
        18.0,
        2.55,
        "Langevin limit (Secs. 4\u20135)\n"
        r"minimax cost $\sigma_1^2$/ESS",
        ha="center",
        va="center",
        fontsize=figkit.SMALL - 0.5,
        color=figkit.OURS,
    )
    ax.text(
        0.32,
        11.5,
        "Anisotropic noise distortion (Sec. 6.1)\n"
        r"fixable by static whitening when $N > D$ (Alg. 2, Sec. 8.1)",
        ha="center",
        va="center",
        fontsize=figkit.SMALL - 0.4,
        color="#8F5B00",
    )
    ax.text(
        0.32,
        180.0,
        r"Severe anisotropy or rank-deficient noise ($B \ll D$)"
        "\n"
        r"Subspace collapse $T_j = C_j$ (Sec. 6.2) $\to$ use directional friction (companion paper)",
        ha="center",
        va="center",
        fontsize=figkit.SMALL - 0.4,
        color=figkit.RIVAL,
    )

    # Optimal friction marker
    ax.annotate(
        r"optimal $\gamma_n = 1$",
        (1.0, 1.08),
        xytext=(24, 4),
        textcoords="offset points",
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 0.9,
        color=figkit.OURS,
        arrowprops={"arrowstyle": "->", "color": figkit.OURS, "lw": 0.8},
    )

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(x_min, x_max)
    ax.set_ylim(y_min, y_max)
    ax.set_xticks(
        [1e-3, 1e-2, 0.1, 1, 10, 100],
        [r"$10^{-3}$", "0.01", "0.1", "1", "10", "100"],
    )
    ax.set_yticks([1, 10, 100, 1000], ["1", "10", "100", r"$10^3$"])
    ax.minorticks_off()
    ax.set_xlabel(r"Noise Friction $\gamma_n = \sigma^2 h / 2$")
    ax.set_ylabel(r"Noise Anisotropy $C_{\max} / C_{\min}$")
    figkit.save(fig, ROOT / "figures" / "noise_phase_diagram")


if __name__ == "__main__":
    main()
