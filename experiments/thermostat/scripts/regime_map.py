"""Schematic C: practical sampler regime map in the (N/B, kappa) plane.

Plots the theoretical operating boundaries from Sections 6 and 8:
- Full-gradient NUTS / HMC preferred at small N/B (below the crossover N ~ 320
  at B = 16).
- Noise-dominated O(1)-pass plateau of the directional thermostat below
  kappa = N / (40 B).
- Refresh-coupled high-kappa / high-D regime above kappa = N / (40 B) where
  control variates (low D) or plain directional thermostat without a Hessian
  (high D) outperform full-gradient NUTS.
Overlays real benchmark coordinates (N/B, kappa) loaded from data/bands_*.npz and
data/axes_*.npz. Writes figures/regime_map.pdf and .png.
"""

from __future__ import annotations

import pathlib

import figkit
import numpy as np
import plotstyle

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "data"

# Real benchmarks to place on the map: key, display name, (dx, dy) label offset in pt.
BENCHMARKS = (
    ("cancer", "Tumors\n($D{=}31$)", (6, -12)),
    ("binary", "Logistic sim. ($D{=}200$)", (8, 0)),
    ("doctor", "Doctor\n($D{=}10$)", (-8, -10)),
    ("housing_student", "House\n($D{=}9$)", (6, -12)),
    ("covertype", "Covertype\n($D{=}11$)", (-6, 16)),
    ("amazon", "Access\n($D{=}1{,}170$)", (6, -4)),
)


def load_benchmark_coords() -> list[tuple[str, float, float, tuple[float, float]]]:
    """Read (N/B, kappa) for each benchmark directly from stored data files."""
    out = []
    for key, label, offset in BENCHMARKS:
        band = np.load(DATA / f"bands_{key}_B16_s1.npz")
        axes_file = np.load(DATA / f"axes_{key}.npz")
        n_over_b = float(band["n_data"]) / float(band["batch_size"])
        curv = axes_file["curvatures"]
        kappa = float(curv.max() / curv.min())
        out.append((label, n_over_b, kappa, offset))
    return out


def main() -> None:
    """Draw the regime map and save PDF + PNG."""
    plotstyle.use_style(journal="jmlr")
    plotstyle.verify_style()
    fig, ax = figkit.subplots(1, 1, height=2.9)

    x_min, x_max = 10.0, 1.5e5
    y_min, y_max = 0.8, 2.5e5
    x_cut = 40.0  # N ~ 640 at B=16: small-N full-gradient boundary.

    x_grid = np.geomspace(x_cut, x_max, 200)
    boundary = x_grid / 40.0  # kappa = N / (40 B)

    # Region 1: Small N/B (NUTS / full gradients preferred)
    ax.axvspan(x_min, x_cut, color=figkit.LIGHT, alpha=0.55, lw=0, zorder=0)
    # Region 2: Noise-dominated O(1)-pass plateau (below kappa = N / (40 B))
    ax.fill_between(
        x_grid,
        y_min,
        np.minimum(boundary, y_max),
        color=figkit.OURS,
        alpha=0.11,
        lw=0,
        zorder=0,
    )
    # Region 3: Refresh-limited / high-kappa regime (above kappa = N / (40 B))
    ax.fill_between(
        x_grid,
        np.maximum(boundary, y_min),
        y_max,
        color=figkit.HALF_TWO,
        alpha=0.09,
        lw=0,
        zorder=0,
    )

    ax.axvline(x_cut, color=figkit.GREY, lw=1.1, ls=":", zorder=2)
    ax.plot(x_grid, boundary, zorder=3, **marks.LAW)

    # Plot real benchmarks
    for label, x, y, offset in load_benchmark_coords():
        ax.plot(
            x,
            y,
            "o",
            color=figkit.OURS,
            ms=4.8,
            markeredgecolor="white",
            markeredgewidth=0.6,
            zorder=5,
        )
        ha = "left" if offset[0] >= 0 else "right"
        ax.annotate(
            label,
            (x, y),
            xytext=offset,
            textcoords="offset points",
            ha=ha,
            va="center",
            fontsize=figkit.SMALL - 0.8,
            color=figkit.INK,
            zorder=6,
        )

    # Regime titles
    ax.text(
        19.5,
        3.0e3,
        "Full gradients\npreferred\n(NUTS / HMC)",
        ha="center",
        va="center",
        fontsize=figkit.SMALL - 0.3,
        color=figkit.GREY,
        rotation=90,
    )
    ax.text(
        1.5e4,
        4.5,
        r"Directional thermostat: $O(1)$ pass/ESS"
        "\n"
        r"(independent of $N$ and $\kappa$)",
        ha="center",
        va="center",
        fontsize=figkit.SMALL,
        color=figkit.OURS,
    )
    ax.text(
        2.6e2,
        1.8e4,
        "Refresh-coupled / high-$\\kappa$ regime\n"
        r"low $D$: add control variates"
        "\n"
        r"high $D$ / hierarchical: plain Alg. 1",
        ha="center",
        va="center",
        fontsize=figkit.SMALL - 0.3,
        color="#9A6200",
    )
    ax.text(
        7.0e3,
        290.0,
        r"$\kappa \approx N / (40B)$",
        ha="center",
        va="bottom",
        rotation=20.5,
        fontsize=figkit.SMALL - 0.5,
        color=figkit.INK,
    )

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(x_min, x_max)
    ax.set_ylim(y_min, y_max)
    ax.set_xticks([10, 100, 1e3, 1e4, 1e5], ["10", "100", r"$10^3$", r"$10^4$", r"$10^5$"])
    ax.set_yticks([1, 10, 100, 1e3, 1e4, 1e5], ["1", "10", "100", r"$10^3$", r"$10^4$", r"$10^5$"])
    ax.minorticks_off()
    ax.set_xlabel("Batches per Epoch $N / B$")
    ax.set_ylabel(r"Condition Number $\kappa$")
    figkit.save(fig, ROOT / "figures" / "regime_map")


if __name__ == "__main__":
    main()
