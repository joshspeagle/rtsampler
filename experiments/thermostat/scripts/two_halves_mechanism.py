"""Two-half fluctuation-heat cancellation mechanism (Paper 2, Section 3.2).

Panel (a) [SCHEMATIC] shows one mini-batch of B = 8 per-observation gradients
split into two disjoint halves (light blue, amber), forming two independent
sample covariance ellipses X_1 and X_2, whose average (X_1 + X_2)/2 supplies
directional damping while their disagreement (X_1 - X_2) measures fluctuation
heat and cancels it via -(1/32)(X_1 - X_2)^2.

Panel (b) [ANALYTIC] plots horizontal bars of the four post-kick velocity
variances in `eq:ladder` along a noisy eigen-direction at z = 0.4 for isotropic
Gaussian errors Z = z I_D with D = 16 and B = 16, computed analytically from
`eq:trace` and exact isotropic Wishart moments (zero Monte Carlo noise).

Writes figures/two_halves_mechanism.pdf, figures/two_halves_mechanism.png, and
numbers/two_halves_bars.tex.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
from matplotlib import patches
import numpy as np

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent
NUMBERS = ROOT / "numbers" / "two_halves_bars.tex"

NAVY = "#003B6F"
DIM = 16
BATCH = 16
EIGENVALUE = 0.4


def ladder_variances(dim: int, batch_size: int, z: float) -> dict[str, float]:
    """Compute exact Gaussian post-kick variances for all four `eq:ladder` rows.

    For isotropic Gaussian batch errors with kick covariance Z = z I_D and
    batch size B (even >= 4):
      - undamped: 1 + z
      - known Z: 1 + z^2 / 4
      - single estimate Z_hat: 1 + z^2 / 4 + (z^2 + z tr(Z)) / (4 (B - 1))
      - two halves (eq:kick): exact expectation of
        (I - (X_1 + X_2)/4 - (X_1 - X_2)^2 / 32)^2 + Z using exact isotropic
        Wishart moments of X_a ~ (z / n) Wishart_D(n, I_D), n = B / 2 - 1.
    """
    n = batch_size // 2 - 1
    tr_z = dim * z
    undamped = 1.0 + z
    known = 1.0 + 0.25 * z**2
    var_single = (z**2 + z * tr_z) / (batch_size - 1)
    single = known + 0.25 * var_single

    # Exact central moments of Y = X_a - Z = z (S/n - I) for S ~ Wishart_D(n, I)
    m2 = (n + dim + 1) / n
    m3 = (n**2 + 3 * n * (dim + 1) + dim**2 + 3 * dim + 4) / (n**2)
    ey2 = (dim + 1) / n
    ey3 = m3 - 3.0 * m2 + 2.0
    # (1/128) E[(X_1 + X_2) Delta^2 + Delta^2 (X_1 + X_2)]
    o3 = (z**3 / 16.0) * ey2 + (z**3 / 32.0) * ey3
    # (1/1024) E[Delta^4] from exact 4th Wishart moment
    edelta4 = (
        2.0
        * (
            dim**3
            + 4 * dim**2 * n
            + 6 * dim**2
            + 10 * dim * n
            + 21 * dim
            + 10 * n
            + 20
        )
        / (n**3)
    )
    o4 = (z**4 / 1024.0) * edelta4
    two_halves = known + o3 + o4
    return {
        "undamped": undamped,
        "single": single,
        "two_halves": two_halves,
        "known": known,
        "o3": o3,
        "o4": o4,
    }


def draw_schematic(ax: axes.Axes) -> None:
    """Draw panel (a): B = 8 gradients -> ellipses X_1, X_2 -> mean & diff."""
    ax.set_xlim(0.0, 10.2)
    ax.set_ylim(0.0, 5.4)
    figkit.bare(ax)

    # Stage 1: B = 8 gradient arrows split into two halves
    ox, oy = 0.85, 2.75
    ax.plot(ox, oy, "o", color=figkit.INK, ms=3.5, zorder=5)
    # 4 light-blue (half 1) and 4 amber (half 2) gradient arrows
    half1_vecs = [(0.95, 1.35), (1.35, 0.80), (0.65, 1.55), (1.10, 0.30)]
    half2_vecs = [(1.25, -0.35), (0.95, -1.10), (1.40, -0.75), (0.55, -1.35)]
    for dx, dy in half1_vecs:
        ax.annotate(
            "",
            xy=(ox + dx, oy + dy),
            xytext=(ox, oy),
            arrowprops={
                "arrowstyle": "-|>",
                "color": figkit.HALF_ONE,
                "lw": 1.35,
                "mutation_scale": 8.0,
                "shrinkA": 0,
                "shrinkB": 0,
            },
            zorder=3,
        )
    for dx, dy in half2_vecs:
        ax.annotate(
            "",
            xy=(ox + dx, oy + dy),
            xytext=(ox, oy),
            arrowprops={
                "arrowstyle": "-|>",
                "color": figkit.HALF_TWO,
                "lw": 1.35,
                "mutation_scale": 8.0,
                "shrinkA": 0,
                "shrinkB": 0,
            },
            zorder=3,
        )
    ax.text(
        1.45,
        0.72,
        "$B = 8$ gradients\n(two halves)",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 1.4,
        color=figkit.DARK_GREY,
    )

    # Arrows from Stage 1 to Stage 2 covariance ellipses
    for y_start, y_end, color in (
        (3.55, 3.85, figkit.HALF_ONE),
        (1.95, 1.65, figkit.HALF_TWO),
    ):
        ax.annotate(
            "",
            xy=(3.45, y_end),
            xytext=(2.55, y_start),
            arrowprops={
                "arrowstyle": "-|>",
                "color": color,
                "lw": 1.15,
                "mutation_scale": 8.5,
            },
            zorder=4,
        )

    # Stage 2: Two empirical covariance ellipses X_1, X_2
    cx2 = 4.65
    for cy, w, h, ang, color, sym in (
        (3.85, 2.05, 0.92, 18.0, figkit.HALF_ONE, r"$X_1$"),
        (1.65, 1.85, 1.05, 30.0, figkit.HALF_TWO, r"$X_2$"),
    ):
        ax.add_patch(
            patches.Ellipse(
                (cx2, cy),
                w,
                h,
                angle=ang,
                facecolor=color,
                edgecolor=color,
                alpha=0.22,
                lw=0,
                zorder=2,
            )
        )
        ax.add_patch(
            patches.Ellipse(
                (cx2, cy),
                w,
                h,
                angle=ang,
                facecolor="none",
                edgecolor=color,
                lw=1.7,
                zorder=3,
            )
        )
        ax.text(
            cx2,
            cy,
            sym,
            ha="center",
            va="center",
            fontsize=figkit.SMALL - 0.5,
            fontweight="bold",
            color=figkit.INK,
            zorder=5,
        )
    ax.text(
        cx2,
        0.72,
        "half-batch\ncovariances",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 1.4,
        color=figkit.DARK_GREY,
    )

    # Arrows from Stage 2 to Stage 3
    for y_from, y_to, color in (
        (3.85, 3.85, figkit.OURS),
        (2.05, 3.55, figkit.OURS),
        (3.45, 1.95, figkit.GREY),
        (1.65, 1.65, figkit.GREY),
    ):
        ax.annotate(
            "",
            xy=(7.15, y_to),
            xytext=(5.85, y_from),
            arrowprops={
                "arrowstyle": "-|>",
                "color": color,
                "lw": 1.0,
                "alpha": 0.85,
                "mutation_scale": 7.5,
            },
            zorder=2,
        )

    # Stage 3: Average (X_1 + X_2)/2 (blue) and disagreement X_1 - X_2 (gray)
    cx3 = 8.48
    ax.add_patch(
        patches.Ellipse(
            (cx3, 3.72),
            2.18,
            0.96,
            angle=14.0,
            facecolor=figkit.OURS,
            edgecolor="none",
            alpha=0.22,
            zorder=2,
        )
    )
    ax.add_patch(
        patches.Ellipse(
            (cx3, 3.72),
            2.18,
            0.96,
            angle=14.0,
            facecolor="none",
            edgecolor=figkit.OURS,
            lw=2.0,
            zorder=3,
        )
    )
    ax.text(
        cx3,
        4.48,
        r"mean $\frac{1}{2}(X_1 + X_2)$",
        ha="center",
        va="bottom",
        fontsize=figkit.SMALL - 1.3,
        fontweight="bold",
        color=figkit.OURS,
        zorder=5,
    )

    # Small gray disagreement ellipse
    ax.add_patch(
        patches.Ellipse(
            (cx3, 1.88),
            1.15,
            0.58,
            angle=-16.0,
            facecolor=figkit.GREY,
            edgecolor="none",
            alpha=0.28,
            zorder=2,
        )
    )
    ax.add_patch(
        patches.Ellipse(
            (cx3, 1.88),
            1.15,
            0.58,
            angle=-16.0,
            facecolor="none",
            edgecolor=figkit.DARK_GREY,
            lw=1.4,
            ls="--",
            zorder=3,
        )
    )
    ax.text(
        cx3,
        1.32,
        r"$X_1 - X_2$" + "\nmeasures\nfluctuation heat",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 1.5,
        color=figkit.DARK_GREY,
    )

    figkit.tag(ax, "SCHEMATIC", x=0.01, y=0.98)


def draw_bars(ax: axes.Axes, vals: dict[str, float]) -> None:
    """Draw panel (b): horizontal post-kick variance bars from `eq:ladder`."""
    rows = (
        ("undamped", vals["undamped"], figkit.GREY, figkit.DARK_GREY),
        ("single estimate", vals["single"], figkit.HALF_ONE, figkit.OURS),
        ("two halves (ours)", vals["two_halves"], figkit.OURS, figkit.OURS),
        (r"known $Z$", vals["known"], NAVY, NAVY),
    )
    y_pos = np.arange(len(rows))
    ax.axvline(1.0, zorder=2, **marks.LAW)
    for y, (label, val, color, text_color) in zip(y_pos, rows, strict=True):
        ax.barh(
            y,
            val - 1.0,
            left=1.0,
            height=0.56,
            color=color,
            edgecolor="none",
            alpha=0.90 if color != figkit.GREY else 0.72,
            zorder=3,
        )
        ax.text(
            val + 0.010,
            y,
            f"{val:.3f}",
            ha="left",
            va="center",
            fontsize=figkit.SMALL - 0.6,
            color=text_color,
            fontweight="bold" if "two halves" in label else "normal",
            zorder=4,
        )

    ax.set_yticks(y_pos, [r[0] for r in rows], fontsize=figkit.SMALL - 0.5)
    ax.invert_yaxis()
    ax.set_xlim(0.96, 1.50)
    ax.set_xticks([1.0, 1.1, 1.2, 1.3, 1.4], ["1.0", "1.1", "1.2", "1.3", "1.4"])
    ax.set_xlabel("Post-Kick Velocity Variance")
    ax.tick_params(axis="y", length=0)
    ax.spines["top"].set_visible(False)
    ax.spines["right"].set_visible(False)

    ax.text(
        0.97,
        0.06,
        rf"$z = {EIGENVALUE:g}$, $D = {DIM}$, $B = {BATCH}$" "\n" r"dashed: target $= 1$",
        transform=ax.transAxes,
        ha="right",
        va="bottom",
        fontsize=figkit.SMALL - 1.3,
        color=figkit.DARK_GREY,
    )
    figkit.tag(ax, "ANALYTIC", x=0.97, y=0.58, ha="right", va="center")


def write_macros(vals: dict[str, float]) -> None:
    """Write exact computed `eq:ladder` bar values as LaTeX macros."""
    fluct_single = vals["single"] - vals["known"]
    fluct_two = vals["two_halves"] - vals["known"]
    reduction_pct = 100.0 * (1.0 - fluct_two / fluct_single)
    macros = {
        "Dim": f"{DIM}",
        "Batch": f"{BATCH}",
        "Eigenvalue": f"{EIGENVALUE:.1f}",
        "Undamped": f"{vals['undamped']:.3f}",
        "Single": f"{vals['single']:.3f}",
        "TwoHalves": f"{vals['two_halves']:.3f}",
        "Known": f"{vals['known']:.3f}",
        "SingleExcess": f"{vals['single'] - 1.0:.3f}",
        "TwoHalvesExcess": f"{vals['two_halves'] - 1.0:.3f}",
        "KnownExcess": f"{vals['known'] - 1.0:.3f}",
        "FluctReductionPct": f"{reduction_pct:.0f}",
    }
    lines = ["% Written by scripts/two_halves_mechanism.py. Do not edit."]
    lines += [f"\\newcommand{{\\TwoHalves{k}}}{{{v}}}" for k, v in macros.items()]
    NUMBERS.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))


def main() -> None:
    """Compute exact `eq:ladder` bars, draw the figure, and write macros."""
    vals = ladder_variances(DIM, BATCH, EIGENVALUE)
    write_macros(vals)

    figkit.use("jmlr")
    fig, (left, right) = figkit.subplots(
        1, 2, height=2.25, gridspec_kw={"width_ratios": [1.18, 1.0]}
    )
    draw_schematic(left)
    draw_bars(right, vals)
    figkit.panel(left, "a", "split one batch into two halves")
    figkit.panel(right, "b", "variance ladder at $z = 0.4$")
    figkit.save(fig, ROOT / "figures" / "two_halves_mechanism")


if __name__ == "__main__":
    main()
