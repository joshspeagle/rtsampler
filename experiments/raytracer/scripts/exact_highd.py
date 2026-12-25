"""Paper 1 Section 8.3 & Supp S24: high-D exact-gradient ablation (`rtsampler 0.2.1`).

Reads the 0.2.1 high-D runs in `data/exact_highd_*.npz` (never mixing with 0.2.0
`exact_gradients_*.npz`) and never touches `numbers/exact_highd.tex`.

Exports two figures at JMLR width (6.0 in), matching `exact_gradients.pdf`'s
exact 2-panel paired-ratio + vs-NUTS visual grammar:
  - `figures/exact_highd.pdf` (sibling §8.3 figure):
      (a) Paired cost ratio RT / HMC centered at 1: adjusted (filled blue
          circle, right near 1.0) vs unadjusted partial-refresh RT (with the
          0.2.1 conservative curvature step limit h = 2*sqrt(0.01)/omega) over
          quarter-turn unadjusted HMC (open blue circle).
      (b) Cost relative to default NUTS (RT adjusted blue circle, MAMS gray X)
          with NUTS cost listed at right.
  - `figures/supp_exact_highd_forest.pdf` (Supp S24): full 5-method high-D
    forest plot (unmixed 0.2.1) with dimension D in row names.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
import numpy as np

import marks

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FIGURES = HERE.parent / "figures"

TARGETS = (
    ("normal_d1000", r"Gaussian ($\kappa{=}100$, $D{=}1{,}000$)", 1000),
    ("normal_d500", r"Gaussian ($\kappa{=}100$, $D{=}500$)", 500),
    ("curved_d500", r"Curved (250 pairs, $D{=}500$)", 500),
)
STYLES = {
    "tested": ("ray tracer, adjusted", marks.RAY, 0.28),
    "hmc": ("HMC, adjusted", marks.HMC, 0.14),
    "mams": ("MAMS", marks.MAMS, 0.0),
    "untested_partial": (
        "ray tracer, unadj. (partial)",
        marks.opened(marks.RAY),
        -0.14,
    ),
    "hmc_untested": ("HMC, unadjusted", marks.opened(marks.HMC), -0.28),
}
LEGEND = ("tested", "untested_partial", "hmc", "hmc_untested", "mams")


def load_run(target: str, sampler: str) -> dict[str, np.ndarray]:
    """Load one stored 0.2.1 high-D run."""
    with np.load(DATA / f"exact_highd_{target}_{sampler}.npz") as stored:
        return dict(stored)


def ratio(
    run: dict[str, np.ndarray], denom: dict[str, np.ndarray]
) -> tuple[float, float, float]:
    """Return cost ratio and 95% bootstrap interval."""
    values = run["resampled"] / denom["resampled"]
    low, high = np.percentile(values, [2.5, 97.5])
    point = float(run["cost"] / denom["cost"])
    return point, float(low), float(high)


def draw_paired_main(ax_pair: axes.Axes, ax_nuts: axes.Axes) -> None:
    """Draw 2-panel paired figure matching `exact_gradients.pdf` grammar."""
    top = len(TARGETS) - 1
    for ax in (ax_pair, ax_nuts):
        ax.axvline(1.0, color=figkit.GREY, linewidth=1.35, ls="--", zorder=0)
        for row in range(top):
            ax.axhline(row + 0.5, color="#EAEAEA", linewidth=0.7, zorder=0)

    adj_style = {**marks.RAY, "markersize": 4.9}
    unadj_style = {**marks.opened(marks.RAY), "markersize": 4.9}
    beside = ax_nuts.get_yaxis_transform()

    for row, (key, _, _) in zip(range(top, -1, -1), TARGETS, strict=True):
        nuts = load_run(key, "nuts")
        tested = load_run(key, "tested")
        hmc = load_run(key, "hmc")
        untested = load_run(key, "untested_partial")
        hmc_u = load_run(key, "hmc_untested")
        mams = load_run(key, "mams")

        # Panel (a): paired RT / HMC
        val_a, lo_a, hi_a = ratio(tested, hmc)
        ax_pair.plot([lo_a, hi_a], [row + 0.16] * 2, color=figkit.OURS, lw=1.3, zorder=3)
        ax_pair.plot(val_a, row + 0.16, linestyle="none", zorder=5, **adj_style)

        val_u, lo_u, hi_u = ratio(untested, hmc_u)
        ax_pair.plot([lo_u, hi_u], [row - 0.16] * 2, color=figkit.OURS, lw=1.2, zorder=3)
        ax_pair.plot(val_u, row - 0.16, linestyle="none", zorder=4, **unadj_style)

        # Panel (b): cost relative to default NUTS
        for run_obj, lift, style in (
            (tested, 0.16, adj_style),
            (mams, -0.16, marks.MAMS),
        ):
            val, lo, hi = ratio(run_obj, nuts)
            ax_nuts.plot([lo, hi], [row + lift] * 2, color=style["color"], lw=1.25, zorder=3)
            ax_nuts.plot(val, row + lift, linestyle="none", zorder=4, **style)

        nuts_cost = float(nuts["cost"])
        cost = f"{float(f'{nuts_cost:.3g}'):,.0f}"
        ax_nuts.text(
            1.30,
            row,
            cost,
            ha="right",
            va="center",
            transform=beside,
            fontsize=figkit.SMALL - 0.9,
            color=figkit.DARK_GREY,
        )

    ax_nuts.text(
        1.30,
        top + 0.62,
        "NUTS",
        ha="right",
        va="center",
        transform=beside,
        fontsize=figkit.SMALL - 0.8,
        color=figkit.DARK_GREY,
    )

    # Separate per-panel legends tucked directly beneath each panel's own title
    ax_pair.plot([], [], linestyle="none", label="adjusted", **adj_style)
    ax_pair.plot([], [], linestyle="none", label="unadj. (partial)", **unadj_style)
    ax_pair.legend(
        loc="lower left",
        bbox_to_anchor=(-0.02, 1.008),
        ncols=2,
        frameon=False,
        fontsize=figkit.SMALL - 1.3,
        handletextpad=0.10,
        columnspacing=0.6,
        borderpad=0.1,
    )
    ax_pair.set_xscale("log")
    ax_pair.set_xlim(0.65, 4.4)
    ax_pair.set_xticks([0.7, 1.0, 2.0, 3.0, 4.0], ["0.7", "1", "2", "3", "4"])
    ax_pair.set_xticks([], minor=True)
    ax_pair.set_yticks(range(top, -1, -1), [label for _, label, _ in TARGETS])
    ax_pair.tick_params(axis="y", length=0)
    ax_pair.set_ylim(-0.55, top + 0.55)
    ax_pair.set_xlabel("Cost Ratio (RT / HMC)")

    ax_nuts.plot([], [], linestyle="none", label="RT adj.", **adj_style)
    ax_nuts.plot([], [], linestyle="none", label="MAMS", **marks.MAMS)
    ax_nuts.legend(
        loc="lower left",
        bbox_to_anchor=(-0.02, 1.008),
        ncols=2,
        frameon=False,
        fontsize=figkit.SMALL - 1.3,
        handletextpad=0.10,
        columnspacing=0.8,
        borderpad=0.1,
    )
    ax_nuts.set_xscale("log")
    ax_nuts.set_xlim(0.20, 1.20)
    ax_nuts.set_xticks([0.2, 0.3, 0.5, 0.7, 1.0], ["0.2", "0.3", "0.5", "0.7", "1"])
    ax_nuts.set_xticks([], minor=True)
    ax_nuts.tick_params(axis="y", length=0, labelleft=False)
    ax_nuts.set_xlabel("Cost over Default NUTS")


def draw_forest(ax: axes.Axes) -> None:
    """Draw full 5-method high-D forest (`supp_exact_highd_forest.pdf`)."""
    ax.axvline(1.0, color=figkit.GREY, linewidth=1.4, zorder=0)
    beside = ax.get_yaxis_transform()
    top = len(TARGETS) - 1
    for row in range(top):
        ax.axhline(row + 0.5, color="#EAEAEA", linewidth=0.7, zorder=0)
    for row, (key, _, _) in zip(range(top, -1, -1), TARGETS, strict=True):
        nuts = load_run(key, "nuts")
        for sampler, (_, style, lift) in STYLES.items():
            run = load_run(key, sampler)
            value, low, high = ratio(run, nuts)
            ax.plot([low, high], [row + lift] * 2, color=style["color"], lw=1.2, zorder=3)
            ax.plot(value, row + lift, linestyle="none", zorder=4, **style)
        nuts_cost = float(nuts["cost"])
        cost = f"{float(f'{nuts_cost:.3g}'):,.0f}"
        ax.text(
            1.17,
            row,
            cost,
            ha="right",
            va="center",
            transform=beside,
            fontsize=figkit.SMALL - 0.6,
            color=figkit.DARK_GREY,
        )
    ax.text(
        1.17,
        top + 0.65,
        "NUTS",
        ha="right",
        va="center",
        transform=beside,
        fontsize=figkit.SMALL - 0.6,
        color=figkit.DARK_GREY,
    )
    for sampler in LEGEND:
        label, style, _ = STYLES[sampler]
        ax.plot([], [], linestyle="none", label=label, **style)
    ax.figure.legend(
        loc="upper center",
        bbox_to_anchor=(0.50, 0.99),
        ncols=3,
        frameon=False,
        handletextpad=0.15,
        columnspacing=1.2,
        borderpad=0.1,
        fontsize=figkit.SMALL - 0.6,
    )
    ax.set_xscale("log")
    ticks = [0.2, 0.3, 0.5, 0.7, 1.0]
    ax.set_xticks(ticks, [f"{tick:g}" for tick in ticks])
    ax.set_xticks([], minor=True)
    ax.set_xlim(0.14, 1.15)
    ax.set_yticks(range(top, -1, -1), [label for _, label, _ in TARGETS])
    ax.tick_params(axis="y", length=0)
    ax.set_ylim(-0.55, top + 0.55)
    ax.set_xlabel("Cost over the Cost of Default NUTS")


def main() -> None:
    """Draw paired high-D figure + Supp S24 high-D forest at JMLR width (6.0 in)."""
    figkit.use("jmlr")

    fig_m, (ax_p, ax_n) = figkit.subplots(
        1,
        2,
        height=2.62,
        sharey=True,
        constrained_layout=False,
        gridspec_kw={
            "width_ratios": [1.05, 1.0],
            "left": 0.33,
            "right": 0.88,
            "top": 0.77,
            "bottom": 0.20,
            "wspace": 0.11,
        },
    )
    draw_paired_main(ax_p, ax_n)
    ax_p.set_title("(a) paired ratio (RT / HMC)", loc="left", fontsize=figkit.SMALL, pad=19)
    ax_n.set_title("(b) cost vs. default NUTS", loc="left", fontsize=figkit.SMALL, pad=19)
    figkit.save(fig_m, FIGURES / "exact_highd")

    fig_f, ax_f = figkit.subplots(
        1,
        1,
        height=2.45,
        constrained_layout=False,
        gridspec_kw={"left": 0.33, "right": 0.86, "top": 0.76, "bottom": 0.20},
    )
    draw_forest(ax_f)
    figkit.save(fig_f, FIGURES / "supp_exact_highd_forest")


if __name__ == "__main__":
    main()
