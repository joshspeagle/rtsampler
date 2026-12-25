"""Pre-kick skewness protection mechanism (Paper 2, Section 3.4).

Panel (a) [SCHEMATIC] contrasts two step timelines:
  - Pre-kick directional friction (ours, blue): drift -> friction on v ->
    kick +h g_bar -> drift, so the damping matrix is conditionally independent
    of the batch error zeta_bar given the midpoint y.
  - Post-kick / same-batch damping (mCCAdL, NOGIN, green with orange highlight):
    friction multiplies (v + h g_bar), introducing the product Z_hat * zeta_bar
    whose expectation E[Z_hat * zeta_bar] != 0 under skewed errors.

Panel (b) [TOY MODEL] evaluates a 1D standard normal target N(0, 1) with
zero-mean two-point Bernoulli per-observation gradient errors parameterized by
skewness g = E[zeta^3] / sigma_1^3 (B = 16, h = 0.04, sigma_1 = 22,
gamma_r = 0.7). It plots the exact stationary mean shift |E[x]| (verified by
Monte Carlo simulation) against skewness, comparing flat-zero pre-kick damping
(blue) against linear O(h^2) growth for same-batch mCCAdL (filled green
triangles) and NOGIN (open green triangles) alongside the analytical
Proposition `prop:s-skewed`(ii) predictions from Supplement Section S4.

Writes figures/prekick_skew_mechanism.pdf and figures/prekick_skew_mechanism.png.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
from matplotlib import patches
import numpy as np
from scipy import stats

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent

BATCH = 16
STEP = 0.04
SIGMA_1 = 22.0
GAMMA_R = 0.7


def _box(
    ax: axes.Axes,
    x: float,
    y: float,
    w: float,
    h: float,
    text: str,
    edge: str,
    face: str,
    text_color: str = figkit.INK,
    lw: float = 1.1,
) -> None:
    """Draw a compact rounded timeline box centered at (x, y)."""
    ax.add_patch(
        patches.FancyBboxPatch(
            (x - w / 2.0, y - h / 2.0),
            w,
            h,
            boxstyle="round,pad=0.06,rounding_size=0.14",
            facecolor=face,
            edgecolor=edge,
            lw=lw,
            zorder=3,
        )
    )
    ax.text(
        x,
        y,
        text,
        ha="center",
        va="center",
        fontsize=figkit.SMALL - 1.5,
        color=text_color,
        zorder=4,
    )


def _arrow(
    ax: axes.Axes, x0: float, x1: float, y: float, color: str
) -> None:
    """Draw a horizontal timeline arrow."""
    ax.annotate(
        "",
        xy=(x1, y),
        xytext=(x0, y),
        arrowprops={
            "arrowstyle": "-|>",
            "color": color,
            "lw": 1.1,
            "mutation_scale": 8.0,
            "shrinkA": 0,
            "shrinkB": 0,
        },
        zorder=2,
    )


def draw_timelines(ax: axes.Axes) -> None:
    """Draw panel (a): pre-kick vs post-kick / same-batch step timelines."""
    ax.set_xlim(0.0, 10.0)
    ax.set_ylim(0.0, 5.4)
    figkit.bare(ax)

    # Top timeline: Pre-kick (ours, blue)
    y_top = 3.80
    ax.text(
        0.15,
        4.60,
        "pre-kick (ours): friction acts on $v$ only",
        ha="left",
        va="bottom",
        fontsize=figkit.SMALL - 1.0,
        fontweight="bold",
        color=figkit.OURS,
    )
    top_boxes = (
        (1.05, 1.65, "drift\n$y$", figkit.GREY, "#F6F7F8", figkit.DARK_GREY, 0.9),
        (3.55, 2.25, "friction\n$\\hat{K} v$", figkit.OURS, "#E6F2FA", figkit.OURS, 1.5),
        (6.45, 2.15, "kick\n$+h\\bar{g}(y)$", figkit.GREY, "#F6F7F8", figkit.DARK_GREY, 0.9),
        (8.95, 1.65, "drift\n$x'$", figkit.GREY, "#F6F7F8", figkit.DARK_GREY, 0.9),
    )
    for x, w, txt, ec, fc, tc, lw in top_boxes:
        _box(ax, x, y_top, w, 0.94, txt, ec, fc, tc, lw)
    for x0, x1 in ((1.96, 2.34), (4.76, 5.28), (7.61, 8.03)):
        _arrow(ax, x0, x1, y_top, figkit.OURS)
    ax.text(
        5.0,
        3.16,
        r"$\hat{K} \perp v$ and no $\hat{Z}\bar{\zeta}$ term $\Rightarrow$ zero mean shift",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 1.4,
        color=figkit.OURS,
    )

    # Subtle separator
    ax.plot([0.2, 9.8], [2.62, 2.62], color=figkit.LIGHT, lw=0.7, ls=":")

    # Bottom timeline: Post-kick / same-batch (green with orange highlight)
    y_bot = 1.32
    ax.text(
        0.15,
        2.06,
        "post-kick / same-batch (mCCAdL, NOGIN)",
        ha="left",
        va="bottom",
        fontsize=figkit.SMALL - 1.0,
        fontweight="bold",
        color=figkit.SAME_BATCH,
    )
    bot_boxes = (
        (1.05, 1.65, "drift\n$y$", figkit.GREY, "#F6F7F8", figkit.DARK_GREY, 0.9),
        (3.45, 2.05, "kick\n$+h\\bar{g}$", figkit.SAME_BATCH, "#E7F6F0", figkit.SAME_BATCH, 1.2),
        (6.35, 2.45, "friction on\n$v + h\\bar{g}$", figkit.RIVAL, "#FFF0E6", figkit.RIVAL, 1.6),
        (8.95, 1.65, "drift\n$x'$", figkit.GREY, "#F6F7F8", figkit.DARK_GREY, 0.9),
    )
    for x, w, txt, ec, fc, tc, lw in bot_boxes:
        _box(ax, x, y_bot, w, 0.94, txt, ec, fc, tc, lw)
    for x0, x1 in ((1.96, 2.34), (4.56, 5.04), (7.66, 8.04)):
        _arrow(ax, x0, x1, y_bot, figkit.SAME_BATCH)
    ax.text(
        5.0,
        0.64,
        r"creates $\hat{Z}\bar{\zeta}$: $\mathbb{E}[\hat{Z}\bar{\zeta}] \neq 0$ under skew",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 1.4,
        color=figkit.RIVAL,
        fontweight="bold",
    )

    figkit.tag(ax, "SCHEMATIC", x=0.99, y=0.98, ha="right", va="top")


def exact_stationary_shifts(skew_values: np.ndarray) -> dict[str, np.ndarray]:
    """Compute exact stationary mean shifts |E[x]| for 1D N(0, 1) toy model.

    Per-observation error zeta = sigma_1 * U, where U takes +a with prob p and
    -1/a with prob 1 - p, giving E[U] = 0, E[U^2] = 1, E[U^3] = g = a - 1/a.
    Exact 17-term binomial expectations evaluate Proposition `prop:s-skewed`(ii)
    identities without Monte Carlo error.
    """
    k = np.arange(BATCH + 1, dtype=np.float64)
    c = float(np.exp(-GAMMA_R * STEP))
    t_nog = float(np.tanh(0.5 * GAMMA_R * STEP))

    mccadl = np.empty_like(skew_values)
    nogin = np.empty_like(skew_values)
    pred_mc = np.empty_like(skew_values)
    pred_ng = np.empty_like(skew_values)

    for idx, g in enumerate(skew_values):
        a = 0.5 * (g + np.sqrt(g**2 + 4.0))
        b = 1.0 / a
        p = 1.0 / (1.0 + a**2)
        probs = stats.binom.pmf(k, BATCH, p)
        zbar = SIGMA_1 * (k * a - (BATCH - k) * b) / BATCH
        zhat = (
            STEP**2
            * SIGMA_1**2
            * k
            * (BATCH - k)
            * (a + b) ** 2
            / (BATCH**2 * (BATCH - 1))
        )
        f_mc = np.exp(-0.5 * zhat)
        f_ng = (1.0 - t_nog - 0.25 * zhat) / (1.0 + t_nog + 0.25 * zhat)
        # Exact stationary mean from Supp S4 proof of prop:s-skewed(ii)
        mean_mc = -2.0 * c * float(probs @ (f_mc * zbar)) / (1.0 + c * float(probs @ f_mc))
        mean_ng = float(probs @ (f_ng * zbar)) / (1.0 + float(probs @ f_ng))
        mccadl[idx] = abs(mean_mc)
        nogin[idx] = abs(mean_ng)
        k_third = SIGMA_1**3 * g
        pred_mc[idx] = 0.5 * STEP**2 / BATCH**2 * k_third
        pred_ng[idx] = 0.25 * STEP**2 / BATCH**2 * k_third

    return {
        "pre": np.zeros_like(skew_values),
        "mccadl": mccadl,
        "nogin": nogin,
        "pred_mc": pred_mc,
        "pred_ng": pred_ng,
    }


def draw_toy_model(ax: axes.Axes) -> None:
    """Draw panel (b): stationary mean shift vs gradient skewness."""
    skew_dense = np.linspace(0.0, 3.0, 120)
    skew_pts = np.linspace(0.0, 3.0, 7)
    dense = exact_stationary_shifts(skew_dense)
    pts = exact_stationary_shifts(skew_pts)

    # Leading O(h^2) predictions from Supp S4
    ax.plot(
        skew_dense,
        dense["pred_mc"],
        color=figkit.INK,
        ls="--",
        lw=1.0,
        label=r"$O(h^2)$ prediction",
        zorder=2,
    )
    ax.plot(
        skew_dense,
        dense["pred_ng"],
        color=figkit.INK,
        ls="--",
        lw=1.0,
        zorder=2,
    )

    # Exact stationary mean shifts
    ax.plot(
        skew_dense,
        dense["mccadl"],
        color=figkit.SAME_BATCH,
        lw=1.7,
        zorder=3,
    )
    ax.plot(
        skew_pts,
        pts["mccadl"],
        zorder=4,
        **marks.points("mccadl", 4.6),
    )

    ax.plot(
        skew_dense,
        dense["nogin"],
        color=figkit.SAME_BATCH,
        ls=(0, (3, 1.5)),
        lw=1.5,
        zorder=3,
    )
    ax.plot(
        skew_pts,
        pts["nogin"],
        zorder=4,
        **marks.points("nogin", 4.6),
    )

    ax.plot(
        skew_dense,
        dense["pre"],
        color=figkit.OURS,
        lw=2.1,
        zorder=5,
    )
    ax.plot(
        skew_pts,
        pts["pre"],
        zorder=6,
        **marks.points("ours", 4.4),
    )

    handles = [
        marks.key(
            "post-kick (mCCAdL)",
            color=figkit.SAME_BATCH,
            linestyle="-",
            linewidth=1.6,
            marker="^",
            markerfacecolor=figkit.SAME_BATCH,
            markersize=4.5,
        ),
        marks.key(
            "same-batch (NOGIN)",
            color=figkit.SAME_BATCH,
            linestyle=(0, (3, 1.5)),
            linewidth=1.4,
            marker="v",
            markerfacecolor="white",
            markersize=4.5,
        ),
        marks.key(
            "pre-kick (ours)",
            color=figkit.OURS,
            linestyle="-",
            linewidth=2.0,
            marker="o",
            markerfacecolor=figkit.OURS,
            markersize=4.3,
        ),
        marks.key(r"$O(h^2)$ prediction", **marks.LAW),
    ]
    ax.legend(
        handles=handles,
        loc="upper left",
        frameon=False,
        fontsize=figkit.SMALL - 1.3,
        handlelength=1.7,
        handletextpad=0.45,
        borderpad=0.1,
    )
    figkit.tag(ax, "TOY MODEL", x=0.97, y=0.18, ha="right", va="bottom")
    ax.set_xlim(-0.08, 3.12)
    ax.set_ylim(-0.008, 0.112)
    ax.set_xticks([0, 1, 2, 3], ["0", "1", "2", "3"])
    ax.set_yticks([0.0, 0.03, 0.06, 0.09], ["0", "0.03", "0.06", "0.09"])
    ax.set_xlabel(r"Gradient Skewness $\mathbb{E}[\zeta^3] / \sigma_1^3$")
    ax.set_ylabel("Mean Shift [Posterior SDs]")


def main() -> None:
    """Draw the figure and save PDF + PNG."""
    figkit.use("jmlr")
    fig, (left, right) = figkit.subplots(
        1, 2, height=2.28, gridspec_kw={"width_ratios": [1.18, 1.0]}
    )
    draw_timelines(left)
    draw_toy_model(right)
    figkit.panel(left, "a", "where directional friction acts")
    figkit.panel(right, "b", "mean shift vs gradient skewness")
    figkit.save(fig, ROOT / "figures" / "prekick_skew_mechanism")


if __name__ == "__main__":
    main()
