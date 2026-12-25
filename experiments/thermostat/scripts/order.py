"""Draw the figure "order" (Paper 2, Section 4.3) and write its number macros.

(a) Exact stationary variance error of the binomial log-odds posterior against
step size for four gradient schemes: undamped (gray), one covariance estimate
(light-blue dashed), two half-batches (blue solid), and exact full gradient
(black dotted).
(b) Mirror duality between independent batches and shuffled epochs with and
without directional friction (enlarged equal-height pair).
The epoch-duration retention panel (former panel c) is merged into
`figures/supp_epoch_kernel.pdf`; all macros in `numbers/order.tex` are retained.
"""

from __future__ import annotations

from collections.abc import Mapping
import pathlib
from typing import Any

import figkit
from matplotlib import axes
from matplotlib import ticker
import numpy as np

import limits
import marks
import order_exact

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FIGURE = HERE.parent / "figures" / "order"
NUMBERS = HERE.parent / "numbers" / "order.tex"

# Sizes N of data sets retained for number macros.
SIZES = {10**4: "TenThousand", 10**5: "HundredThousand", 10**6: "Million"}
TITLE: dict[str, Any] = {"fontsize": figkit.SMALL, "pad": 4}

Arrays = Mapping[str, np.ndarray]


def posterior_errors(runs: Arrays) -> dict[str, np.ndarray]:
    """Collect the relative errors of panel (a), shape (n,) for each variant.

    Both discretizations solve the case in the middle. The one with Hermite
    functions counts there, because it needs no iterations.
    """
    laws = np.where(np.isnan(runs["hermite"]), runs["grid"], runs["hermite"])
    return dict(zip(runs["variants"].tolist(), laws, strict=True))


def epoch_length(n_data: float) -> float:
    """Length of an epoch at the automatic step, in posterior SDs."""
    return float((0.4 * n_data / order_exact.BATCH) ** 0.5)


def decimals(ax: axes.Axes, ticks: tuple[float, ...]) -> None:
    """Label a logarithmic horizontal axis with plain decimals."""
    ax.set_xscale("log")
    ax.xaxis.set_major_locator(ticker.FixedLocator(ticks))
    ax.xaxis.set_minor_formatter(ticker.NullFormatter())
    figkit.plain_ticks(ax.xaxis)


def note(
    ax: axes.Axes, text: str, point: tuple[float, float], **options: Any
) -> None:
    """Write a small label at a point of the data."""
    settings = {"fontsize": figkit.SMALL - 0.6, "va": "center"} | options
    ax.text(*point, text, **settings)


def triangle(
    ax: axes.Axes, corner: tuple[float, float], ratio: float, slope: int
) -> None:
    """Draw a slope triangle and write the slope at its vertical side."""
    x, y = corner
    right, top = x * ratio, y * ratio**slope
    ax.plot([x, right, right, x], [y, y, top, y], color=figkit.INK, lw=0.75)
    note(ax, f"${slope}$", (right * 1.09, (y * top) ** 0.5))


def posterior_panel(ax: axes.Axes, runs: Arrays) -> None:
    """Draw panel (a): exact binomial log-odds error rates."""
    unit = float(runs["variance"]) ** 0.5
    steps = runs["steps"]
    automatic = float(runs["automatic"])
    errors = posterior_errors(runs)
    styles = (
        (
            "full",
            {
                "color": figkit.INK,
                "linestyle": (0, (1.1, 1.3)),
                "lw": 1.5,
                "zorder": 3,
            },
        ),
        (
            "none",
            {
                "color": figkit.GREY,
                "linestyle": "-",
                "lw": 1.7,
                "zorder": 3,
            },
        ),
        (
            "one",
            {
                "color": figkit.HALF_ONE,
                "linestyle": (0, (3.2, 1.4)),
                "lw": 1.7,
                "zorder": 4,
            },
        ),
        (
            "halves",
            {
                "color": figkit.OURS,
                "linestyle": "-",
                "lw": 2.2,
                "zorder": 5,
            },
        ),
    )
    for variant, style in styles:
        ax.loglog(steps / unit, abs(errors[variant]), **style)

    # Leading small-h asymptotic terms of the theorems (labeled in legend)
    first, _, second = runs["expansion"]
    small = steps[steps < 0.3 * automatic]
    for idx, term in enumerate((first * small, second * small**2)):
        ax.loglog(
            small / unit,
            term,
            zorder=6,
            label=r"small-$h$ asymptotes" if idx == 0 else None,
            **marks.LAW,
        )

    ax.set_xlim(steps[0] / unit, steps[-1] / unit)
    ax.set_ylim(1e-4, 1e2)
    decimals(ax, (0.01, 0.03, 0.1))
    ax.yaxis.set_minor_locator(ticker.NullLocator())
    ax.set_xlabel("Step Size [Posterior SDs]")
    ax.set_ylabel("Relative Variance Error")
    triangle(ax, (0.0052, 0.45), 1.9, 1)
    triangle(ax, (0.0052, 2.8e-4), 1.9, 2)
    ax.legend(
        loc="upper left",
        frameon=False,
        fontsize=figkit.SMALL - 0.9,
        handlelength=1.8,
        handletextpad=0.4,
        borderpad=0.25,
    )
    note(ax, "no friction", (0.0040, 2.7), va="bottom", color=figkit.DARK_GREY)
    note(
        ax,
        "one estimate",
        (0.025, 0.095),
        ha="right",
        va="bottom",
        color=figkit.HALF_ONE,
    )
    note(
        ax,
        "two halves",
        (0.021, 0.0095),
        ha="left",
        va="top",
        color=figkit.OURS,
        fontweight="bold",
    )
    note(
        ax,
        "exact score",
        (0.20, 4.2e-4),
        ha="right",
        va="top",
        color=figkit.INK,
    )


def epoch_panels(pair: list[axes.Axes], runs: Arrays) -> None:
    """Draw panel (b): enlarged side-by-side independent vs shuffled swap."""
    steps = runs["epoch_steps"]
    for ax, by_batches in zip(pair, abs(runs["epochs"]), strict=True):
        # by_batches[0] = no friction (gray), by_batches[1] = friction (blue)
        ax.loglog(
            steps,
            by_batches[0],
            color=figkit.GREY,
            linestyle=(0, (3.2, 1.4)),
            lw=1.8,
            zorder=3,
        )
        ax.loglog(
            steps,
            by_batches[1],
            color=figkit.OURS,
            linestyle="-",
            lw=2.1,
            zorder=4,
        )
        ax.set_xlim(steps[0], steps[-1])
        ax.set_ylim(1e-5, 2.5)
        ax.yaxis.set_major_locator(ticker.LogLocator(numticks=4))
        ax.yaxis.set_minor_locator(ticker.NullLocator())
        decimals(ax, (0.02, 0.1))
        triangle(ax, (0.017, 1.8e-3), 2.2, 1)
        triangle(ax, (0.095, 1.8e-5), 2.2, 2)

    # Direct curve labels showing the mirror swap
    note(
        pair[0],
        "no friction",
        (0.015, 0.18),
        ha="left",
        color=figkit.DARK_GREY,
    )
    note(
        pair[0],
        "friction",
        (0.32, 3.8e-4),
        ha="right",
        color=figkit.OURS,
        fontweight="bold",
    )
    note(
        pair[1],
        "friction",
        (0.015, 0.24),
        ha="left",
        color=figkit.OURS,
        fontweight="bold",
    )
    note(
        pair[1],
        "no friction",
        (0.35, 3.2e-4),
        ha="right",
        color=figkit.DARK_GREY,
    )
    pair[0].set_ylabel("Relative Error")
    pair[0].set_xlabel("Step Size [Posterior SDs]", x=1.05)


def draw(runs: Arrays) -> None:
    """Draw the equal-height 2-story figure from stored data."""
    figkit.use("jmlr")
    fig, panels = figkit.subplots(
        1,
        3,
        height=2.45,
        width_ratios=(1.55, 1.0, 1.0),
        gridspec_kw={"wspace": 0.12},
    )
    left, first, second = panels
    second.sharey(first)
    second.tick_params(labelleft=False)
    posterior_panel(left, runs)
    epoch_panels([first, second], runs)
    figkit.panel(left, "a", "binomial log-odds rates")
    figkit.panel(first, "b1", "independent batches")
    figkit.panel(second, "b2", "shuffled epochs")
    figkit.save(fig, FIGURE)


def slope(steps: np.ndarray, errors: np.ndarray) -> float:
    """Fit the slope of log |error| against log step, both of shape (n,)."""
    return float(np.polyfit(np.log(steps), np.log(abs(errors)), 1)[0])


def percent(error: float) -> str:
    """Write a relative error as a percentage with two digits or more."""
    value = 100 * error
    digits = max(0, 1 - int(np.floor(np.log10(abs(value)))))
    return f"\\ensuremath{{{value:.{digits}f}}}"


def posterior_macros(runs: Arrays) -> dict[str, str]:
    """Compute the numbers of panel (a) for the text and the caption."""
    unit = float(runs["variance"]) ** 0.5
    steps, automatic = runs["steps"], float(runs["automatic"])
    errors = posterior_errors(runs)
    out = {
        "Successes": f"{runs['successes']}",
        "Trials": f"{runs['trials']:,}".replace(",", "{,}"),
        "Skewness": f"\\ensuremath{{{runs['skewness']:.2f}}}",
        "Step": f"{automatic:.4f}",
        "StepUnits": f"{automatic / unit:.3f}",
    }
    fitted = np.append(runs["small_steps"], steps[0])
    names = {"full": "Full", "none": "None", "one": "One", "halves": "Halves"}
    for below, (variant, name) in zip(
        runs["small"], names.items(), strict=True
    ):
        error = errors[variant]
        out[f"Error{name}"] = percent(error[np.isclose(steps, automatic)][0])
        out[f"Slope{name}"] = f"{slope(fitted, np.append(below, error[0])):.2f}"
    for name in ("one", "halves"):
        error = errors[name][np.isclose(steps, 2 * automatic)][0]
        out[f"Twice{names[name]}"] = percent(error)
    gap = np.log(errors["halves"] / errors["one"])
    k = np.flatnonzero((gap[:-1] < 0) & (gap[1:] >= 0))[-1]
    ratio = np.interp(0.0, gap[k : k + 2], np.log(steps[k : k + 2]))
    out["Crossing"] = f"{np.exp(ratio) / automatic:.1f}"
    smallest = 2 * float(runs["trials"]) ** 2 * (7 / 8) / (16 * 14)
    out["Cap"] = f"{(1.5 / smallest) ** 0.5 / automatic:.2f}"
    first, full, second = runs["expansion"]
    out["CoefficientNone"] = f"{first * unit:.1f}"
    out["CoefficientFull"] = f"\\ensuremath{{{full * unit**2:.3f}}}"
    out["CoefficientHalves"] = f"{second * unit**2:.1f}"
    small, halves = runs["small_steps"], runs["small"][-1]
    limit = np.polyfit(small, halves / small**2, 2)[-1]
    out["CoefficientSolved"] = f"{limit * unit**2:.1f}"
    return out


def epoch_macros(runs: Arrays) -> dict[str, str]:
    """Compute the numbers of panel (b) and the epoch-length macros."""
    out = {}
    small = runs["epoch_steps"][:3]
    for i, batches in enumerate(("Independent", "Shuffled")):
        for j, friction in enumerate(("None", "Halves")):
            fit = slope(small, runs["epochs"][i, j, :3])
            out[f"Slope{batches}{friction}"] = f"{fit:.2f}"
    lengths, shares = runs["share_lengths"], runs["shares"]
    for name, length in (("One", 1.0), ("Two", 2.0), ("Five", 5.0)):
        out[f"Share{name}"] = f"{np.interp(length, lengths, shares):.2f}"
    for name, share in (("Tenth", 0.1), ("Half", 0.5), ("Most", 0.9)):
        out[f"Length{name}"] = f"{np.interp(share, shares, lengths):.1f}"
    for size, name in SIZES.items():
        length = epoch_length(size)
        out[f"Length{name}"] = f"{length:.0f}"
        out[f"Share{name}"] = f"{np.interp(length, lengths, shares):.2f}"
    return out


def main() -> None:
    """Draw the figure and write the macros."""
    runs = np.load(DATA / "order_runs.npz")
    checks = np.load(DATA / "order_checks.npz")
    draw(runs)
    lines = ["% Written by scripts/order.py. Do not edit."]
    macros = posterior_macros(runs) | epoch_macros(runs)
    full = posterior_errors(runs)["full"]
    here = np.isclose(runs["steps"], float(runs["automatic"]))
    macros["FullMost"] = limits.at_most(100 * abs(full[here][0]), 1)
    macros["ShareError"] = limits.at_most(checks["shares"][:, 1].max(), 3)
    for name, value in macros.items():
        lines.append(f"\\newcommand{{\\Order{name}}}{{{value}}}")
    NUMBERS.write_text("\n".join(lines) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
