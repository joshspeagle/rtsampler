"""Paper 1 Section 8.3 (P1-R5) & Supp S24: `exact_gradients` (rtsampler 0.2.0).

Kept strictly on `rtsampler 0.2.0` (`exact_gradients_*.npz`) to never mix
0.2.0 and 0.2.1 runs inside one figure (sibling `exact_highd.py` renders the
0.2.1 high-D targets with identical 2-panel grammar).

Exports two figures at JMLR width (6.0 in):
  - `figures/exact_gradients.pdf` (main §8.3): 2 panels sharing target rows
    (with dimension D in row labels):
      (a) Paired cost ratio RT / HMC centered at 1 (adjusted = filled blue
          circle, unadjusted = open blue circle, plus orange X flagging
          HMC unadj. 19/32 diverged on Curved).
      (b) Cost relative to default NUTS (RT adjusted blue circle, MAMS gray X,
          NUTS pilot scales black +), with default NUTS cost listed at right.
  - `figures/supp_exact_forest.pdf` (Supp S24): full 6-method forest plot
    (all 0.2.0), with fixed legend wording ("NUTS, pilot scales") and
    non-overlapping divergence note.

Preserves all macros in `numbers/exact_gradients.tex`.
"""

from __future__ import annotations

from collections.abc import Sequence
import math
import pathlib

import figkit
from matplotlib import axes
import numpy as np

import macros
import marks

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FIGURES = HERE.parent / "figures"

# Label of each posterior and number of parameters.
LABELS = {
    "normal": ("Gaussian, condition 100", 100),
    "digits": ("Logistic, digits", 62),
    "curved": ("Curved, 18 pairs", 36),
    "survey": ("Hierarchical, survey", 31),
    "cancer": ("Logistic, tumors", 31),
    "diabetes": ("Linear, diabetes", 11),
    "schools": ("Hierarchical, schools", 10),
    "housing": ("Student, house prices", 9),
}
SHORT_LABELS = {
    "normal": r"Gaussian ($\kappa{=}100$, $D{=}100$)",
    "digits": r"Logistic, digits ($D{=}62$)",
    "curved": r"Curved, 18 pairs ($D{=}36$)",
    "survey": r"Hierarchical, survey ($D{=}31$)",
    "cancer": r"Logistic, tumors ($D{=}31$)",
    "diabetes": r"Linear, diabetes ($D{=}11$)",
    "schools": r"Hierarchical, schools ($D{=}10$)",
    "housing": r"Student, houses ($D{=}9$)",
}
STYLES = {
    "tested": ("ray tracer, adjusted", marks.RAY, 0.32),
    "hmc": ("HMC, adjusted", marks.HMC, 0.16),
    "mams": ("MAMS", marks.MAMS, 0.0),
    "untested": ("ray tracer, unadjusted", marks.opened(marks.RAY), -0.16),
    "hmc_untested": ("HMC, unadjusted", marks.opened(marks.HMC), -0.32),
    "nuts_pilot": ("NUTS, pilot scales", marks.NUTS, 0.0),
}
LEGEND = (
    "tested",
    "untested",
    "hmc",
    "hmc_untested",
    "mams",
    "nuts_pilot",
)
Race = dict[str, np.ndarray]


def load() -> dict[str, Race]:
    """Read the results of all 0.2.0 races."""
    races = {}
    for name in LABELS:
        races[name] = {}
        for part in ("hmc", "race", "nuts"):
            path = DATA / f"exact_gradients_{part}_{name}.npz"
            with np.load(path) as stored:
                races[name] |= dict(stored)
    return races


def is_complete(race: Race, sampler: str) -> bool:
    """Tell whether all chains of a sampler reached the goal region."""
    key = f"{sampler}_n_lost"
    return key not in race or int(race[key]) == 0


def ratio(
    race: Race, sampler: str, other: str = "nuts"
) -> tuple[float, float, float]:
    """Divide the costs of two samplers and compute 95% bootstrap CI."""
    values = race[f"{sampler}_resampled"] / race[f"{other}_resampled"]
    low, high = np.percentile(values, [2.5, 97.5])
    value = race[f"{sampler}_cost"] / race[f"{other}_cost"]
    return float(value), float(low), float(high)


def draw_paired_main(
    ax_pair: axes.Axes, ax_nuts: axes.Axes, races: dict[str, Race]
) -> None:
    """Draw the 2-panel main §8.3 figure: (a) RT / HMC, (b) Cost vs NUTS."""
    top = len(races) - 1
    for ax in (ax_pair, ax_nuts):
        ax.axvline(1.0, color=figkit.GREY, linewidth=1.35, ls="--", zorder=0)
        for row in range(top):
            ax.axhline(row + 0.5, color="#EAEAEA", linewidth=0.7, zorder=0)

    adj_style = {**marks.RAY, "markersize": 4.8}
    unadj_style = {**marks.opened(marks.RAY), "markersize": 4.8}

    beside = ax_nuts.get_yaxis_transform()
    for row, (name, race) in zip(
        range(top, -1, -1), races.items(), strict=True
    ):
        # Panel (a): paired RT / HMC ratio (adjusted filled, unadjusted open)
        val_a, lo_a, hi_a = ratio(race, "tested", "hmc")
        ax_pair.plot([lo_a, hi_a], [row + 0.16] * 2, color=figkit.OURS, lw=1.3, zorder=3)
        ax_pair.plot(val_a, row + 0.16, linestyle="none", zorder=5, **adj_style)

        if is_complete(race, "hmc_untested"):
            val_u, lo_u, hi_u = ratio(race, "untested", "hmc_untested")
            ax_pair.plot([lo_u, hi_u], [row - 0.16] * 2, color=figkit.OURS, lw=1.2, zorder=3)
            ax_pair.plot(val_u, row - 0.16, linestyle="none", zorder=4, **unadj_style)
        else:
            n_lost = int(race["hmc_untested_n_lost"])
            n_chains = int(race["n_chains"])
            ax_pair.plot(0.35, row - 0.16, "X", color=figkit.RIVAL, ms=5.2, zorder=5)
            ax_pair.text(
                0.40,
                row - 0.16,
                f"HMC unadj.: {n_lost}/{n_chains} diverged",
                ha="left",
                va="center",
                fontsize=figkit.SMALL - 1.5,
                color=figkit.RIVAL,
                style="italic",
                bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.94, "pad": 1.0},
                zorder=6,
            )

        # Panel (b): cost relative to default NUTS (RT adj., MAMS, NUTS pilot)
        for sampler, lift, style in (
            ("tested", 0.22, adj_style),
            ("mams", 0.0, marks.MAMS),
            ("nuts_pilot", -0.22, marks.NUTS),
        ):
            val, lo, hi = ratio(race, sampler, "nuts")
            ax_nuts.plot([lo, hi], [row + lift] * 2, color=style["color"], lw=1.2, zorder=3)
            ax_nuts.plot(val, row + lift, linestyle="none", zorder=4, **style)

        nuts_cost = float(race["nuts_cost"])
        cost = f"{float(f'{nuts_cost:.2g}'):,.0f}"
        ax_nuts.text(
            1.28,
            row,
            cost,
            ha="right",
            va="center",
            transform=beside,
            fontsize=figkit.SMALL - 0.9,
            color=figkit.DARK_GREY,
        )

    ax_nuts.text(
        1.28,
        top + 0.65,
        "NUTS",
        ha="right",
        va="center",
        transform=beside,
        fontsize=figkit.SMALL - 0.8,
        color=figkit.DARK_GREY,
    )

    # Separate per-panel legends tucked directly beneath each panel's own title
    ax_pair.plot([], [], linestyle="none", label="adjusted", **adj_style)
    ax_pair.plot([], [], linestyle="none", label="unadjusted", **unadj_style)
    ax_pair.legend(
        loc="lower left",
        bbox_to_anchor=(-0.02, 1.005),
        ncols=2,
        frameon=False,
        fontsize=figkit.SMALL - 1.2,
        handletextpad=0.12,
        columnspacing=0.85,
        borderpad=0.1,
    )
    ax_pair.set_xscale("log")
    ax_pair.set_xlim(0.30, 2.55)
    ax_pair.set_xticks([0.4, 0.7, 1.0, 1.5, 2.0], ["0.4", "0.7", "1", "1.5", "2"])
    ax_pair.set_xticks([], minor=True)
    ax_pair.set_yticks(range(top, -1, -1), [SHORT_LABELS[n] for n in races])
    ax_pair.tick_params(axis="y", length=0)
    ax_pair.set_ylim(-0.55, top + 0.55)
    ax_pair.set_xlabel("Cost Ratio (RT / HMC)")

    ax_nuts.plot([], [], linestyle="none", label="RT adj.", **adj_style)
    ax_nuts.plot([], [], linestyle="none", label="MAMS", **marks.MAMS)
    ax_nuts.plot([], [], linestyle="none", label="NUTS pilot", **marks.NUTS)
    ax_nuts.legend(
        loc="lower left",
        bbox_to_anchor=(-0.05, 1.005),
        ncols=3,
        frameon=False,
        fontsize=figkit.SMALL - 1.55,
        handletextpad=0.04,
        columnspacing=0.35,
        borderpad=0.1,
    )
    ax_nuts.set_xscale("log")
    ax_nuts.set_xlim(0.16, 1.75)
    ax_nuts.set_xticks([0.2, 0.4, 0.7, 1.0, 1.5], ["0.2", "0.4", "0.7", "1", "1.5"])
    ax_nuts.set_xticks([], minor=True)
    ax_nuts.tick_params(axis="y", length=0, labelleft=False)
    ax_nuts.set_xlabel("Cost over Default NUTS")


def draw_forest(ax: axes.Axes, races: dict[str, Race]) -> None:
    """Draw the full 6-method forest plot (`supp_exact_forest.pdf`, Supp S24)."""
    ax.axvline(1.0, color=figkit.GREY, linewidth=1.4, zorder=0)
    beside = ax.get_yaxis_transform()
    top = len(races) - 1
    for row in range(top):
        ax.axhline(row + 0.5, color="#EAEAEA", linewidth=0.7, zorder=0)
    for row, (name, race) in zip(
        range(top, -1, -1), races.items(), strict=True
    ):
        for sampler, (_, style, lift) in STYLES.items():
            if not is_complete(race, sampler):
                n_lost = int(race[f"{sampler}_n_lost"])
                n_chains = int(race["n_chains"])
                ax.plot(0.068, row + lift, "X", color=style["color"], ms=4.8, zorder=5)
                ax.text(
                    0.078,
                    row + lift,
                    f"HMC unadj.: {n_lost}/{n_chains} diverged",
                    ha="left",
                    va="center",
                    fontsize=figkit.SMALL - 1.1,
                    color=style["color"],
                    style="italic",
                )
                continue
            value, low, high = ratio(race, sampler)
            ax.plot([low, high], [row + lift] * 2, color=style["color"], lw=1.2, zorder=3)
            ax.plot(value, row + lift, linestyle="none", zorder=4, **style)
        nuts_cost = float(race["nuts_cost"])
        cost = f"{float(f'{nuts_cost:.2g}'):,.0f}"
        for place, text in ((1.07, f"{LABELS[name][1]}"), (1.22, cost)):
            ax.text(place, row, text, ha="right", va="center", transform=beside, fontsize=figkit.SMALL - 0.5)
    for place, text in ((1.07, "$D$"), (1.22, "NUTS")):
        ax.text(place, top + 0.72, text, ha="right", va="center", transform=beside, fontsize=figkit.SMALL - 0.5)
    for sampler in LEGEND:
        label, style, _ = STYLES[sampler]
        ax.plot([], [], linestyle="none", label=label, **style)
    ax.figure.legend(
        loc="upper center",
        bbox_to_anchor=(0.50, 0.995),
        ncols=3,
        frameon=False,
        handletextpad=0.15,
        columnspacing=1.4,
        borderpad=0.1,
        fontsize=figkit.SMALL - 0.5,
    )
    ax.set_xscale("log")
    ticks = [0.1, 0.2, 0.5, 1.0, 1.5]
    ax.set_xticks(ticks, [f"{tick:g}" for tick in ticks])
    ax.set_xticks([], minor=True)
    ax.set_xlim(0.06, 1.80)
    names = [LABELS[name][0] for name in races]
    ax.set_yticks(range(top, -1, -1), names)
    ax.tick_params(axis="y", length=0)
    ax.set_ylim(-0.55, top + 0.55)
    ax.set_xlabel("Cost over the Cost of Default NUTS")


def _rounded(value: float) -> str:
    """Write a number of gradients with two digits, for LaTeX."""
    if not np.isfinite(value):
        return r"\infty"
    return f"{float(f'{value:.2g}'):,.0f}".replace(",", "{,}")


def _interval(value: float, low: float, high: float) -> str:
    """Write a ratio with its interval."""
    return f"{value:.2f} ({low:.2f} to {high:.2f})"


def mean_ratio(
    races: Sequence[Race], sampler: str, other: str = "nuts"
) -> tuple[float, float, float]:
    """Compute geometric mean of cost over another sampler with 95% CI."""
    values, samples = [], []
    for race in races:
        values.append(np.log(race[f"{sampler}_cost"] / race[f"{other}_cost"]))
        resampled = race[f"{sampler}_resampled"] / race[f"{other}_resampled"]
        samples.append(np.log(resampled))
    low, high = np.percentile(np.mean(samples, axis=0), [2.5, 97.5])
    return float(np.exp(np.mean(values))), float(np.exp(low)), float(np.exp(high))


def mean_total(races: dict[str, Race], n_chains: int) -> float:
    """Compare all gradients of tested ray tracer with NUTS."""
    logs = []
    for race in races.values():
        own = float(race["tested_cost"] + race["tested_warm_up"])
        nuts = float(race["nuts_cost"] + race["nuts_warm_up"])
        pilot = 4 * float(race["pilot_cost"])
        logs.append(math.log(own / nuts + pilot / (n_chains * nuts)))
    return math.exp(np.mean(logs))


def numbers(races: dict[str, Race]) -> dict[str, str]:
    """Collect all ExactGradients* macros from stored 0.2.0 data."""
    found = {}
    sizes = []
    for name, race in races.items():
        label = name.capitalize()
        bias = 100 * float(race["untested_bias"])
        error = 100 * float(race["untested_bias_error"])
        found[f"BiasUntested{label}"] = macros.uncertain(bias, error)
        sizes.append((abs(bias), error))
        long = float(race["tested_per_effective"] / race["nuts_per_effective"])
        error = long * math.sqrt(4 / (2 * int(race["n_chains"]) - 1))
        found[f"Long{label}"] = macros.uncertain(long, error)
        for sampler in STYLES:
            if is_complete(race, sampler):
                title = sampler.title().replace("_", "") + label
                found[f"Ratio{title}"] = _interval(*ratio(race, sampler))
    found["BiasLeast"] = macros.uncertain(*min(sizes))
    found["BiasMost"] = macros.uncertain(*max(sizes))
    for sampler in STYLES:
        complete = [r for r in races.values() if is_complete(r, sampler)]
        title = sampler.title().replace("_", "")
        found[f"Mean{title}"] = _interval(*mean_ratio(complete, sampler))
    gradients, draws = [], []
    for race in races.values():
        gradients.append(race["nuts_pilot_gradients"] / race["hmc_gradients"])
        draws.append(race["nuts_pilot_cost"] / race["hmc_cost"] / gradients[-1])
    found["PilotGradients"] = f"{np.exp(np.mean(np.log(gradients))):.1f}"
    found["PilotDraws"] = f"{np.exp(np.mean(np.log(draws))):.2f}"
    complete = [r for r in races.values() if is_complete(r, "hmc_untested")]
    found["RayOverHmcUntested"] = _interval(
        *mean_ratio(complete, "untested", "hmc_untested")
    )
    found["RayOverHmc"] = _interval(
        *mean_ratio(list(races.values()), "tested", "hmc")
    )
    free = [
        float(r["hmc_untested_cost"] / r["untested_cost"]) for r in complete
    ]
    found["HmcFreeLeast"] = macros.at_least(min(free), 1)
    found["HmcFreeMost"] = macros.at_most(max(free), 1)
    found["LostHmc"] = f"{int(races['curved']['hmc_untested_n_lost'])}"
    found["TotalFour"] = f"{mean_total(races, 4):.2f}"
    found["TotalMany"] = f"{mean_total(races, 32):.2f}"
    for name in ("curved", "survey"):
        label = name.capitalize()
        with np.load(DATA / f"exact_gradients_half_{name}.npz") as stored:
            found[f"Stay{label}"] = f"{int(stored['full_longest_stay'])}"
            found[f"StayHalf{label}"] = f"{int(stored['half_longest_stay'])}"
            found[f"CostHalf{label}"] = _rounded(float(stored["half_cost"]))
            acceptance = 100 * float(stored["half_acceptance"])
            found[f"AcceptedHalf{label}"] = f"{acceptance:.0f}"
            nuts = float(races[name]["nuts_per_effective"])
            first = float(races[name]["tested_per_effective"])
            second = float(stored["full_per_effective"])
            half = float(stored["half_per_effective"])
            found[f"LongLess{label}"] = f"{min(first, second) / nuts:.1f}"
            found[f"LongMore{label}"] = f"{max(first, second) / nuts:.1f}"
            found[f"LongHalf{label}"] = f"{half / nuts:.1f}"
    return found


def _thousands(cost: float) -> str:
    """Write a cost in thousands with two significant digits."""
    value = float(f"{cost / 1000:.2g}")
    decimals = max(0, 1 - math.floor(math.log10(value)))
    return f"{value:,.{decimals}f}"


def table(races: dict[str, Race]) -> str:
    """Write the table of costs in thousands of gradients per chain."""
    keys = [
        f"{name}_cost" for name in ("nuts", "mams", "hmc", "tested", "untested")
    ]
    keys += [f"{name}_warm_up" for name in ("nuts", "mams", "tested")]
    lines = []
    for name, (label, dim) in LABELS.items():
        race = races[name]
        costs = [float(race[key]) for key in keys]
        costs.append(4 * float(race["pilot_cost"]))
        cells = [_thousands(cost) for cost in costs]
        bias, error = (
            100 * float(race[f"untested_{key}"])
            for key in ("bias", "bias_error")
        )
        cells.append(f"${macros.uncertain(bias, error)}$")
        lines.append(" & ".join([label, str(dim), *cells]) + r" \\")
    return "\n".join(
        [
            "%",
            r"\begin{tabular}{@{}lrrrrrrrrrrr@{}}",
            r"\toprule",
            r"& & \multicolumn{5}{c}{Until the goal} &"
            r" \multicolumn{3}{c}{Warm-up} & & \\",
            r"\cmidrule(lr){3-7}\cmidrule(lr){8-10}",
            r"Target & $D$ & NUTS & MAMS & HMC & ray & unadj. &"
            r" NUTS & MAMS & ray & Pilot & Bias \\",
            r"\midrule",
            *lines,
            r"\bottomrule",
            r"\end{tabular}",
        ]
    )


def main() -> None:
    """Draw main paired figure + Supp S24 full forest at JMLR width (6.0 in)."""
    figkit.use("jmlr")
    races = load()

    # Main §8.3 2-panel paired figure
    fig_m, (ax_p, ax_n) = figkit.subplots(
        1,
        2,
        height=3.92,
        sharey=True,
        constrained_layout=False,
        gridspec_kw={
            "width_ratios": [1.02, 1.03],
            "left": 0.30,
            "right": 0.89,
            "top": 0.84,
            "bottom": 0.13,
            "wspace": 0.11,
        },
    )
    draw_paired_main(ax_p, ax_n, races)
    ax_p.set_title("(a) paired ratio (RT / HMC)", loc="left", fontsize=figkit.SMALL, pad=19)
    ax_n.set_title("(b) cost vs. default NUTS", loc="left", fontsize=figkit.SMALL, pad=19)
    figkit.save(fig_m, FIGURES / "exact_gradients")

    # Supplement S24 full 6-method forest plot
    fig_f, ax_f = figkit.subplots(
        1,
        1,
        height=4.05,
        constrained_layout=False,
        gridspec_kw={"left": 0.27, "right": 0.83, "top": 0.84, "bottom": 0.13},
    )
    draw_forest(ax_f, races)
    figkit.save(fig_f, FIGURES / "supp_exact_forest")

    macros.write("exact_gradients", numbers(races) | {"Table": table(races)})


if __name__ == "__main__":
    main()
