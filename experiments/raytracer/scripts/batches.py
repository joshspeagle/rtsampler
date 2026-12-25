"""Paper 1 Section 8.1 & Supp IV.2 (P1-R3): split `batches` and write macros.

Exports two figures at JMLR width (6.0 in):
  - `figures/batches_whitening.pdf` (Fig A, §8.1): 2 panels sharing one
    encoding (marker = dataset, color = preconditioner):
      (a) Cost per effective sample vs batch size B (all full J, OURS blue),
          with lambda_max labels and a bracket over the flat plateau up to
          B = 3% N.
      (b) Variance ratio vs noise share C: full J (OURS blue) inside a shaded
          +-MC-error band around 1, diag(J) (SAME_BATCH green #009E73, open),
          and SD-scaled (GREY filled).
  - `figures/supp_batches_parity.pdf` (Supp IV.2): offloaded 3-sampler parity
    dot plot (RT blue circle, SGHMC filled orange diamond, SGNHT open orange
    diamond).

Writes all existing macros in `numbers/batches.tex` AND writes the exact
3-column parity table macros into `numbers/batches_parity_table.tex`.
"""

from __future__ import annotations

import math
import pathlib

import figkit
from matplotlib import axes
import numpy as np

import batch_settings
import batches_runs
import macros
import marks

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FIGURES = HERE.parent / "figures"

# Posterior: marker, label, and label height in panel (a).
STYLES = {
    "doctor": ("^", "visits", 17.5),
    "additive": ("s", "additive", 5.2),
    "houses": ("D", "prices", 1.78),
    "survey": ("o", "survey", 0.78),
}
SCALED = ("doctor", "houses", "survey")
RIVALS = {
    "price": ("ray tracer", marks.RAY, 0.22),
    "sghmc": ("SGHMC", marks.SGHMC, 0.0),
    "sgnht": ("SGNHT", marks.opened(marks.SGHMC), -0.22),
}
CHOSEN = batches_runs.BATCH_SIZES.index(64)
LIMIT = 0.03

Runs = dict[str, dict[str, np.ndarray]]


def with_commas(value: float) -> str:
    """Write a rounded number with thin commas between the thousands."""
    return f"{value:,.0f}".replace(",", "{,}")


def load(part: str, names: tuple[str, ...] = tuple(STYLES)) -> Runs:
    """Read one part of the runs for some posteriors."""
    found = {}
    for name in names:
        with np.load(DATA / f"batches_{part}_{name}.npz") as stored:
            found[name] = dict(stored)
    return found


def predicted(prices: dict[str, np.ndarray], sizes: np.ndarray) -> np.ndarray:
    """Predict the cost along the widest axis for many batch sizes."""
    widths, n_data = prices["widths"], int(prices["n_data"])
    found = []
    for size in sizes:
        settings = batch_settings.choose_settings(
            n_data, 1 / widths[0], len(widths), int(size)
        )
        law, _ = batches_runs.predicted_price(
            widths[-1:], settings, 1.0, len(widths)
        )
        found.append(law[0])
    return np.array(found)


def draw_prices(ax: axes.Axes, prices: Runs, recommended: Runs) -> None:
    """Fig A panel (a): cost vs batch size B (all full J, blue) + plateau bracket."""
    sizes = 2 * np.unique(np.geomspace(6, 2700, 200).round())
    for name, (marker, label, height) in STYLES.items():
        found, widest = prices[name], len(prices[name]["widths"]) - 1
        ax.plot(sizes, predicted(found, sizes), **marks.LAW)
        limit = np.array([2 * round(LIMIT * float(found["n_data"]) / 2)])
        ax.plot(limit, predicted(found, limit), "|", ms=10, color=figkit.INK, zorder=3)
        ax.errorbar(
            found["batch_size"],
            found["price"][:, widest],
            found["price_error"][:, widest],
            linestyle="none",
            elinewidth=1.0,
            zorder=4,
            **{**marks.RAY, "marker": marker},
        )
        if name in recommended:
            rec = recommended[name]
            ax.errorbar(
                float(rec["batch_size"]),
                float(rec["price"][widest]),
                float(rec["price_error"][widest]),
                linestyle="none",
                elinewidth=1.0,
                zorder=5,
                **marks.opened({**marks.RAY, "marker": marker, "markersize": 5.0}),
            )
        width = f"{found['widths'][widest]:.1f}"
        ax.text(
            12.5,
            height,
            rf"{label} ($\lambda_{{\max}} = {width}$)",
            va="center",
            ha="left",
            fontsize=figkit.SMALL - 1.1,
            color=figkit.INK,
        )

    # Clean bracket over the flat plateau up to B = 3% N (B = 16 to 620)
    y_br, tick_h = 39.0, 31.5
    ax.plot(
        [16.0, 16.0, 620.0, 620.0],
        [tick_h, y_br, y_br, tick_h],
        color=figkit.OURS,
        lw=1.0,
        zorder=4,
    )
    ax.text(
        math.sqrt(16.0 * 620.0),
        y_br * 1.13,
        r"flat up to $B = 3\%N$",
        ha="center",
        va="bottom",
        fontsize=figkit.SMALL - 1.0,
        color=figkit.OURS,
    )
    ax.text(
        4800,
        68,
        r"open: $B{=}3\%N$",
        ha="right",
        va="top",
        fontsize=figkit.SMALL - 1.1,
        color=figkit.OURS,
    )
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(10, 6800)
    ax.set_ylim(0.58, 95)
    ticks = batches_runs.BATCH_SIZES
    ax.set_xticks(ticks, [f"{tick:,}" for tick in ticks])
    ax.set_xticks([], minor=True)
    ax.set_yticks([1, 10], ["1", "10"])
    ax.set_xlabel("Batch Size $B$")
    ax.set_ylabel("Cost per Sample [Passes]")


def relative_cost(
    part: str, runs: dict[str, np.ndarray]
) -> tuple[float, float]:
    """Divide the costs at B = 64 by the prediction and average over all axes."""
    row = {
        key: runs[key][CHOSEN] if part == "price" else runs[key]
        for key in ("price", "price_error", "price_law")
    }
    law = row["price_law"]
    dim = len(law)
    errors = row["price_error"][:dim] / law
    return float(np.mean(row["price"][:dim] / law)), float(
        np.linalg.norm(errors) / dim
    )


def draw_rivals(ax: axes.Axes, runs: dict[str, Runs]) -> None:
    """Offloaded parity panel (`supp_batches_parity.pdf`, Supp IV.2)."""
    top = len(STYLES) - 1
    ax.axvline(1.0, **marks.LAW)
    for part, (label, style, lift) in RIVALS.items():
        points = [relative_cost(part, runs[part][name]) for name in STYLES]
        value, error = np.array(points).T
        ax.errorbar(
            value,
            top + lift - np.arange(top + 1),
            xerr=error,
            linestyle="none",
            elinewidth=1.1,
            zorder=4,
            **style,
        )
        ax.plot([], [], linestyle="none", label=label, **style)
    for row in range(top):
        ax.axhline(row + 0.5, color="#EAEAEA", lw=0.7, zorder=0)
    ax.legend(
        loc="upper right",
        frameon=False,
        handletextpad=0.2,
        borderpad=0.1,
        labelspacing=0.35,
        fontsize=figkit.SMALL - 0.5,
    )
    labels = {
        "doctor": "Doctor visits ($D{=}10$)",
        "additive": "Additive houses ($D{=}153$)",
        "houses": "House prices ($D{=}9$)",
        "survey": "Affairs survey ($D{=}17$)",
    }
    ax.set_yticks(range(top, -1, -1), [labels[n] for n in STYLES])
    ax.tick_params(axis="y", length=0)
    ax.set_ylim(-0.55, top + 0.55)
    ax.set_xlim(0.76, 1.24)
    ax.set_xticks([0.8, 0.9, 1.0, 1.1, 1.2])
    ax.set_xlabel("Axis-Averaged Cost over Prediction ($B = 64$)")


def shares(name: str, normal: Runs) -> np.ndarray:
    """Return the shares of the axes in the noise of the scaled coordinates."""
    if name in normal:
        return normal[name]["shares"]
    with np.load(DATA / f"noise_check_{name}.npz") as stored:
        return stored["shares"]


def draw_ratios(
    ax: axes.Axes, prices: Runs, scaled: Runs, normal: Runs, diag_j: Runs
) -> None:
    """Fig A panel (b): variance ratio vs noise share C with +-MC band."""
    # Compute empirical +-2.5 SE Monte Carlo band around 1 from stored ratio_error
    max_se = max(
        float(prices[name]["ratio_error"][CHOSEN, len(prices[name]["widths"]) :].max())
        for name in STYLES
    )
    band = 2.5 * max_se  # ~0.046 (~+-5% MC band encompassing all full-J points)
    ax.axhspan(1.0 - band, 1.0 + band, color=figkit.SUBSPACE_NOISY, alpha=0.22, lw=0, zorder=1)
    ax.axhline(1.0 - band, color=figkit.OURS, lw=0.6, ls=":", alpha=0.65, zorder=2)
    ax.axhline(1.0 + band, color=figkit.OURS, lw=0.6, ls=":", alpha=0.65, zorder=2)
    ax.axhline(1.0, **marks.LAW)

    grey = {**marks.RAY, "color": figkit.GREY, "linestyle": "none", "markersize": 3.9}
    green = {
        **marks.opened(marks.RAY),
        "color": figkit.SAME_BATCH,
        "linestyle": "none",
        "markersize": 4.0,
        "markeredgewidth": 1.0,
    }
    for name, (marker, _, _) in STYLES.items():
        share = shares(name, normal)
        dim = len(share)
        if name in SCALED:
            ax.plot(share, normal[name]["ratio"], **marks.LAW)
            ratios = scaled[name]["ratio"][dim:]
            ax.plot(share, ratios, **{**grey, "marker": marker}, zorder=2)
        if name in diag_j:
            ax.plot(
                diag_j[name]["diag_shares"],
                diag_j[name]["diag_ratio"],
                **{**green, "marker": marker},
                zorder=3,
            )
        ratios = prices[name]["ratio"][CHOSEN, dim:]
        small = 2.7 if name == "additive" else 4.1
        style = {
            **marks.RAY,
            "marker": marker,
            "markersize": small,
            "markeredgecolor": "white",
            "markeredgewidth": 0.45,
        }
        ax.plot(share, ratios, linestyle="none", zorder=5, **style)

    ax.text(
        0.008,
        1.75,
        rf"full $J$ (inside $\pm{100*band:.1f}\%$ MC band)",
        va="bottom",
        ha="left",
        color=figkit.OURS,
        fontsize=figkit.SMALL - 1.1,
    )
    ax.text(
        0.009,
        0.27,
        r"$\mathrm{diag}(J)$",
        va="center",
        ha="left",
        color=figkit.SAME_BATCH,
        fontsize=figkit.SMALL - 0.8,
    )
    ax.text(
        0.42,
        0.045,
        "SD scaled",
        va="center",
        ha="left",
        color=figkit.GREY,
        fontsize=figkit.SMALL - 0.8,
    )
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(0.0046, 9.5)
    ax.set_ylim(0.0115, 9.0)
    ax.set_xticks([0.01, 0.1, 1], ["0.01", "0.1", "1"])
    ax.set_yticks([0.1, 1], ["0.1", "1"])
    ax.set_xlabel("Share of the Noise $C$")
    ax.set_ylabel("Variance over Reference")


def _largest_error(part: str, runs: dict[str, np.ndarray]) -> float:
    """Return the largest error of a variance at B = 64, in percent."""
    ratio = runs["ratio"][CHOSEN] if part == "price" else runs["ratio"]
    return 100 * float(np.abs(ratio - 1).max())


def next_batch(row: dict[str, np.ndarray]) -> float:
    """Compare first batch size above 2% N with smaller ones."""
    widths = row["widths"]
    dim = widths.size
    costs = (row["price"][:, :dim] / widths).mean(axis=1)
    errors = np.linalg.norm(row["price_error"][:, :dim] / widths, axis=1) / dim
    small = row["batch_size"] < 0.02 * float(row["n_data"])
    level = np.average(costs[small], weights=errors[small] ** -2)
    return float(costs[~small][0] / level)


def parity_table_macros(runs: dict[str, Runs]) -> dict[str, str]:
    """Build exact LaTeX macros for the 3-column parity table addition."""
    found: dict[str, str] = {}
    part_names = {"price": "Ray", "sghmc": "Sghmc", "sgnht": "Sgnht"}
    for name in STYLES:
        d_tag = name.capitalize()
        for part, p_tag in part_names.items():
            val, err = relative_cost(part, runs[part][name])
            found[f"{p_tag}{d_tag}"] = macros.uncertain(val, err)
            found[f"{p_tag}{d_tag}MaxErr"] = macros.at_most(
                _largest_error(part, runs[part][name]), 1
            )
    return found


def numbers(
    runs: dict[str, Runs], scaled: Runs, normal: Runs
) -> dict[str, str]:
    """Collect all Batches* macros from stored data."""
    found: dict[str, str] = {}
    prices = runs["price"]
    for name in STYLES:
        label, row = name.capitalize(), prices[name]
        widths = row["widths"]
        dim = len(widths)
        found |= {
            f"Data{label}": f"{int(row['n_data']):,}".replace(",", "{,}"),
            f"Dim{label}": f"{dim}",
            f"WidthLeast{label}": f"{widths[0]:.2f}",
            f"WidthMost{label}": f"{widths[-1]:.2f}",
            f"SetUp{label}": with_commas(float(row["setup_passes"])),
            f"CostLaw{label}": f"{row['price_law'][CHOSEN, -1]:.2f}",
        }
        for place, index in (("Small", 0), ("Middle", CHOSEN), ("Large", -1)):
            found[f"Cost{place}{label}"] = macros.uncertain(
                row["price"][index, dim - 1], row["price_error"][index, dim - 1]
            )
    for name in SCALED:
        label = name.capitalize()
        share = normal[name]["shares"]
        dim = len(share)
        ratios = scaled[name]["ratio"][dim:]
        dearest = dim + int(np.argmax(scaled[name]["price_law"]))
        found |= {
            f"TopShare{label}": f"{100 * share.max() / dim:.0f}",
            f"LeastShareRatio{label}": f"{share.max() / share.min():.0f}",
            f"ColdScaled{label}": f"{ratios.min():.2g}",
            f"HotScaled{label}": f"{ratios.max():.1f}",
            f"MeanErrorScaled{label}": f"{100 * abs(ratios.mean() - 1):.1f}",
            f"CostScaled{label}": macros.uncertain(
                scaled[name]["price"][dearest],
                scaled[name]["price_error"][dearest],
            ),
        }
    errors = {
        part: max(_largest_error(part, runs[part][name]) for name in STYLES)
        for part in RIVALS
    }
    rival_only_parts = ("sghmc", "sgnht")
    rival_costs = [
        relative_cost(part, runs[part][name])[0]
        for part in rival_only_parts
        for name in STYLES
    ]
    all_sizes = max(
        100 * np.abs(row["ratio"] - 1).max() for row in prices.values()
    )
    middle = max(_largest_error("price", row) for row in prices.values())
    savings = [
        100
        * (
            1
            - relative_cost("sghmc", runs["sghmc"][name])[0]
            / relative_cost("price", prices[name])[0]
        )
        for name in STYLES
        if prices[name]["widths"].size < 20
    ]
    rises = [100 * (next_batch(row) - 1) for row in prices.values()]
    set_up = [float(row["setup_passes"]) for row in prices.values()]
    below = [
        100
        * (
            1
            - np.mean(
                row["price"][-1, : row["widths"].size] / row["price_law"][-1]
            )
        )
        for row in prices.values()
    ]
    found |= {
        "VarianceError": macros.at_most(all_sizes, 1),
        "VarianceErrorMiddle": macros.at_most(middle, 1),
        "RivalError": macros.at_most(
            max(errors[p] for p in rival_only_parts), 1
        ),
        "RivalCostLeast": f"{min(rival_costs):.2f}",
        "RivalCostMost": f"{max(rival_costs):.3f}",
        "SavingLeast": f"{min(savings):.0f}",
        "SavingMost": f"{max(savings):.0f}",
        "RiseLeast": f"{min(rises):.0f}",
        "RiseMost": f"{max(rises):.0f}",
        "SetUpLeast": with_commas(min(set_up)),
        "SetUpMost": with_commas(max(set_up)),
        "LargeBelowMost": f"{max(below):.0f}",
    }
    rhat = 0.0
    for name in batches_runs.WIDE:
        with np.load(DATA / f"batches_reference_{name}.npz") as stored:
            rhat = max(rhat, float(stored["rhat"]))
    found["RhatMost"] = macros.at_most(rhat, 3)
    with np.load(DATA / "noise_check_additive.npz") as stored:
        cost = float(stored["scaled_cost"])
    found["CostScaledAdditive"] = with_commas(float(f"{cost:.2g}"))
    medians = {}
    for name in (*STYLES, "cubic"):
        with np.load(DATA / f"noise_check_{name}.npz") as stored:
            values = stored["eigenvalues"]
        medians[name] = np.median(values[:, 0]), np.median(values[:, -1])
    least, most = zip(*(medians[name] for name in STYLES), strict=True)
    found["NoiseLeast"] = macros.at_least(min(least), 2)
    found["NoiseMost"] = macros.at_most(max(most), 2)
    with np.load(DATA / "batches_price_cubic.npz") as stored:
        dim = stored["widths"].size
        ratios = stored["ratio"][0, :dim]
    return found | {
        "DimCubic": f"{dim}",
        "NoiseLeastCubic": f"{medians['cubic'][0]:.2f}",
        "NoiseMostCubic": f"{medians['cubic'][1]:.0f}",
        "RatioLeastCubic": f"{ratios.min():.2f}",
        "RatioMostCubic": f"{ratios.max():.0f}",
        "WrongCubic": f"{np.sum(np.abs(ratios - 1) > 0.1)}",
    }


def main() -> None:
    """Draw split figures at JMLR width (6.0 in) and write macros."""
    import math  # noqa: F401 (used in draw_prices via global math)

    figkit.use("jmlr")
    runs = {part: load(part) for part in RIVALS}
    scaled, normal = load("scaled", SCALED), load("normal", SCALED)
    recommended = load("recommended")
    diag_j = load("diag_j", SCALED)

    # Fig A (§8.1): whitening plateau + variance ratio across preconditioners
    fig_a, (ax_p, ax_r) = figkit.subplots(
        1, 2, height=2.68, gridspec_kw={"width_ratios": [1.14, 1.0]}
    )
    draw_prices(ax_p, runs["price"], recommended)
    draw_ratios(ax_r, runs["price"], scaled, normal, diag_j)
    figkit.panel(ax_p, "a", "cost per effective sample (full $J$)")
    figkit.panel(ax_r, "b", "variance across preconditioners")
    # Shared dataset-marker legend along top of Fig A
    for _, (marker, label, _) in STYLES.items():
        ax_p.plot(
            [],
            [],
            linestyle="none",
            marker=marker,
            color=figkit.DARK_GREY,
            markersize=4.5,
            label=label,
        )
    fig_a.legend(
        loc="outside upper center",
        ncols=4,
        frameon=False,
        handletextpad=0.25,
        columnspacing=1.4,
        borderpad=0.1,
        fontsize=figkit.SMALL - 0.6,
    )
    figkit.save(fig_a, FIGURES / "batches_whitening")

    # Offloaded parity plot (Supp IV.2)
    fig_b, ax_b = figkit.subplots(1, 1, height=2.25)
    draw_rivals(ax_b, runs)
    figkit.save(fig_b, FIGURES / "supp_batches_parity")

    macros.write("batches", numbers(runs, scaled, normal))
    parity_macros = parity_table_macros(runs)
    macros.write("batches_parity_table", parity_macros)
    rival_only_vals = [
        relative_cost(part, runs[part][name])[0]
        for part in ("sghmc", "sgnht")
        for name in STYLES
    ]
    rival_min = f"{min(rival_only_vals):.2f}"
    rival_max = f"{max(rival_only_vals):.3f}"
    parity_path = HERE.parent / "numbers" / "batches_parity_table.tex"
    with parity_path.open("a", encoding="utf-8") as fh:
        fh.write(f"\\newcommand{{\\BatchesRivalRatioMin}}{{{rival_min}}}\n")
        fh.write(f"\\newcommand{{\\BatchesRivalRatioMax}}{{{rival_max}}}\n")
    print(
        "batches_parity_table:",
        parity_macros,
        {"BatchesRivalRatioMin": rival_min, "BatchesRivalRatioMax": rival_max},
    )


if __name__ == "__main__":
    import math
    main()
