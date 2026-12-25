"""Cold-start accuracy comparison (Paper 2, Section 7.1 and Supplement IV.2).

Writes two figures from `data/race_*.npz`, `data/bands_*.npz`, and
`data/price_*.npz`:
  1. `figures/race.pdf` (main paper, Section 7.1): 2-panel end-of-budget dot
     plot comparing Variance RMSE beside Mean RMSE [Posterior SDs], with rows
     grouped into `Tuning-free (warm-up included)` vs `Oracle-tuned rivals`,
     color by sampler family (matching the unified encoding contract), and
     marker shape by dataset (California Housing, Doctor Visits, Amazon Access)
     with 1-SE Monte Carlo error bars.
  2. `figures/supp_race_curves.pdf` (Supplement IV.2): full learning curves
     against data passes per chain, with "control variates" terminology and
     sensible pass-axis clipping.

Also writes `numbers/race.tex` and `numbers/race_table.tex` with all macros
referenced by the manuscript.
"""

from __future__ import annotations

import pathlib
from typing import Any

import figkit
from matplotlib import axes
from matplotlib import figure
from matplotlib import lines
import matplotlib.pyplot as plt
import numpy as np
import plotstyle

import limits
import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent
PANELS = (
    ("housing_student", "House", "California Housing"),
    ("doctor", "Doctor", "Doctor Visits"),
    ("amazon", "Access", "Amazon Access"),
)
FAMILIES = {
    "Ours": ("ours",),
    "Anchored": ("ours_cv",),
    "One": ("sgnht", "sghmc", "sghmc_tuned"),
    "Damped": ("mccadl", "nogin"),
    "Shuffled": ("ubu", "shuffled"),
    "Control": ("sgld_cv",),
    "Nuts": ("nuts",),
}
LEGEND_CURVES = {
    "Ours": "ours",
    "Anchored": "ours, control variates",
    "One": "best: SGHMC / SGNHT",
    "Damped": "best: mCCAdL / NOGIN",
    "Shuffled": "best: undamped / SMS-UBU",
    "Control": "SGLD-CV",
}
WIDTHS = {"Ours": 2.2, "Anchored": 2.0, "Shuffled": 1.9}
N_CHAINS = 32
SAMPLERS = (
    ("ours", "ours"),
    ("ours_cv", "ours, CV"),
    ("sghmc", "SGHMC"),
    ("sghmc_tuned", "SGHMC, $\\gamma$ tuned"),
    ("sgnht", "SGNHT"),
    ("mccadl", "mCCAdL"),
    ("nogin", "NOGIN"),
    ("shuffled", "undamped"),
    ("ubu", "SMS-UBU"),
    ("sgld_cv", "SGLD-CV"),
    ("nuts", "NUTS"),
)
AUTOMATIC = ("ours", "ours_cv", "nuts")
SAME = ("sghmc", "sghmc_tuned", "sgnht", "mccadl", "nogin", "shuffled", "ubu")
GROUP = 8
TABLE_HEADS = {
    "housing_student": "California Housing",
    "doctor": "Doctor Visits",
    "amazon": "Amazon Access",
}

# Dataset marker encoding for the main 2-panel dot plot
DATASET_MARKS = (
    ("housing_student", "California Housing", "o", -0.22),
    ("doctor", "Doctor Visits", "s", 0.00),
    ("amazon", "Amazon Access", "D", 0.22),
)


def best(problem: str, members: tuple[str, ...]) -> dict[str, Any] | None:
    """Return the run of a family with the smallest last variance RMSE."""
    found = []
    for member in members:
        pattern = f"race_{problem}_{member}_x*_B*.npz"
        for path in sorted((ROOT / "data").glob(pattern)):
            with np.load(path) as run:
                last = float(run["variances"][-1])
                multiple = float(run["multiple"])
                ratio = float(run["ratio"]) if "ratio" in run else np.nan
            last = last if np.isfinite(last) else np.inf
            found.append((last, path, member, (multiple, ratio)))
    if not found:
        return None
    last, path, member, (multiple, ratio) = min(found, key=lambda f: f[0])
    points = [point for _, _, name, point in found if name == member]
    near = [(2 * multiple, ratio), (multiple / 2, ratio)]
    if np.isfinite(ratio):
        near += [(multiple, 2 * ratio), (multiple, ratio / 2)]
    run = np.load(path)
    return {
        "budgets": run["budgets"],
        "errors": run["variances"],
        "means": float(run["means"][-1]),
        "step_size": float(run["step_size"]),
        "member": member,
        "multiple": multiple,
        "ratio": ratio,
        "inside": all(is_among(point, points) for point in near),
        "last": last,
        "diverged": int(run["diverged"]),
    }


def load_short_nuts(problem: str) -> dict[str, float] | None:
    """Load 15-iteration Hessian-warmed NUTS results if available."""
    path = ROOT / "data" / f"race_{problem}_nuts_short.npz"
    if not path.exists():
        return None
    with np.load(path) as run:
        return {
            "last": float(run["variances"]),
            "means": float(run["means"]),
            "passes": float(run["passes"]),
        }


def is_among(
    point: tuple[float, float], points: list[tuple[float, float]]
) -> bool:
    """Return whether a step and a friction were run. A ratio may be nan."""
    return any(
        np.allclose(point, other, equal_nan=True, atol=0) for other in points
    )


def first_draws(problem: str) -> str | None:
    """Return the mean passes until the first draw of a chain of NUTS."""
    passes = []
    pattern = f"{problem}_[0-9]*.npz"
    for path in (ROOT / "data" / "race_chains").glob(pattern):
        with np.load(path) as chain:
            passes.append(float(chain["warm_up"]) + float(chain["steps"][0]))
    return f"{np.mean(passes):,.0f}" if passes else None


def relative_scatters(problem: str) -> tuple[float, float]:
    """Return relative MC standard errors of variance RMSE and mean RMSE."""
    with np.load(ROOT / "data" / f"bands_{problem}_B16_s1.npz") as run:
        kept = 0.8 * N_CHAINS * float(run["n_steps"])
        passes = kept * float(run["batch_size"]) / float(run["n_data"])
        cost_var = passes * (run["ours_error"] / run["ours_ratio"]) ** 2 / 2
    p_path = ROOT / "data" / f"price_{problem}_B16_s1.npz"
    cost_mean = (
        np.load(p_path)["measured_passes"] if p_path.exists() else cost_var
    )
    n_var = GROUP * 100 / cost_var
    n_mean = GROUP * 100 / cost_mean
    rng = np.random.default_rng(0)
    shape = (4000, N_CHAINS // GROUP, len(n_var))
    ratios = rng.chisquare(n_var, shape) / n_var
    var_err = np.sqrt(np.mean((ratios - 1) ** 2, (1, 2)))
    zmeans = rng.normal(0.0, 1.0 / np.sqrt(n_mean), shape)
    mean_err = np.sqrt(np.mean(zmeans**2, (1, 2)))
    return float(var_err.std() / var_err.mean()), float(
        mean_err.std() / mean_err.mean()
    )


def relative_scatter(problem: str) -> float:
    """Return relative MC scatter of our variance RMSE (for RaceScatter)."""
    return relative_scatters(problem)[0]


def first_below(row: dict[str, Any], level: float) -> float:
    """Return the first budget from which on the error stays below a level."""
    above = np.flatnonzero(~(row["errors"] <= level))
    start = above[-1] + 1 if len(above) else 0
    return (
        float(row["budgets"][start]) if start < len(row["budgets"]) else np.inf
    )


def predicted_shift(problem: str, row: dict[str, Any]) -> str:
    """Return the predicted shift of the means of mCCAdL or NOGIN (skew.py)."""
    path = ROOT / "data" / f"skew_{problem}.npz"
    if not path.exists():
        return "??"
    shift = np.load(path)["shift"]
    factor = {"mccadl": 0.5, "nogin": 0.25}[row["member"]]
    scale = factor * row["step_size"] ** 2 / 16**2
    return f"{scale * np.sqrt(np.mean(shift**2)):.2f}"


def fraction(multiple: float) -> str:
    """Format a power of two, for example 0.25 as 1/4."""
    if multiple >= 1:
        return f"{multiple:g}"
    return f"1/{1 / multiple:g}"


def write_table(rows: dict[str, dict[str, Any]]) -> None:
    """Write the last errors of every sampler with its best step."""
    heads = [
        rf"\multicolumn{{3}}{{c}}{{{title}}}" for title in TABLE_HEADS.values()
    ]
    rules = [
        rf"\cmidrule(lr){{{3 * k + 2}-{3 * k + 4}}}" for k in range(len(heads))
    ]
    text = [
        "% Written by scripts/race_figure.py. Do not edit.",
        r"\newcommand{\tabrace}{%",
        r"\begin{tabular}{@{}l" + "rrr" * len(heads) + r"@{}}",
        r"\toprule",
        " & " + " & ".join(heads) + r" \\",
        "".join(rules),
        "Sampler" + " & step & var. & mean" * len(heads) + r" \\",
        r"\midrule",
    ]
    for key, heading in SAMPLERS:
        cells = []
        for problem in TABLE_HEADS:
            row = rows.get(f"{problem}/{key}")
            if row is None:
                cells += ["", "--", "--"]
                continue
            step = "" if key in AUTOMATIC else fraction(row["multiple"])
            if np.isfinite(row["ratio"]):
                step += f" ({fraction(row['ratio'])})"
            cells.append(step)
            cells += [
                f"{value:.3f}" if value < 10 else "$>10$"
                for value in (row["last"], row["means"])
            ]
        text.append(f"{heading} & " + " & ".join(cells) + r" \\")
    text += [r"\bottomrule", r"\end{tabular}}"]
    path = ROOT / "numbers" / "race_table.tex"
    path.write_text("\n".join(text) + "\n")


def look(family: str) -> dict[str, Any]:
    """Return line styling of a family for the supplement learning curves."""
    return {
        **marks.line(FAMILIES[family][0]),
        "linewidth": WIDTHS.get(family, 1.5),
        "zorder": 5 if family in ("Ours", "Anchored") else 3,
    }


def seconds_per_chain(problem: str) -> dict[str, str]:
    """Return seconds of one core per chain for our sampler and for NUTS."""
    found = {}
    path = ROOT / "data" / f"race_{problem}_ours_x1_B16.npz"
    if path.exists():
        found["OursSeconds"] = float(np.load(path)["seconds"]) / N_CHAINS
    pattern = f"{problem}_[0-9]*.npz"
    single = [
        float(np.load(chain)["seconds"])
        for chain in (ROOT / "data" / "race_chains").glob(pattern)
    ]
    if single:
        found["NutsSeconds"] = float(np.mean(single))
    return {name: f"{float(f'{t:.2g}'):,.4g}" for name, t in found.items()}


def panel_macros(
    problem: str, rows: dict[str, dict[str, Any] | None]
) -> dict[str, str]:
    """Return the numbers of one posterior as text macros."""
    macros = {}
    for family, row in rows.items():
        if row is None:
            continue
        macros[family] = f"{row['last']:.3f}"
        macros[f"{family}Passes"] = f"{row['budgets'][-1]:,.0f}"
        macros[f"{family}Means"] = f"{row['means']:.2f}"
        if family == "Damped":
            macros["DampedShift"] = predicted_shift(problem, row)
    axes_file = ROOT / "data" / f"axes_{problem}.npz"
    if axes_file.exists():
        curvatures = np.load(axes_file)["curvatures"]
        ratio = float(curvatures.max() / curvatures.min())
        macros["Kappa"] = f"{float(f'{ratio:.2g}'):,.0f}"
    short = load_short_nuts(problem)
    if short is not None:
        macros["ShortNuts"] = f"{short['last']:.3f}"
        macros["ShortNutsPasses"] = f"{short['passes']:,.0f}"
    if plain := best(problem, ("sgnht", "sghmc")):
        macros["PlainOne"] = f"{plain['last']:.3f}"
    rivals = [row for name in SAME if (row := best(problem, (name,)))]
    ours, nuts = rows["Ours"], rows["Nuts"]
    if ours and rivals:
        ratio = ours["last"] / min(row["last"] for row in rivals)
        macros["Ratio"] = f"{ratio:.2f}"
    if ours and nuts:
        reached = first_below(nuts, ours["last"])
        macros["NutsStart"] = first_draws(problem) or "??"
        macros["NutsReaches"] = f"{reached:,.0f}"
    return macros | seconds_per_chain(problem)


def draw_dotplot(
    all_rows: dict[str, dict[str, dict[str, Any] | None]],
    all_short: dict[str, dict[str, float] | None],
    scatters: dict[str, tuple[float, float]],
) -> None:
    """Draw main `figures/race.pdf`: 2-panel end-of-budget dot plot."""
    # Row layout with group header spacing:
    # Group 1 (Tuning-free, warm-up included): y = 0.8, 1.8, 2.8, 3.8
    # Group 2 (Oracle-tuned rivals):           y = 5.4, 6.4, 7.4, 8.4
    row_specs = (
        ("Ours", "ours", figkit.OURS, False, 0.85),
        ("Anchored", "ours + control variates", figkit.OURS, True, 1.85),
        ("NutsShort", "NUTS (15-iter, Hessian)", figkit.INK, True, 2.85),
        ("Nuts", "NUTS (default, 15k to 138k passes)", figkit.INK, False, 3.85),
        ("One", "best scalar (SGHMC / SGNHT)", figkit.RIVAL, False, 5.45),
        ("Damped", "best same-batch (mCCAdL / NOGIN)", figkit.SAME_BATCH, False, 6.45),
        ("Shuffled", "best shuffled (undamped / SMS-UBU)", figkit.EPOCH, False, 7.45),
        ("Control", "SGLD-CV (exact anchor)", figkit.DARK_GREY, False, 8.45),
    )

    figkit.use("jmlr")
    height = 3.45
    fig = plt.figure(figsize=plotstyle.figsize("text", height / 6.0))
    bottom, top = 0.44 / height, 1.0 - 0.50 / height
    left = fig.add_axes((2.24 / 6.0, bottom, 1.76 / 6.0, top - bottom))
    right = fig.add_axes((4.14 / 6.0, bottom, 1.76 / 6.0, top - bottom))

    for ax in (left, right):
        ax.set_ylim(9.05, -0.15)
        ax.set_yticks([])
        ax.set_xscale("log")
        ax.minorticks_off()
        # Faint highlight band behind Tuning-free ours rows
        ax.axhspan(0.35, 2.35, color=figkit.OURS, alpha=0.055, lw=0, zorder=0)
        # Subtle row guides and group divider
        for _, _, _, _, y in row_specs:
            ax.axhline(y, color="#EFEFEF", lw=0.7, zorder=0)
        ax.axhline(4.65, color=figkit.GREY, lw=0.8, ls=":", zorder=1)

    # Group headers and row labels to the left of panel (a)
    inches = fig.dpi_scale_trans
    left.annotate(
        "Tuning-free (warm-up included)",
        (0.02, 0.14),
        xycoords=(inches, "data"),
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 0.8,
        fontweight="bold",
        color=figkit.OURS,
        annotation_clip=False,
    )
    left.annotate(
        "Oracle-tuned rivals (200 passes)",
        (0.02, 4.78),
        xycoords=(inches, "data"),
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 0.8,
        fontweight="bold",
        color=figkit.DARK_GREY,
        annotation_clip=False,
    )
    for key, label, color, _, y in row_specs:
        left.annotate(
            label,
            (0.08, y),
            xycoords=(inches, "data"),
            ha="left",
            va="center",
            fontsize=figkit.SMALL - 0.8,
            fontweight="bold" if key in ("Ours", "Anchored") else "normal",
            color=color if key in ("Ours", "Anchored") else figkit.INK,
            annotation_clip=False,
        )

    # Plot dots + 1-SE horizontal error bars for each dataset
    for key, _, color, is_open, y_base in row_specs:
        for problem, _, marker, dy in DATASET_MARKS:
            if key == "NutsShort":
                row = all_short[problem]
            else:
                row = all_rows[problem][key]
            if row is None:
                continue
            v_val = float(row["last"])
            m_val = float(row["means"])
            se_v_rel, se_m_rel = scatters[problem]
            v_se = v_val * se_v_rel
            m_se = m_val * se_m_rel
            y = y_base + dy
            mfc = "white" if is_open else color
            z = 5 if key in ("Ours", "Anchored") else 4
            for ax, val, se in ((left, v_val, v_se), (right, m_val, m_se)):
                # Clamp error bar lower bound cleanly away from 0 on log scale
                lo = min(se, 0.85 * val)
                ax.errorbar(
                    val,
                    y,
                    xerr=[[lo], [se]],
                    fmt=marker,
                    color=color,
                    mfc=mfc,
                    mec=color,
                    ms=4.4,
                    mew=1.05,
                    elinewidth=0.9,
                    capsize=0,
                    zorder=z,
                )

    # Callout highlighting skewness mean shift of same-batch dampers in panel (b)
    right.annotate(
        "skewness\nmean shift",
        (0.45, 6.50),
        xytext=(0.24, 7.65),
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 1.3,
        color=figkit.SAME_BATCH,
        fontweight="bold",
        arrowprops={
            "arrowstyle": "->",
            "color": figkit.SAME_BATCH,
            "lw": 0.8,
            "shrinkB": 4,
        },
        zorder=6,
    )

    left.set_xlim(0.017, 0.48)
    left.set_xticks([0.02, 0.05, 0.1, 0.2, 0.4])
    figkit.plain_ticks(left.xaxis)
    left.set_xlabel("Variance RMSE")

    right.set_xlim(0.006, 0.72)
    right.set_xticks([0.01, 0.03, 0.1, 0.3])
    figkit.plain_ticks(right.xaxis)
    right.set_xlabel("Mean RMSE [Posterior SDs]")

    figkit.panel(left, "a", "variance accuracy")
    figkit.panel(right, "b", "mean accuracy")

    # Dataset shape legend centered above panels
    handles = [
        lines.Line2D(
            [],
            [],
            color=figkit.DARK_GREY,
            linestyle="none",
            marker=m,
            markerfacecolor=figkit.DARK_GREY,
            markersize=4.6,
            label=label,
        )
        for _, label, m, _ in DATASET_MARKS
    ]
    fig.legend(
        handles=handles,
        loc="upper center",
        bbox_to_anchor=(0.64, 0.995),
        ncols=3,
        frameon=False,
        fontsize=figkit.SMALL - 0.6,
        columnspacing=1.1,
        handletextpad=0.35,
    )
    figkit.save(fig, ROOT / "figures" / "race")


def draw_supp_curves(
    all_rows: dict[str, dict[str, dict[str, Any] | None]],
    all_short: dict[str, dict[str, float] | None],
) -> None:
    """Draw Supplement IV.2 `figures/supp_race_curves.pdf`: full learning curves."""
    figkit.use("jmlr")
    fig, grid = figkit.subplots(
        1,
        3,
        2.80,
        sharex=True,
        sharey=False,
        gridspec_kw={"wspace": 0.13},
    )
    for ax, letter, (problem, _, title) in zip(
        grid, "abc", PANELS, strict=True
    ):
        rows = all_rows[problem]
        for family, row in rows.items():
            if row is None:
                continue
            if family == "Nuts":
                ax.axhline(row["last"], zorder=2, **marks.LAW)
                ax.text(
                    0.92,
                    0.96,
                    f"NUTS default: {row['last']:.3f}\n"
                    f"({row['budgets'][-1]:,.0f} passes)",
                    transform=ax.transAxes,
                    ha="right",
                    va="top",
                    fontsize=figkit.SMALL - 1.1,
                    color=figkit.INK,
                )
            else:
                ax.plot(row["budgets"], row["errors"], **look(family))
        short = all_short[problem]
        if short is not None:
            pt = (short["passes"], short["last"])
            ax.plot(*pt, zorder=6, **marks.points("nuts", 5.2))
            ax.annotate(
                "NUTS\n(short)",
                pt,
                xytext=(-6, 10),
                textcoords="offset points",
                ha="center",
                va="bottom",
                fontsize=figkit.SMALL - 1.2,
            )
        figkit.panel(ax, letter, title)

    for ax in grid:
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.set_xlim(10, 620)
        ax.set_xticks([10, 30, 100, 300])
        ax.minorticks_off()
        figkit.plain_ticks(ax.xaxis)
    for ax in grid[:2]:
        ax.set_ylim(0.018, 6.0)
        ax.set_yticks([0.03, 0.1, 0.3, 1, 3])
        figkit.plain_ticks(ax.yaxis)
    grid[1].tick_params(labelleft=False)
    grid[2].set_ylim(0.035, 1.35)
    grid[2].set_yticks([0.05, 0.1, 0.2, 0.5, 1])
    figkit.plain_ticks(grid[2].yaxis)
    grid[1].set_xlabel("Passes through the Data per Chain")
    grid[0].set_ylabel("RMSE of Variance Ratios")

    fig.legend(
        handles=[
            marks.key(text, **look(key)) for key, text in LEGEND_CURVES.items()
        ],
        loc="outside upper center",
        ncols=3,
        fontsize=figkit.SMALL - 0.5,
        frameon=False,
        handlelength=2.1,
        columnspacing=1.1,
        handletextpad=0.45,
        borderaxespad=0.0,
    )
    figkit.save(fig, ROOT / "figures" / "supp_race_curves")


def main() -> None:
    """Draw both figures, write race macros, and write race_table.tex."""
    all_rows: dict[str, dict[str, dict[str, Any] | None]] = {}
    all_short: dict[str, dict[str, float] | None] = {}
    scatters: dict[str, tuple[float, float]] = {}
    macros: dict[str, str] = {}

    for problem, short, _ in PANELS:
        rows = {key: best(problem, names) for key, names in FAMILIES.items()}
        all_rows[problem] = rows
        all_short[problem] = load_short_nuts(problem)
        scatters[problem] = relative_scatters(problem)
        for family, row in rows.items():
            if row is None:
                continue
            automatic = row["member"] in AUTOMATIC
            warning = "" if automatic or row["inside"] else "  NOT INSIDE"
            print(
                f"{problem:16s} {family:10s} {row['member']:9s} "
                f"x{row['multiple']:<7g} {row['last']:.4f} at "
                f"{row['budgets'][-1]:.0f} passes, means {row['means']:.3f}"
                f"{warning}"
            )
        for name, value in panel_macros(problem, rows).items():
            macros[f"Race{short}{name}"] = value

    ratios = [float(v) for k, v in macros.items() if k.endswith("Ratio")]
    macros["RaceRatioLeast"] = limits.at_least(min(ratios), 1)
    macros["RaceRatioMost"] = limits.at_most(max(ratios), 1)
    scatter = max(scatters["housing_student"][0], scatters["doctor"][0])
    macros["RaceScatter"] = f"{100 * scatter:.0f}"

    draw_dotplot(all_rows, all_short, scatters)
    draw_supp_curves(all_rows, all_short)

    text = ["% Written by scripts/race_figure.py. Do not edit."]
    text += [f"\\newcommand{{\\{k}}}{{{v}}}" for k, v in macros.items()]
    (ROOT / "numbers" / "race.tex").write_text("\n".join(text) + "\n")
    singles = {
        f"{problem}/{key}": best(problem, (key,))
        for problem, _, _ in PANELS
        for key, _ in SAMPLERS
    }
    write_table({k: row for k, row in singles.items() if row is not None})


if __name__ == "__main__":
    main()
