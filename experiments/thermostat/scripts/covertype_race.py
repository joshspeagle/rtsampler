"""Large-N Forest Covertype race (Paper 2, Supplement IV.5) and wall-clock macros.

Reads the 0.2.1 runs in data/covertype_race_*.npz written by
`covertype_race_runs.py` (without touching `numbers/covertype_race.tex`).
Panel (a) plots RMSE of posterior variance ratios against data passes per chain.
Panel (b) plots the same RMSE against single-thread CPU wall-clock seconds per
chain. Off-scale SMS-UBU (3.17 RMSE) is clipped and annotated cleanly so the
competitive region (0.04 to 0.30) fills the vertical span, and NOGIN's 0.50 SD
mean shift is annotated directly on its curve.

Writes figures/supp_covertype_race.pdf, figures/supp_covertype_race.png, and
numbers/wallclock_summary.tex (4-dataset dimensional wall-clock summary across
California Housing, Doctor Visits, Forest Covertype, and Amazon Access).
"""

from __future__ import annotations

import pathlib
from typing import Any

import figkit
from matplotlib import figure
import numpy as np

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
WALLCLOCK = ROOT / "numbers" / "wallclock_summary.tex"

# (key, filename_glob, marks_key, legend_label, linewidth, zorder)
SERIES: tuple[tuple[str, str, str, str, float, int], ...] = (
    ("ours", "covertype_race_ours_x1_B64.npz", "ours", "ours", 2.2, 6),
    (
        "ours_cv",
        "covertype_race_ours_cv_x1_B64.npz",
        "ours_cv",
        "ours, control variates",
        2.0,
        5,
    ),
    ("sgld_cv", "covertype_race_sgld_cv_x*_B64.npz", "sgld_cv", "SGLD-CV", 1.5, 4),
    ("nogin", "covertype_race_nogin_x1_B64.npz", "nogin", "NOGIN", 1.6, 3),
    (
        "sghmc",
        "covertype_race_sghmc_tuned_x*_B64.npz",
        "sghmc",
        "best SGHMC",
        1.6,
        3,
    ),
    ("ubu", "covertype_race_ubu_x*_B64.npz", "ubu", "best SMS-UBU (off scale)", 1.7, 3),
)


def load_best(pattern: str) -> dict[str, np.ndarray]:
    """Load the finite run matching `pattern` with the smallest final RMSE."""
    best_row: dict[str, np.ndarray] | None = None
    best_last = np.inf
    for path in sorted(DATA.glob(pattern)):
        with np.load(path) as stored:
            row = dict(stored)
        if float(row.get("diverged", 0.0)) > 0:
            continue
        last = float(row["variances"][-1])
        if np.isfinite(last) and last < best_last:
            best_last = last
            best_row = row
    if best_row is None:
        raise FileNotFoundError(f"no finite run matches {pattern}")
    return best_row


def style_of(marks_key: str, lw: float, zorder: int) -> dict[str, Any]:
    """Return consistent line styling from `marks.py`."""
    return {**marks.line(marks_key), "linewidth": lw, "zorder": zorder}


def draw_legend(fig: figure.Figure) -> None:
    """Draw a frameless 2-row legend above both panels."""
    handles = [
        marks.key(label, **style_of(mkey, lw, z))
        for _, _, mkey, label, lw, z in SERIES
    ]
    fig.legend(
        handles=handles,
        loc="outside upper center",
        ncols=3,
        frameon=False,
        fontsize=figkit.SMALL - 0.5,
        handlelength=2.0,
        columnspacing=1.1,
        handletextpad=0.45,
        borderaxespad=0.0,
    )


def write_wallclock_summary() -> None:
    """Write 4-dataset wall-clock + final accuracy table directly from `data/`."""
    n_chains_race = 32
    entries = []
    macros: dict[str, str] = {}
    for key, short, label, dim in (
        ("housing_student", "House", "California Housing", 9),
        ("doctor", "Doctor", "Doctor Visits", 10),
        ("amazon", "Access", "Amazon Access", 1170),
    ):
        with np.load(DATA / f"race_{key}_ours_x1_B16.npz") as ours_run:
            ours_s = float(ours_run["seconds"]) / n_chains_race
            ours_var = float(ours_run["variances"][-1])
            ours_mean = float(ours_run["means"][-1])
        with np.load(DATA / f"race_{key}_nuts_x1_B0.npz") as nuts_run:
            nuts_var = float(nuts_run["variances"][-1])
            nuts_mean = float(nuts_run["means"][-1])
        nuts_list = [
            float(np.load(p)["seconds"])
            for p in (DATA / "race_chains").glob(f"{key}_[0-9]*.npz")
        ]
        nuts_s = float(np.mean(nuts_list))
        speedup = nuts_s / ours_s
        short_path = DATA / f"race_{key}_nuts_short.npz"
        short_s = (
            float(np.load(short_path)["seconds"]) / n_chains_race
            if short_path.exists()
            else None
        )
        macros[f"{short}OursSec"] = f"{ours_s:.1f}"
        macros[f"{short}NutsDefSec"] = f"{nuts_s:.1f}"
        macros[f"{short}Speedup"] = f"{speedup:.1f}"
        macros[f"{short}OursVar"] = f"{ours_var:.3f}"
        macros[f"{short}NutsDefVar"] = f"{nuts_var:.3f}"
        macros[f"{short}OursMean"] = f"{ours_mean:.3f}"
        macros[f"{short}NutsDefMean"] = f"{nuts_mean:.3f}"
        entries.append(
            (
                label,
                dim,
                ours_s,
                nuts_s,
                speedup,
                ours_var,
                nuts_var,
                ours_mean,
                nuts_mean,
                short_s,
            )
        )

    # Forest Covertype (0.2.1 runs)
    with np.load(DATA / "covertype_race_ours_x1_B64.npz") as cov_ours_run:
        cov_ours = float(cov_ours_run["wall_seconds_per_chain"][-1])
        cov_ours_var = float(cov_ours_run["variances"][-1])
        cov_ours_mean = float(cov_ours_run["means"][-1])
    with np.load(DATA / "covertype_race_nuts_default.npz") as cov_def_run:
        cov_def = float(cov_def_run["wall_seconds_per_chain"])
        cov_def_var = float(cov_def_run["variances"])
        cov_def_mean = float(cov_def_run["means"])
    cov_sh = float(
        np.load(DATA / "covertype_race_nuts_short.npz")[
            "wall_seconds_per_chain"
        ]
    )
    cov_speedup = cov_def / cov_ours
    macros["CoverOursSec"] = f"{cov_ours:.1f}"
    macros["CoverNutsDefSec"] = f"{cov_def:.1f}"
    macros["CoverNutsShortSec"] = f"{cov_sh:.1f}"
    macros["CoverSpeedup"] = f"{cov_speedup:.1f}"
    macros["CoverOursVar"] = f"{cov_ours_var:.3f}"
    macros["CoverNutsDefVar"] = f"{cov_def_var:.3f}"
    macros["CoverOursMean"] = f"{cov_ours_mean:.3f}"
    macros["CoverNutsDefMean"] = f"{cov_def_mean:.3f}"
    entries.insert(
        2,
        (
            "Forest Covertype",
            11,
            cov_ours,
            cov_def,
            cov_speedup,
            cov_ours_var,
            cov_def_var,
            cov_ours_mean,
            cov_def_mean,
            cov_sh,
        ),
    )

    lines = ["% Written by scripts/covertype_race.py from stored data. Do not edit."]
    lines += [f"\\newcommand{{\\WallClock{k}}}{{{v}}}" for k, v in macros.items()]
    lines += [
        r"\newcommand{\tabwallclock}{%",
        r"{\setlength{\tabcolsep}{4.2pt}%",
        r"\begin{tabular}{@{}lrrrrrrrr@{}}",
        r"\toprule",
        r"& & \multicolumn{3}{c}{Wall-clock [s/chain]} & \multicolumn{2}{c}{Var.\ RMSE} & \multicolumn{2}{c}{Mean RMSE} \\",
        r"\cmidrule(lr){3-5}\cmidrule(lr){6-7}\cmidrule(lr){8-9}",
        r"Posterior & $D$ & Ours & NUTS & Ratio & Ours & NUTS & Ours & NUTS \\",
        r"\midrule",
    ]
    for (
        label,
        dim,
        ours_s,
        nuts_s,
        sp,
        ours_v,
        nuts_v,
        ours_m,
        nuts_m,
        _,
    ) in entries:
        dim_s = f"{dim:,}".replace(",", "{,}")
        lines.append(
            f"{label} & {dim_s} & {ours_s:.1f} & {nuts_s:.1f} & {sp:.1f}$\\times$"
            f" & {ours_v:.3f} & {nuts_v:.3f} & {ours_m:.3f} & {nuts_m:.3f} \\\\"
        )
    lines += [r"\bottomrule", r"\end{tabular}}}"]
    WALLCLOCK.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))


def main() -> None:
    """Draw the cleaned Covertype supplement figure and write wall-clock macros."""
    figkit.use("jmlr")

    runs = {key: load_best(pat) for key, pat, *_ in SERIES}
    with (
        np.load(DATA / "covertype_race_nuts_short.npz") as f_short,
        np.load(DATA / "covertype_race_nuts_default.npz") as f_def,
    ):
        nuts_short = dict(f_short)
        nuts_default = dict(f_def)

    fig, (left, right) = figkit.subplots(
        1, 2, height=2.85, sharey=True, gridspec_kw={"wspace": 0.06}
    )

    for key, _, mkey, _, lw, z in SERIES:
        if key == "ubu":
            continue
        row = runs[key]
        st = style_of(mkey, lw, z)
        left.plot(row["budgets"], row["variances"], **st)
        right.plot(row["wall_seconds_per_chain"], row["variances"], **st)

    # Annotate clipped off-scale SMS-UBU at top of both panels (clear of NUTS label)
    ubu_last = float(runs["ubu"]["variances"][-1])
    ubu_t = float(runs["ubu"]["wall_seconds_per_chain"][-1])
    for ax, x_pos, ha_mode, dx in (
        (left, 28.0, "left", -12),
        (right, ubu_t, "center", 0),
    ):
        ax.annotate(
            f"SMS-UBU: {ubu_last:.2f} (off scale)",
            (x_pos, 0.78),
            xytext=(dx, -11),
            textcoords="offset points",
            ha=ha_mode,
            va="top",
            fontsize=figkit.SMALL - 1.1,
            color=figkit.EPOCH,
            arrowprops={
                "arrowstyle": "->",
                "color": figkit.EPOCH,
                "lw": 1.0,
                "shrinkB": 1,
            },
            zorder=7,
        )

    # Direct NOGIN skewness mean-shift annotation cleanly in lower-right white space
    nogin_row = runs["nogin"]
    nogin_mean = float(nogin_row["means"][-1])
    nogin_p = (float(nogin_row["budgets"][-1]), float(nogin_row["variances"][-1]))
    nogin_t = (
        float(nogin_row["wall_seconds_per_chain"][-1]),
        float(nogin_row["variances"][-1]),
    )
    left.plot(*nogin_p, zorder=7, **marks.points("nogin", 4.8))
    left.annotate(
        f"NOGIN: {nogin_mean:.2f} SD\nmean shift",
        nogin_p,
        xytext=(16, -4),
        textcoords="offset points",
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 1.2,
        color=figkit.SAME_BATCH,
        fontweight="bold",
        arrowprops={
            "arrowstyle": "->",
            "color": figkit.SAME_BATCH,
            "lw": 0.85,
            "shrinkB": 3,
        },
        zorder=8,
    )
    right.plot(*nogin_t, zorder=7, **marks.points("nogin", 4.8))

    # Panel (a): NUTS (short) point + NUTS (default) horizontal reference
    short_p = float(nuts_short["passes"]), float(nuts_short["variances"])
    left.plot(*short_p, zorder=7, **marks.points("nuts", 5.5))
    left.annotate(
        "NUTS\n(short)",
        short_p,
        xytext=(-8, 3),
        textcoords="offset points",
        ha="right",
        va="bottom",
        fontsize=figkit.SMALL - 0.9,
    )
    def_var = float(nuts_default["variances"])
    def_passes = float(nuts_default["passes"])
    left.axhline(def_var, zorder=2, **marks.LAW)
    left.text(
        0.96,
        0.78,
        f"NUTS (default): {def_var:.3f}\n({def_passes:,.0f} passes)",
        transform=left.transAxes,
        ha="right",
        va="top",
        fontsize=figkit.SMALL - 1.1,
        color=figkit.INK,
    )

    # Panel (b): NUTS (short) and NUTS (default) on wall-clock axis
    short_t = (
        float(nuts_short["wall_seconds_per_chain"]),
        float(nuts_short["variances"]),
    )
    def_t = (
        float(nuts_default["wall_seconds_per_chain"]),
        float(nuts_default["variances"]),
    )
    right.plot(*short_t, zorder=7, **marks.points("nuts", 5.5))
    right.annotate(
        "NUTS\n(short)",
        short_t,
        xytext=(6, 7),
        textcoords="offset points",
        ha="left",
        va="bottom",
        fontsize=figkit.SMALL - 0.8,
    )
    right.plot(
        *def_t,
        zorder=7,
        color=figkit.INK,
        linestyle="none",
        marker="P",
        markerfacecolor="white",
        markersize=5.8,
        markeredgewidth=1.2,
    )
    right.annotate(
        "NUTS\n(default)",
        def_t,
        xytext=(0, 8),
        textcoords="offset points",
        ha="center",
        va="bottom",
        fontsize=figkit.SMALL - 0.8,
    )

    for ax in (left, right):
        ax.set_xscale("log")
        ax.set_yscale("log")
        ax.minorticks_off()
    left.set_xlim(6.0, 560.0)
    left.set_xticks([10, 30, 100, 300])
    figkit.plain_ticks(left.xaxis)

    right.set_xlim(2.0, 360.0)
    right.set_xticks([3, 10, 30, 100, 300])
    figkit.plain_ticks(right.xaxis)

    left.set_ylim(0.032, 0.82)
    left.set_yticks([0.05, 0.1, 0.2, 0.5])
    figkit.plain_ticks(left.yaxis)

    left.set_xlabel("Passes through the Data per Chain")
    right.set_xlabel("Wall-Clock Time per Chain [s]")
    left.set_ylabel("RMSE of Variance Ratios")
    figkit.panel(left, "a", "data passes ($N = 581{,}012$, $B = 64$)")
    figkit.panel(right, "b", "single-thread CPU wall-clock time")
    draw_legend(fig)
    figkit.save(fig, ROOT / "figures" / "supp_covertype_race")

    write_wallclock_summary()


if __name__ == "__main__":
    main()
