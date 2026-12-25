"""Bayesian neural network accuracy and Langevin-normalized timing (Paper 2, Section 7.2).

Reads the runs of `network_runs.py` from `data/` and writes:
  1. `figures/network.pdf` (main paper, Section 7.2): 2 accuracy panels only:
     (a) kinetic temperature dumbbell (global vs noise-aligned T_hat), and
     (b) predictive total variation (TV) distance against data passes
         ([10, 10^4]), with thickened dashed green mCCAdL and width-300
         (D = 112,810) endpoints shown at the right edge.
  2. `figures/supp_network_timing.pdf` (Supplement IV.5): Langevin-normalized
     step-time ratio (Algorithm 1 / plain mini-batch Langevin) against
     parameter count D for CPU (8 widths) and RTX 5080 GPU (3 widths), with
     explicit batch-size B line styles and a shared legend.
  3. `numbers/network.tex`: existing macro suite (unchanged keys).
  4. `numbers/network_overhead_table.tex`: exact Langevin-normalized CPU and
     GPU overhead percentages and ratios plus a 3-row LaTeX table macro
     `\\tabnetworkoverhead`.
"""

from __future__ import annotations

import pathlib
from typing import Any

import figkit
from matplotlib import lines
import numpy as np

import marks
import network_numbers

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
SAMPLERS = {
    "ours": "ours",
    "mccadl": "mCCAdL",
    "sgnht": "SGNHT",
    "undamped": "no friction",
}
COLORS = {
    "ours": figkit.OURS,
    "mccadl": figkit.SAME_BATCH,
    "sgnht": figkit.RIVAL,
    "undamped": figkit.GREY,
}
NAVY = "#003B6F"
BATCH_STYLES = {
    16: {
        "color": figkit.HALF_ONE,
        "linestyle": ":",
        "marker": "o",
        "linewidth": 1.6,
        "markersize": 4.2,
    },
    32: {
        "color": figkit.OURS,
        "linestyle": "-",
        "marker": "s",
        "linewidth": 2.1,
        "markersize": 4.5,
    },
    64: {
        "color": NAVY,
        "linestyle": "--",
        "marker": "^",
        "linewidth": 1.7,
        "markersize": 4.6,
    },
}


def note(
    ax: Any, text: str, place: tuple[float, float], **options: Any
) -> None:
    """Write a small label next to a place of the data."""
    offset = options.pop("offset", (0, 0))
    ax.annotate(
        text,
        place,
        xytext=offset,
        textcoords="offset points",
        fontsize=figkit.SMALL - 0.5,
        **options,
    )


def draw_temperatures(
    ax: Any, outcomes: dict[str, network_numbers.Outcome]
) -> None:
    """Draw panel (a): global vs noise-aligned temperature dumbbell."""
    ax.axvline(1.0, zorder=1, **marks.LAW)
    for row, name in enumerate(SAMPLERS):
        outcome, color = outcomes[name], COLORS[name]
        ends = (outcome.average.value, outcome.noisy.value)
        ax.plot(ends, (row, row), color=color, lw=1.4, zorder=2)
        ax.plot(
            ends[0],
            row,
            "o",
            mfc="white",
            mec=color,
            ms=6.0,
            mew=1.2,
            zorder=4,
        )
        ax.plot(ends[1], row, "o", color=color, ms=5.2, zorder=5)
    ax.set_xscale("log")
    ax.set_xlim(0.72, 24.0)
    ax.set_xticks([1, 3, 10], ["1", "3", "10"])
    ax.minorticks_off()
    ax.set_ylim(len(SAMPLERS) - 0.5, -0.5)
    ax.set_yticks(range(len(SAMPLERS)), list(SAMPLERS.values()))
    ax.tick_params(axis="y", length=0)
    ax.set_xlabel("Mean Square Velocity")
    row = list(SAMPLERS).index("sgnht")
    noisy = outcomes["sgnht"].noisy.value
    note(ax, r"noise-aligned $\hat{T}$", (noisy, row), offset=(6, 8), ha="right")
    note(ax, r"global $T$", (1.0, row), offset=(5, -13), ha="left")


def draw_distances(
    ax: Any,
    net100: network_numbers.Network,
    net300: network_numbers.Network,
) -> None:
    """Draw panel (b): TV distance vs passes + width-300 endpoints at right edge."""
    ref100, out100, _ = net100
    ref300, out300, _ = net300

    # Width-100 decay curves
    styles = {
        "sgnht": {"color": COLORS["sgnht"], "ls": "-", "lw": 1.9, "zorder": 3},
        "ours": {"color": COLORS["ours"], "ls": "-", "lw": 2.2, "zorder": 4},
        "mccadl": {
            "color": COLORS["mccadl"],
            "ls": (0, (4.2, 2.0)),
            "lw": 1.8,
            "zorder": 5,
        },
    }
    for name, st in styles.items():
        budgets = out100[name].budgets
        mean = out100[name].distances.mean(0)
        ax.plot(budgets, mean, **st)

    # Direct labels near width-100 curve ends
    for name, (x_lbl, dy, va) in (
        ("sgnht", (1300.0, 5, "bottom")),
        ("mccadl", (1750.0, 8, "bottom")),
        ("ours", (1550.0, -10, "top")),
    ):
        budgets = out100[name].budgets
        mean = out100[name].distances.mean(0)
        y_val = float(np.interp(x_lbl, budgets, mean))
        note(
            ax,
            SAMPLERS[name],
            (x_lbl, y_val),
            offset=(0, dy),
            ha="center",
            va=va,
            color=COLORS[name],
            fontweight="bold" if name == "ours" else "normal",
        )

    # Width-100 HMC leave-one-out reference floor (over curve region only)
    level100 = ref100.distance.value
    ax.plot([10.0, 3800.0], [level100, level100], zorder=2, **marks.LAW)
    note(ax, "full gradients (HMC)", (12.0, level100), offset=(0, 3), ha="left")

    # Right-edge column for width-300 (D = 112,810) endpoints at 1,002 passes
    ax.axvline(4000.0, color=figkit.LIGHT, lw=0.9, ls=":", zorder=1)
    x300 = 10_800.0
    ax.text(
        x300,
        0.076,
        "width 300\n(1,002 passes)",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 1.8,
        color=figkit.DARK_GREY,
    )
    # HMC reference floor tick for width 300
    level300 = ref300.distance.value
    ax.plot([6400.0, 17800.0], [level300, level300], zorder=2, **marks.LAW)

    # Width-300 sampler endpoints (dodged horizontally slightly if close)
    end_specs = (
        ("sgnht", x300, "s", COLORS["sgnht"], COLORS["sgnht"]),
        ("mccadl", x300 * 1.18, "^", COLORS["mccadl"], COLORS["mccadl"]),
        ("ours", x300 * 0.84, "o", COLORS["ours"], COLORS["ours"]),
    )
    for name, xp, marker, color, mfc in end_specs:
        est = network_numbers.over_chains(out300[name].distances[:, -1])
        ax.errorbar(
            xp,
            est.value,
            yerr=est.error,
            fmt=marker,
            color=color,
            mfc=mfc,
            ms=4.8,
            elinewidth=1.0,
            zorder=6,
        )

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(10.0, 29_000.0)
    ax.set_xticks([10, 100, 1000, 10000], ["10", "100", "1,000", ""])
    ax.set_yticks([0.001, 0.01, 0.1], [r"$10^{-3}$", "0.01", "0.1"])
    ax.minorticks_off()
    ax.set_ylim(0.0009, 0.095)
    ax.set_xlabel("Passes through the Data")
    ax.set_ylabel("Predictive TV Distance")


def draw_supp_timing(
    timing: dict[str, np.ndarray], gpu: dict[str, np.ndarray]
) -> None:
    """Draw Supplement IV.5 `figures/supp_network_timing.pdf`: Langevin-normalized."""
    figkit.use("jmlr")
    fig, (left, right) = figkit.subplots(
        1, 2, height=2.55, gridspec_kw={"wspace": 0.18}
    )

    # Panel (a): CPU (4 chains), ours / plain Langevin across all 8 widths
    cpu_ratios = network_numbers.time_ratios(timing)[-1]  # (W, B, 3, 201)
    cpu_dims = timing["dims"]
    for b_idx, batch_size in enumerate(timing["batch_sizes"]):
        st = BATCH_STYLES[int(batch_size)]
        vals = cpu_ratios[:, b_idx, 0, :] / cpu_ratios[:, b_idx, 2, :]
        med = vals[:, 0]
        err = vals[:, 1:].std(axis=1)
        left.errorbar(
            cpu_dims,
            med,
            yerr=err,
            elinewidth=0.9,
            zorder=4 if batch_size == 32 else 3,
            **st,
        )
    left.axhline(1.0, zorder=1, **marks.LAW)
    left.set_xscale("log")
    left.set_xlim(700, 1.8e6)
    left.set_ylim(0.92, 2.90)
    left.set_xticks([1e3, 1e4, 1e5, 1e6])
    left.set_yticks([1.0, 1.5, 2.0, 2.5], ["1.0", "1.5", "2.0", "2.5"])
    left.minorticks_off()
    left.set_xlabel("Parameters $D$")
    left.set_ylabel("Step Time / Plain Langevin")
    figkit.panel(left, "a", "CPU overhead (4 chains)")

    # Panel (b): RTX 5080 GPU (4 chains), ours / plain Langevin across 3 widths
    gpu_ratios = network_numbers.time_ratios(gpu)[-1]  # (3, 3, 3, 201)
    gpu_dims = gpu["dims"]
    for b_idx, batch_size in enumerate(gpu["batch_sizes"]):
        st = BATCH_STYLES[int(batch_size)]
        vals = gpu_ratios[:, b_idx, 0, :] / gpu_ratios[:, b_idx, 2, :]
        med = vals[:, 0]
        err = vals[:, 1:].std(axis=1)
        right.errorbar(
            gpu_dims,
            med,
            yerr=err,
            elinewidth=0.9,
            zorder=4 if batch_size == 32 else 3,
            **st,
        )
    right.axhline(1.0, zorder=1, **marks.LAW)
    right.set_xscale("log")
    right.set_yscale("log")
    right.set_xlim(1.0e4, 2.0e6)
    right.set_ylim(0.90, 22.0)
    right.set_xticks([1e4, 1e5, 1e6])
    right.set_yticks([1, 2, 5, 10, 20], ["1", "2", "5", "10", "20"])
    right.minorticks_off()
    right.set_xlabel("Parameters $D$")
    right.set_ylabel("Step Time / Plain Langevin")
    figkit.panel(right, "b", "RTX 5080 GPU overhead (4 chains)")

    handles = [
        lines.Line2D([], [], label=f"$B = {b}$", **BATCH_STYLES[b])
        for b in (16, 32, 64)
    ] + [marks.key("plain Langevin (= 1)", **marks.LAW)]
    fig.legend(
        handles=handles,
        loc="outside upper center",
        ncols=4,
        frameon=False,
        fontsize=figkit.SMALL - 0.5,
        handlelength=1.9,
        columnspacing=1.1,
        handletextpad=0.4,
        borderaxespad=0.0,
    )
    figkit.save(fig, ROOT / "figures" / "supp_network_timing")


def write_overhead_table(
    timing: dict[str, np.ndarray], gpu: dict[str, np.ndarray]
) -> None:
    """Write exact Langevin-normalized CPU & GPU overhead macros & table."""
    cpu_r = network_numbers.time_ratios(timing)[-1]
    gpu_r = network_numbers.time_ratios(gpu)[-1]
    batch_names = {16: "Sixteen", 32: "ThirtyTwo", 64: "SixtyFour"}
    width_tails = {100: "", 300: "Large", 1000: "Huge"}

    macros: dict[str, str] = {}
    table_rows = []
    for width, tail in width_tails.items():
        ci = list(timing["widths"]).index(width)
        gi = list(gpu["widths"]).index(width)
        dim_str = network_numbers.with_commas(int(timing["dims"][ci]))
        macros[f"Dim{tail}"] = dim_str
        for bi, b in enumerate(timing["batch_sizes"]):
            b_key = batch_names[int(b)]
            c_ours, c_sil, c_lang = cpu_r[ci, bi]
            g_ours, g_sil, g_lang = gpu_r[gi, bi]
            c_fric_pct = network_numbers.from_samples(100 * (c_sil / c_lang - 1))
            c_full_pct = network_numbers.from_samples(100 * (c_ours / c_lang - 1))
            c_ratio = network_numbers.from_samples(c_ours / c_lang)
            g_fric_pct = network_numbers.from_samples(100 * (g_sil / g_lang - 1))
            g_full_pct = network_numbers.from_samples(100 * (g_ours / g_lang - 1))
            g_ratio = network_numbers.from_samples(g_ours / g_lang)
            macros[f"CpuFricPct{b_key}{tail}"] = str(c_fric_pct)
            macros[f"CpuFullPct{b_key}{tail}"] = str(c_full_pct)
            macros[f"CpuRatio{b_key}{tail}"] = str(c_ratio)
            macros[f"GpuFricPct{b_key}{tail}"] = str(g_fric_pct)
            macros[f"GpuFullPct{b_key}{tail}"] = str(g_full_pct)
            macros[f"GpuRatio{b_key}{tail}"] = str(g_ratio)
            if int(b) == 32:
                table_rows.append(
                    (
                        width,
                        dim_str,
                        str(c_full_pct),
                        str(c_ratio),
                        str(g_full_pct),
                        str(g_ratio),
                    )
                )

    lines_out = [
        "% Written by scripts/network.py from network_timing*.npz. Do not edit."
    ]
    for name, val in macros.items():
        if val.startswith("-"):
            val = rf"\ensuremath{{{val}}}"
        lines_out.append(rf"\newcommand{{\NetOverhead{name}}}{{{val}}}")

    lines_out += [
        r"\newcommand{\tabnetworkoverhead}{%",
        r"\begin{tabular}{@{}rrrrrr@{}}",
        r"\toprule",
        r"Width & Parameters $D$ & CPU overhead [\%] & CPU ratio & GPU overhead [\%] & GPU ratio \\",
        r"\midrule",
    ]
    for w, d, cf, cr, gf, gr in table_rows:
        lines_out.append(
            f"{w} & {d} & {cf} & {cr}$\\times$ & {gf} & {gr}$\\times$ \\\\"
        )
    lines_out += [r"\bottomrule", r"\end{tabular}}"]
    out_path = ROOT / "numbers" / "network_overhead_table.tex"
    out_path.write_text("\n".join(lines_out) + "\n", encoding="utf-8")
    print("\n".join(lines_out))


def main() -> None:
    """Read network runs, write macros & tables, and draw main + supp figures."""
    networks = {}
    for width in network_numbers.WIDTHS:
        networks[width] = network_numbers.read_network(width)
        network_numbers.show(width, networks[width])
    with np.load(network_numbers.DATA / "network_timing.npz") as file:
        timing = {key: file[key] for key in file.files}
    with np.load(network_numbers.DATA / "network_timing_gpu.npz") as file:
        gpu = {key: file[key] for key in file.files}

    network_numbers.write_macros(
        networks, timing, ROOT / "numbers" / "network.tex"
    )
    write_overhead_table(timing, gpu)

    # Main Section 7.2 figure: 2 accuracy panels only
    figkit.use("jmlr")
    fig, panels = figkit.subplots(
        1, 2, height=2.35, width_ratios=(1.0, 1.48), gridspec_kw={"wspace": 0.14}
    )
    draw_temperatures(panels[0], networks[100].outcomes)
    draw_distances(panels[1], networks[100], networks[300])
    figkit.panel(panels[0], "a", "kinetic temperature (width 100)")
    figkit.panel(panels[1], "b", "predictive error vs passes")
    figkit.save(fig, ROOT / "figures" / "network")

    # Supplement IV.5 figure: Langevin-normalized CPU & GPU overhead
    draw_supp_timing(timing, gpu)


if __name__ == "__main__":
    main()
