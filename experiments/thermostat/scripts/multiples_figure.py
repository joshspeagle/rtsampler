"""Step-size safety margin and diagnostics (Paper 2, Section 5.4).

Highlights two focal posteriors (200D simulated logistic, mean-noise-limited;
Doctor Visits, rare-batch-limited) over seven muted gray context posteriors:
  (a) Worst variance ratio vs multiple of h_auto.
  (b) 2x2 thermometer detection scatter: noise-aligned T_hat against worst
      variance ratio across all runs, with the [0.716, 1.267] variance band
      and T_hat <= 1.767 threshold forming four diagnostic quadrants.
  (c) Average cap exceedance relative to the step-rule bound, clipped to
      [1e-2, 1e6].

Reads data/multiples_*_B16.npz and writes figures/multiples.pdf and
numbers/multiples.tex.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
from matplotlib import figure
import numpy as np

import labels
import limits
import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIMITS = {"ratio": 1.267, "thermometer": 1.767, "excess": 4 / 3}
BAND_LOW = 0.716
RANGES = {
    "ratio": (0.93, 56.0),
    "excess": (6e-3, 4.0e6),
}
CLIPS = {
    "ratio": (0.93, 42.0),
    "excess": (1e-2, 2.5e6),
}
FOCAL = ("binary", "doctor")
SHIFT = 1.07
NAMES = {1.5: "Half", 2.0: "Twice", 3.0: "Thrice"}


def load_runs() -> dict[str, dict[str, np.ndarray]]:
    """Load the runs of all posteriors that are ready."""
    runs = {}
    for name, _ in labels.ROWS:
        path = ROOT / "data" / f"multiples_{name}_B16.npz"
        if not path.exists():
            print(f"{name:16s} missing")
            continue
        with np.load(path) as run:
            is_lost = run["diverged"] > 0
            columns = {
                "ratio": run["ratio"].max(1),
                "thermometer": run["thermometer"],
                "excess": run["excess"],
            }
            runs[name] = {
                key: np.where(is_lost, np.inf, values)
                for key, values in columns.items()
            }
            runs[name]["multiples"] = run["multiples"]
            runs[name]["is_noise"] = np.array(str(run["limit"]) == "noise")
    return runs


def style_of(name: str) -> tuple[str, str, float, str, float, int]:
    """Return (color, ls, lw, marker, ms, zorder) for focal vs context curves."""
    if name == "binary":
        return (figkit.OURS, "-", 2.0, "o", 4.0, 6)
    if name == "doctor":
        return (figkit.DARK_GREY, "--", 1.7, "s", 3.8, 5)
    return ("#BDBDBD", "-", 0.9, "o", 2.6, 2)


def draw_curve(
    ax: axes.Axes, name: str, run: dict[str, np.ndarray], quantity: str
) -> None:
    """Draw one posterior on panel (a) or panel (c)."""
    color, ls, lw, marker, ms, order = style_of(name)
    low, div_y = CLIPS[quantity]
    is_finite = np.isfinite(run[quantity])
    is_outside = run["ratio"] > LIMITS["ratio"]
    x = run["multiples"]
    is_noise = bool(run["is_noise"])
    x = np.where(is_finite, x, x * (SHIFT if is_noise else 1 / SHIFT))
    y = np.where(is_finite, np.maximum(run[quantity], low), div_y)
    is_low = is_finite & (y == low)
    alpha = 1.0 if name in FOCAL else 0.72
    ax.plot(
        x[is_finite],
        y[is_finite],
        color=color,
        ls=ls,
        lw=lw,
        alpha=alpha,
        zorder=order,
    )
    for chosen, look in (
        (is_finite & ~is_low & ~is_outside, {"marker": marker, "mfc": "white"}),
        (is_finite & ~is_low & is_outside, {"marker": marker, "mfc": color}),
        (is_low, {"marker": "v", "mfc": "white"}),
    ):
        if chosen.any():
            ax.plot(
                x[chosen],
                y[chosen],
                color=color,
                ls="none",
                ms=ms,
                alpha=alpha,
                zorder=order + 1,
                **look,
            )
    if (~is_finite).any():
        div_color = color if name in FOCAL else "#666666"
        ax.plot(
            x[~is_finite],
            y[~is_finite],
            color=div_color,
            ls="none",
            marker="x",
            ms=max(ms, 3.6),
            mew=1.25,
            alpha=0.95,
            zorder=order + 2,
        )


def draw_curve_panel(
    ax: axes.Axes, quantity: str, runs: dict[str, dict[str, np.ndarray]]
) -> None:
    """Draw panel (a) or (c) against multiple of the automatic step."""
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.set_xlim(0.44, 9.2)
    ax.set_ylim(RANGES[quantity])
    ax.set_xticks([0.5, 1, 2, 4, 8])
    ax.minorticks_off()
    figkit.plain_ticks(ax.xaxis)
    ax.axvline(1.0, color=figkit.LIGHT, lw=1.0, zorder=0)
    ax.axhline(LIMITS[quantity], zorder=2, **marks.LAW)
    # Draw context first, focal curves on top
    for name, run in runs.items():
        if name not in FOCAL:
            draw_curve(ax, name, run, quantity)
    for name in FOCAL:
        if name in runs:
            draw_curve(ax, name, runs[name], quantity)


def draw_detection_scatter(
    ax: axes.Axes, runs: dict[str, dict[str, np.ndarray]]
) -> None:
    """Draw panel (b): 2x2 detection quadrant scatter of T_hat vs worst ratio."""
    ax.set_xscale("log")
    ax.set_yscale("log")
    x_lo, x_hi = 0.56, 52.0
    y_lo, y_hi = 0.65, 52.0
    ax.set_xlim(x_lo, x_hi)
    ax.set_ylim(y_lo, y_hi)

    # Shaded safe box: [0.716, 1.267] x [0.716, 1.767]
    ax.fill_between(
        [BAND_LOW, LIMITS["ratio"]],
        [BAND_LOW, BAND_LOW],
        [LIMITS["thermometer"], LIMITS["thermometer"]],
        color=figkit.OURS,
        alpha=0.08,
        lw=0,
        zorder=0,
    )
    # Threshold lines
    ax.axvline(BAND_LOW, color=figkit.LIGHT, lw=0.8, ls=":", zorder=1)
    ax.axvline(LIMITS["ratio"], zorder=2, **marks.LAW)
    ax.axhline(LIMITS["thermometer"], zorder=2, **marks.LAW)
    # 1:1 guide line
    ax.plot([0.85, 36.0], [0.85, 36.0], color=figkit.LIGHT, lw=0.8, ls=":", zorder=1)

    # Scatter points: context first, focal on top
    order_names = [n for n in runs if n not in FOCAL] + [
        n for n in FOCAL if n in runs
    ]
    for name in order_names:
        run = runs[name]
        color, _, _, marker, ms, order = style_of(name)
        alpha = 1.0 if name in FOCAL else 0.72
        ratio = run["ratio"]
        therm = run["thermometer"]
        is_fin = np.isfinite(ratio) & np.isfinite(therm)
        is_out = ratio > LIMITS["ratio"]
        for mask, mfc in ((is_fin & ~is_out, "white"), (is_fin & is_out, color)):
            if mask.any():
                ax.plot(
                    ratio[mask],
                    therm[mask],
                    color=color,
                    ls="none",
                    marker=marker,
                    mfc=mfc,
                    ms=ms,
                    alpha=alpha,
                    zorder=order + 1,
                )
        if (~is_fin).any():
            # Pin diverged runs cleanly inside top-right corner in readable gray
            n_div = int((~is_fin).sum())
            jitter = np.linspace(0.68, 0.88, n_div)
            div_color = color if name in FOCAL else "#666666"
            ax.plot(
                x_hi * jitter,
                np.full(n_div, y_hi * 0.85),
                color=div_color,
                ls="none",
                marker="x",
                ms=max(ms, 3.6),
                mew=1.25,
                alpha=0.95,
                zorder=order + 2,
            )

    # Concise quadrant labels (safe fits strictly inside [0.716, 1.267])
    ax.text(
        0.94,
        1.67,
        "safe",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 2.6,
        color=figkit.OURS,
    )
    ax.annotate(
        "0 false alarms",
        (0.95, 22.0),
        xytext=(1.75, 22.0),
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 1.5,
        color=figkit.GREY,
        arrowprops={
            "arrowstyle": "->",
            "color": figkit.GREY,
            "lw": 0.7,
            "shrinkB": 2,
        },
    )
    ax.text(
        34.0,
        2.4,
        "caught",
        ha="right",
        va="bottom",
        fontsize=figkit.SMALL - 1.5,
        color=figkit.DARK_GREY,
        fontweight="bold",
    )
    ax.text(
        34.0,
        0.76,
        r"missed by $\hat{T}$",
        ha="right",
        va="bottom",
        fontsize=figkit.SMALL - 1.6,
        color=figkit.GREY,
    )

    ax.set_xticks([1, 2, 5, 10, 20])
    ax.set_yticks([1, 2, 5, 10, 20])
    ax.minorticks_off()
    figkit.plain_ticks(ax.xaxis)
    figkit.plain_ticks(ax.yaxis)
    ax.set_xlabel("Worst Variance Ratio")
    ax.set_ylabel(r"Thermometer $\hat{T}$")


def draw_legend(fig: figure.Figure) -> None:
    """Compact 1-row legend above the panels; glyph rules live in caption."""
    entries = [
        marks.key(
            "200D logistic (noise)",
            color=figkit.OURS,
            linestyle="-",
            linewidth=2.0,
            marker="o",
            markerfacecolor="white",
            markersize=4.0,
        ),
        marks.key(
            "Doctor Visits (rare batches)",
            color=figkit.DARK_GREY,
            linestyle="--",
            linewidth=1.7,
            marker="s",
            markerfacecolor="white",
            markersize=3.8,
        ),
        marks.key(
            "7 other posteriors",
            color="#BDBDBD",
            linestyle="-",
            linewidth=1.1,
            marker="o",
            markerfacecolor="white",
            markersize=2.8,
        ),
        marks.key("threshold", **marks.LAW),
    ]
    fig.legend(
        handles=entries,
        loc="outside upper center",
        ncols=4,
        frameon=False,
        fontsize=figkit.SMALL - 0.8,
        handlelength=1.6,
        columnspacing=1.0,
        handletextpad=0.35,
        borderaxespad=0.0,
    )


def check_alarms(runs: dict[str, dict[str, np.ndarray]]) -> dict[str, str]:
    """Print where a variance or an alarm is above its limit, and count."""
    n_outside, n_excess, n_thermometer, n_either, n_false = 0, 0, 0, 0, 0
    for name, run in runs.items():
        above = {key: run[key] > limit for key, limit in LIMITS.items()}
        outside = above["ratio"]
        n_outside += int(outside.sum())
        n_excess += int((outside & above["excess"]).sum())
        n_thermometer += int((outside & above["thermometer"]).sum())
        either = above["excess"] | above["thermometer"]
        n_either += int((outside & either).sum())
        at_one = run["multiples"] == 1.0
        n_false += int((above["excess"] & ~outside & at_one).sum())
        for key, flags in above.items():
            where = ", ".join(f"{m:g}" for m in run["multiples"][flags])
            print(f"{name:16s} {key:12s} above its limit at: {where or '-'}")
    print(
        f"{n_outside} settings with a variance above its limit: excess on in "
        f"{n_excess}, thermometer on in {n_thermometer}, one of them in "
        f"{n_either}; false alarm of the excess at the automatic step on "
        f"{n_false} of {len(runs)} posteriors"
    )
    if n_excess != n_outside:
        raise ValueError("the text says that the excess reports all of them")
    return {
        "Runs": str(sum(len(run["multiples"]) for run in runs.values())),
        "Outside": str(n_outside),
        "OutsideThermometer": str(n_thermometer),
        "FalseExcess": labels.NUMBERS[n_false],
        "Count": labels.NUMBERS[len(runs)],
    }


def main() -> None:
    """Draw the figure and write the macros of its numbers."""
    figkit.use("jmlr")
    runs = load_runs()
    fig, panels = figkit.subplots(1, 3, 2.55, gridspec_kw={"wspace": 0.24})

    draw_curve_panel(panels[0], "ratio", runs)
    panels[0].set_yticks([1, 2, 5, 10, 20])
    figkit.plain_ticks(panels[0].yaxis)
    panels[0].set_xlabel(r"Step Multiple $h / h_{\mathrm{auto}}$")
    panels[0].set_ylabel("Worst Variance Ratio")
    figkit.panel(panels[0], "a", "worst variance")

    draw_detection_scatter(panels[1], runs)
    figkit.panel(panels[1], "b", "thermometer detection")

    draw_curve_panel(panels[2], "excess", runs)
    panels[2].set_yticks([1e-2, 1, 1e2, 1e4, 1e6])
    panels[2].set_xlabel(r"Step Multiple $h / h_{\mathrm{auto}}$")
    panels[2].set_ylabel("Exceedance / Bound")
    figkit.panel(panels[2], "c", "cap exceedance")

    draw_legend(fig)
    figkit.save(fig, ROOT / "figures" / "multiples")

    macros = {}
    for multiple, short in NAMES.items():
        values = [
            float(run["ratio"][run["multiples"] == multiple][0])
            for run in runs.values()
        ]
        macros[f"{short}Least"] = limits.at_least(min(values), 2)
        macros[f"{short}Most"] = limits.at_most(max(values), 2)
    macros |= check_alarms(runs)
    text = ["% Written by scripts/multiples_figure.py. Do not edit."]
    text += [
        f"\\newcommand{{\\Multiples{k}}}{{{v}}}" for k, v in macros.items()
    ]
    path = ROOT / "numbers" / "multiples.tex"
    path.write_text("\n".join(text) + "\n")
    print("\n".join(text))


if __name__ == "__main__":
    main()
