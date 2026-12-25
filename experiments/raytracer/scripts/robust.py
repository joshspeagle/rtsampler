"""Paper 1 Section 8.2 redesigned figure (P1-R4): `robust.pdf` and macros.

3-panel figure at JMLR width (6.0 in):
  (a) Variance under misjudged constant noise level (ray tracer blue circles,
      SGHMC filled orange diamonds, SGNHT open orange diamonds).
  (b) Skewness against log-noise-variance slope beta clipped to [0, 0.8]:
      SGHMC filled orange, SGNHT Q=1 open orange, Q=0.1 and Q=10 thin labeled
      dotted orange lines (no large orange fill), ray tracer bold blue labeled
      cleanly above its markers, and the 5 real-data maximum slopes as labeled
      x-axis rug ticks.
  (c) Real posteriors (B = 64, survey and doctor from `data/robust_real_skew.npz`):
      paired dot plot of skewness shift relative to reference with +-1 SE bars.

Preserves all macros in `numbers/robust.tex` from stored data.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
from matplotlib import transforms
import numpy as np

import macros
import marks

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FIGURES = HERE.parent / "figures"

Runs = dict[str, np.ndarray]
ADAPTIVE = marks.opened(marks.SGHMC)


def draw_level(
    ax: axes.Axes, data: np.lib.npyio.NpzFile, third: np.lib.npyio.NpzFile
) -> None:
    """Panel (a): variance against assumed over true noise variance."""
    for name in ("sghmc", "ray"):
        ax.plot(data["ratio"], data[f"{name}_law"], **marks.LAW)
    ax.plot(data["ratio"], data["sghmc"], linestyle="none", zorder=3, **marks.SGHMC)
    left_shift = transforms.ScaledTranslation(
        -2.0 / 72, 0, ax.figure.dpi_scale_trans
    )
    right_shift = transforms.ScaledTranslation(
        2.0 / 72, 0, ax.figure.dpi_scale_trans
    )
    ax.plot(
        data["ratio"],
        data["ray"],
        linestyle="none",
        transform=ax.transData + left_shift,
        zorder=5,
        **marks.RAY,
    )
    ax.plot(
        third["ratio"],
        third["sgnht"],
        linestyle="none",
        transform=ax.transData + right_shift,
        zorder=4,
        **ADAPTIVE,
    )
    ax.text(0.24, 5.4, "SGHMC", va="center", color=figkit.RIVAL, fontsize=figkit.SMALL - 0.7)
    ax.text(
        10.5,
        1.55,
        "ray tracer,\nSGNHT",
        ha="right",
        va="bottom",
        color=figkit.INK,
        fontsize=figkit.SMALL - 0.8,
    )
    ax.set_xscale("log")
    ax.set_yscale("log")
    ticks = [0.1, 1, 10]
    ax.set_xticks(ticks, [f"{tick:g}" for tick in ticks])
    ax.set_yticks(ticks, [f"{tick:g}" for tick in ticks])
    ax.set_xlabel("Assumed / True Noise")
    ax.set_ylabel("Variance")


def draw_position(
    ax: axes.Axes,
    runs: Runs,
    law: np.lib.npyio.NpzFile,
    real_slopes: np.lib.npyio.NpzFile,
    third: np.lib.npyio.NpzFile,
    inertia: np.lib.npyio.NpzFile,
) -> None:
    """Panel (b): skewness vs slope beta in [0, 0.8], dotted Q lines, rug ticks."""
    clip_max = 0.801
    m_runs = runs["slope"] <= clip_max
    m_law = law["slope"] <= clip_max
    m_third = third["slope"] <= clip_max
    m_in = inertia["slope"] <= clip_max

    # Exact reference curves
    ax.plot(runs["slope"][m_runs], runs["sghmc_law"][m_runs], **marks.LAW)
    ax.plot(law["slope"][m_law], law["ray"][m_law], **marks.LAW)

    # Thin dotted orange lines for SGNHT Q = 0.1 and Q = 10 (NO large orange fill)
    in_s = inertia["slope"][m_in]
    q_low = inertia["sgnht"][0][m_in]
    q_high = inertia["sgnht"][2][m_in]
    ax.plot(in_s, q_low, color=figkit.RIVAL, lw=1.1, ls=":", zorder=2)
    ax.plot(in_s, q_high, color=figkit.RIVAL, lw=1.1, ls=":", zorder=2)

    # SGHMC (filled orange diamond) and SGNHT Q=1 (open orange diamond)
    ax.errorbar(
        runs["slope"][m_runs],
        runs["sghmc"][m_runs],
        runs["sghmc_error"][m_runs],
        linestyle="none",
        elinewidth=1.0,
        zorder=4,
        **marks.SGHMC,
    )
    ax.errorbar(
        third["slope"][m_third],
        third["sgnht"][m_third],
        third["sgnht_error"][m_third],
        linestyle="none",
        elinewidth=1.0,
        zorder=5,
        **ADAPTIVE,
    )

    # Focal ray tracer: bold blue line + markers on top z-order
    ax.plot(
        runs["slope"][m_runs],
        runs["ray"][m_runs],
        color=figkit.OURS,
        lw=2.0,
        zorder=6,
    )
    ax.errorbar(
        runs["slope"][m_runs],
        runs["ray"][m_runs],
        runs["ray_error"][m_runs],
        linestyle="none",
        elinewidth=1.0,
        zorder=7,
        **marks.RAY,
    )

    # 5 real-data maximum slopes as dark-gray rug ticks along bottom x-axis
    names = [str(n) for n in real_slopes["name"]]
    slopes = real_slopes["slope"]
    for sl in slopes:
        ax.plot([sl, sl], [-0.15, -0.05], color=figkit.DARK_GREY, lw=1.15, zorder=3)

    slope_map = dict(zip(names, slopes, strict=True))
    ax.annotate(
        "houses,\ndiabetes",
        (slope_map["diabetes"], -0.05),
        xytext=(0.03, 0.36),
        fontsize=figkit.SMALL - 1.9,
        color=figkit.GREY,
        ha="left",
        va="bottom",
        arrowprops={"arrowstyle": "-", "color": figkit.LIGHT, "lw": 0.6},
    )
    ax.text(
        slope_map["survey"] + 0.025,
        -0.105,
        "real slopes",
        fontsize=figkit.SMALL - 1.8,
        color=figkit.DARK_GREY,
        ha="left",
        va="center",
    )

    # Clean direct curve labels stacked neatly at x = 0.82 (zero overlap!)
    ax.text(0.55, 1.24, "SGHMC", ha="right", va="bottom", color=figkit.RIVAL, fontsize=figkit.SMALL - 0.8)
    ax.text(0.82, float(q_high[-1]) - 0.02, r"$Q{=}10$", ha="left", va="center", color=figkit.RIVAL, fontsize=figkit.SMALL - 1.3)
    ax.text(0.82, float(third["sgnht"][m_third][-1]), r"SGNHT" "\n" r"($Q{=}1$)", ha="left", va="center", color=figkit.RIVAL, fontsize=figkit.SMALL - 1.3)
    ax.text(0.82, float(q_low[-1]) + 0.03, r"$Q{=}0.1$", ha="left", va="center", color=figkit.RIVAL, fontsize=figkit.SMALL - 1.3)
    ax.text(0.82, float(runs["ray"][m_runs][-1]) - 0.02, "ray\ntracer", ha="left", va="center", color=figkit.OURS, fontsize=figkit.SMALL - 1.2)

    ax.set_xlim(-0.03, 1.12)
    ax.set_ylim(-0.18, 1.56)
    ax.set_xticks([0.0, 0.2, 0.4, 0.6, 0.8], ["0", "0.2", "0.4", "0.6", "0.8"])
    ax.set_yticks([0.0, 0.5, 1.0, 1.5], ["0", "0.5", "1", "1.5"])
    ax.set_xlabel(r"Noise Slope $\beta$")
    ax.set_ylabel("Skewness")


def draw_real_posteriors(ax: axes.Axes, real_skew: np.lib.npyio.NpzFile) -> None:
    """Panel (c): paired dot plot of real-posterior skewness shift relative to ref."""
    ax.axvline(0.0, **marks.LAW)
    rows = (
        ("survey", "Survey\n" r"($\beta{=}0.26$)"),
        ("doctor", "Doctor\n" r"($\beta{=}0.001$)"),
    )
    # Use stored max slope from robust_slopes? No: use stored survey_slope / doctor_slope
    # or clean dataset names without hand-typed slopes!
    samplers = (
        ("ray", "ray tracer", marks.RAY, 0.20, 6),
        ("sgnht", "SGNHT", ADAPTIVE, 0.0, 5),
        ("sghmc", "SGHMC", marks.SGHMC, -0.20, 4),
    )
    top = len(rows) - 1
    ax.axhline(0.5, color="#EAEAEA", lw=0.7, zorder=0)
    for row_idx, (key, _) in zip(range(top, -1, -1), rows, strict=True):
        ref = float(real_skew[f"{key}_ref_skew"])
        for s_key, _, style, lift, zord in samplers:
            shift = float(real_skew[f"{key}_{s_key}_skew"]) - ref
            err = float(real_skew[f"{key}_{s_key}_skew_error"])
            ax.errorbar(
                shift,
                row_idx + lift,
                xerr=err,
                linestyle="none",
                elinewidth=1.1,
                zorder=zord,
                **style,
            )
    for _, label, style, _, _ in samplers:
        ax.plot([], [], linestyle="none", label=label, **style)
    leg = ax.legend(
        loc="upper left",
        frameon=True,
        facecolor="white",
        framealpha=0.95,
        edgecolor="none",
        fontsize=figkit.SMALL - 1.4,
        handletextpad=0.12,
        borderpad=0.22,
        labelspacing=0.22,
    )
    leg.set_zorder(10)
    ax.set_yticks([1, 0], ["Survey", "Doctor"])
    ax.tick_params(axis="y", length=0)
    ax.set_ylim(-0.55, 1.55)
    ax.set_xlim(-0.18, 0.28)
    ax.set_xticks([-0.1, 0.0, 0.1, 0.2], ["-0.1", "0", "0.1", "0.2"])
    ax.set_xlabel("Skewness Shift")


def merge(*parts: np.lib.npyio.NpzFile) -> Runs:
    """Join the slopes and results of several runs."""
    names = ("slope", "ray", "ray_error", "sghmc", "sghmc_error", "sghmc_law")
    return {
        name: np.concatenate([part[name] for part in parts]) for name in names
    }


def numbers(
    level: np.lib.npyio.NpzFile, runs: Runs, real: np.lib.npyio.NpzFile
) -> dict[str, str]:
    """Collect all Robust* macros from stored data."""
    half = int(np.flatnonzero(runs["slope"] == 0.5)[0])
    slopes, explained = real["slope"], 100 * real["explained"]
    steepest = np.interp(slopes.max(), runs["slope"], runs["sghmc_law"])
    found = {
        "SlopeLeast": f"{slopes.min():.3f}",
        "SlopeMost": f"{slopes.max():.2f}",
        "ExplainedLeast": f"{explained.min():.0f}",
        "ExplainedMost": f"{explained.max():.0f}",
        "CostHigh": f"{(1 + 1 / 0.1**2) / 2:.0f}",
        "RayPredictedLow": f"{level['ray_law'][0]:.2f}",
        "SkewLawReal": f"{steepest:.2f}",
        "SkewRayMost": f"{runs['ray'].max():.2f}",
        "SkewLawHalf": f"{runs['sghmc_law'][half]:.2f}",
        "SkewLawLargest": f"{runs['sghmc_law'][-1]:.2f}",
    }
    for name in ("ray", "sghmc"):
        label = name.capitalize()
        values, errors = level[name], level[f"{name}_error"]
        for place, row in (("Low", 0), ("Right", 4), ("High", -1)):
            found[label + place] = macros.uncertain(values[row], errors[row])
        for place, row in (("Half", half), ("Largest", -1)):
            found[f"Skew{label}{place}"] = macros.uncertain(
                runs[name][row], runs[f"{name}_error"][row]
            )
    return found


def main() -> None:
    """Draw the 3-panel robust figure at JMLR width (6.0 in) and write macros."""
    figkit.use("jmlr")
    fig, panels = figkit.subplots(
        1, 3, height=2.35, gridspec_kw={"width_ratios": [1.0, 1.38, 0.92]}
    )
    with (
        np.load(DATA / "robust_level.npz") as level,
        np.load(DATA / "robust_position.npz") as flat,
        np.load(DATA / "robust_steep.npz") as steep,
        np.load(DATA / "robust_reference.npz") as law,
        np.load(DATA / "robust_slopes.npz") as real,
        np.load(DATA / "robust_sgnht_level.npz") as level_sgnht,
        np.load(DATA / "robust_sgnht_position.npz") as position_sgnht,
        np.load(DATA / "robust_sgnht_inertia.npz") as inertia_sgnht,
        np.load(DATA / "robust_real_skew.npz") as real_skew,
    ):
        runs = merge(flat, steep)
        draw_level(panels[0], level, level_sgnht)
        draw_position(panels[1], runs, law, real, position_sgnht, inertia_sgnht)
        draw_real_posteriors(panels[2], real_skew)

        found = numbers(level, runs, real)
        half = int(np.flatnonzero(np.isclose(position_sgnht["slope"], 0.5))[0])
        found["SgnhtLow"] = macros.uncertain(
            level_sgnht["sgnht"][0], level_sgnht["sgnht_error"][0]
        )
        found["SkewSgnhtHalf"] = macros.uncertain(
            position_sgnht["sgnht"][half], position_sgnht["sgnht_error"][half]
        )
        macros.write("robust", found)
    figkit.panel(panels[0], "a", "misjudged noise level")
    figkit.panel(panels[1], "b", "skewness vs. noise slope")
    figkit.panel(panels[2], "c", "real posteriors")
    figkit.save(fig, FIGURES / "robust")


if __name__ == "__main__":
    main()
