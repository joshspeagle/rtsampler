"""Paper 1 Section 3.3: weak noise raises the temperature by a known amount.

(a) Shifts of 20 expectations on four targets against the zero-parameter
    prediction eta * Cov(f, L), with a zoomed inset unclumping the 12
    coordinate-level expectations (x_1, x_1^2, cos x_1) near (0, 0).
(b) Excess variance of four samplers on a normal target against step size h,
    trimmed tightly past h = 0.45 with clean non-clipped direct labels.
Writes figures/weak_noise.pdf and .png at JMLR width (6.0 in) and
numbers/weak_noise.tex.
"""

from __future__ import annotations

import math
import pathlib

import figkit
from matplotlib import axes
from matplotlib import patches
import numpy as np
import numpy.typing as npt
from rtsampler import laws

import limit_chain
import macros
import marks

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FIGURES = HERE.parent / "figures"
TARGETS = {
    "normal": ("Gaussian", "o"),
    "modes": ("two modes", "s"),
    "crescent": ("ridge", "D"),
    "logistic": ("logistic", "^"),
}
SAMPLERS = {
    "hmc": ("HMC", marks.HMC),
    "sghmc": ("SGHMC\n(uncal.)", marks.SGHMC),
    "langevin": ("Langevin", marks.LANGEVIN),
    "ray": ("ray tracer", marks.RAY),
}

Array = npt.NDArray[np.float64]


def read(name: str) -> dict[str, Array]:
    """Read all arrays of a stored file."""
    with np.load(DATA / f"{name}.npz") as stored:
        return dict(stored)


def excess(sampler: str, length: int, noise: float, friction: float) -> float:
    """Give the exact excess variance caused by the noise."""
    step = math.pi / (2 * length)
    variance = {
        "ray": lambda s: limit_chain.trajectory_variance(step, length, s),
        "hmc": lambda s: laws.hmc_variance(step, length, s),
        "langevin": lambda s: laws.sgld_variance(step, s),
        "sghmc": lambda s: laws.sghmc_variance(
            step, friction, s, 2 * friction * step
        ),
    }[sampler]
    return float(variance(noise) - variance(0.0))


def draw_shifts(ax: axes.Axes) -> dict[str, str]:
    """Draw panel (a) with zoomed inset unclumping points near (0, 0)."""
    files = [read(f"weak_noise_shift_{name}") for name in TARGETS]
    shift, error, known, doubt = (
        np.concatenate([file[key] for file in files])
        for key in ("shift", "error", "known", "known_error")
    )
    ends = np.array([-5.0, 5.0])
    ax.plot(ends, ends, color=figkit.INK, lw=1.0, ls=marks.DASHES, zorder=1)
    for file, (label, marker) in zip(files, TARGETS.values(), strict=True):
        ax.errorbar(
            100 * file["known"],
            100 * file["shift"],
            100 * file["error"],
            linestyle="none",
            zorder=4,
            **{**marks.RAY, "marker": marker},
        )
        style = {**marks.RAY, "marker": marker}
        ax.plot([], [], linestyle="none", label=label, **style)

    # Dashed box around [-1.1, 1.1] + zoomed inset in clean lower-right corner
    box_lim = 1.15
    ax.add_patch(
        patches.Rectangle(
            (-box_lim, -box_lim),
            2 * box_lim,
            2 * box_lim,
            fill=False,
            edgecolor=figkit.GREY,
            lw=0.8,
            ls=":",
            zorder=2,
        )
    )
    inset = ax.inset_axes((0.55, 0.08, 0.41, 0.41))
    inset.plot([-box_lim, box_lim], [-box_lim, box_lim], **marks.LAW)
    for file, (_, marker) in zip(files, TARGETS.values(), strict=True):
        kx = 100 * file["known"]
        sy = 100 * file["shift"]
        ey = 100 * file["error"]
        mask = (np.abs(kx) <= box_lim) & (np.abs(sy) <= box_lim)
        inset.errorbar(
            kx[mask],
            sy[mask],
            ey[mask],
            linestyle="none",
            elinewidth=0.8,
            zorder=4,
            **{**marks.RAY, "marker": marker, "markersize": 3.4},
        )
    inset.set_xlim(-box_lim, box_lim)
    inset.set_ylim(-box_lim, box_lim)
    inset.set_xticks([-1, 0, 1])
    inset.set_yticks([-1, 0, 1])
    inset.tick_params(labelsize=figkit.SMALL - 2.2, length=2.2, pad=1.5)
    inset.set_title(
        r"$x_1, x_1^2, \cos x_1$",
        fontsize=figkit.SMALL - 1.8,
        pad=2.0,
        color=figkit.DARK_GREY,
    )
    for spine in inset.spines.values():
        spine.set_edgecolor(figkit.GREY)
        spine.set_linewidth(0.75)

    ax.legend(
        loc="upper left",
        frameon=False,
        handletextpad=0.2,
        borderpad=0.1,
        labelspacing=0.28,
        fontsize=figkit.SMALL - 0.8,
    )
    ax.text(2.90, 3.85, "$L$", ha="right", fontsize=figkit.SMALL - 0.5)
    ax.text(
        -4.65,
        -1.35,
        r"$\exp(-|x|^2/D)$",
        ha="left",
        va="top",
        fontsize=figkit.SMALL - 0.9,
    )
    ax.set_xlim(ends)
    ax.set_ylim(ends)
    ax.set_xticks([-4, -2, 0, 2, 4])
    ax.set_yticks([-4, -2, 0, 2, 4])
    ax.set_xlabel("Predicted Shift [% of SD]")
    ax.set_ylabel("Measured Shift [% of SD]")

    score = (shift - known) / np.hypot(error, doubt)
    weight = known / error**2
    slope, slope_error = (
        weight @ shift / (weight @ known),
        (1 / math.sqrt(weight @ known)),
    )
    for file in files:
        rows = zip(file["shift"], file["error"], file["known"])
        for row in rows:
            z = (row[0] - row[2]) / row[1]
            print(file["label"], "%+.5f(%.5f) known %+.5f" % row, f"z {z:+.2f}")
    print(f"slope {slope:.4f}({slope_error:.4f}), chi2 {score @ score:.1f}")
    return {
        "Slope": macros.uncertain(slope, slope_error),
        "LargestShift": f"{100 * np.abs(shift).max():.1f}",
        "TemperatureRise": f"{100 * files[0]['temperature_rise']:.2f}",
        "LargestDeviationShifts": f"{np.abs(score).max():.1f}",
    }


def draw_variances(ax: axes.Axes) -> dict[str, str]:
    """Draw panel (b) trimmed tightly past h = 0.45 with unclipped labels."""
    table = read("weak_noise_variance")
    noise, friction = float(table["sigma"]) ** 2, float(table["friction"])
    # K = 4..36 covers h = pi / (2 K) in [0.0436, 0.3927]; extend gently to h = 0.45
    fine_k = np.linspace(3.5, 36.0, 80)
    fine_h = math.pi / (2.0 * fine_k)
    numbers, largest = {}, 0.0
    label_y_nudge = {"hmc": 4, "sghmc": -7, "langevin": 2, "ray": 0}
    for sampler, (label, style) in SAMPLERS.items():
        # Compute continuous exact line on integer K = 4..36 (h <= 0.393) plus K=3?
        # Keep exact integer K = 4..36 so all discrete laws are exact, ending at h = 0.393!
        k_int = np.arange(4, 37)
        h_int = math.pi / (2.0 * k_int)
        line = [excess(sampler, int(k), noise, friction) for k in k_int]
        ax.plot(
            h_int,
            line,
            color=figkit.INK,
            lw=1.0,
            ls=marks.DASHES,
            zorder=2,
        )
        ax.annotate(
            label,
            (h_int[0], line[0]),
            (5, label_y_nudge[sampler]),
            textcoords="offset points",
            va="center",
            ha="left",
            fontsize=figkit.SMALL - 0.9,
            color=style["color"],
        )
        rows = table["sampler"] == sampler
        step, value, error = (
            table[key][rows] for key in ("step", "excess", "error")
        )
        ax.errorbar(step, value, error, linestyle="none", zorder=4, **style)
        known = np.array(
            [
                excess(sampler, int(k), noise, friction)
                for k in table["length"][rows]
            ]
        )
        score = (value - known) / error
        largest = max(largest, np.abs(score).max())
        for row in zip(step, value, error, known, score):
            print(sampler, "h %.4f %.6f(%.6f) known %.6f z %+.2f" % row)
        numbers[f"{sampler.capitalize()}Smallest"] = macros.uncertain(
            value[0], error[0]
        )

    marks.slope_triangle(ax, (0.115, 0.0105), 1.85, 2, "2")
    marks.slope_triangle(ax, (0.082, 1.15), 1.85, 1, "1", corner="left")
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(0.038, 1.05)
    ax.set_ylim(0.0014, 9.0)
    ax.set_xticks([0.05, 0.1, 0.2, 0.4], ["0.05", "0.1", "0.2", "0.4"])
    ax.set_xticks([], minor=True)
    ax.set_yticks([0.01, 0.1, 1], ["0.01", "0.1", "1"])
    ax.set_xlabel(r"Step Size $h$")
    ax.set_ylabel("Excess Variance")
    return numbers | {"LargestDeviationVariances": f"{largest:.1f}"}


def excess_of_loss() -> dict[str, str]:
    """Compare shift of L on logistic regression with prediction."""
    row = read("weak_noise_shift_logistic")
    ratio, error = row["shift"][0] / row["known"][0], row["error"][0]
    error = error / row["known"][0]
    found = {"Excess": macros.uncertain(100 * (ratio - 1), 100 * error)}
    runs = read("weak_noise_excess")
    for name in ("step", "noise"):
        known = runs[f"{name}_predicted"][0]
        found[f"Ratio{name.capitalize()}"] = macros.uncertain(
            runs[f"{name}_shift"][0] / known, runs[f"{name}_error"][0] / known
        )
    return found


def main() -> None:
    """Draw the figure at JMLR width (6.0 in), write macros, print checks."""
    figkit.use("jmlr")
    fig, (left, right) = figkit.subplots(
        1, 2, height=2.65, gridspec_kw={"width_ratios": [1.05, 1.0]}
    )
    numbers = draw_shifts(left) | draw_variances(right) | excess_of_loss()
    figkit.panel(left, "a", "20 expectations, four targets")
    figkit.panel(right, "b", "one noise, four samplers")
    figkit.save(fig, FIGURES / "weak_noise")
    macros.write("weak_noise", numbers)


if __name__ == "__main__":
    main()
