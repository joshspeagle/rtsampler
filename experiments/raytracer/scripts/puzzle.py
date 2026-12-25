"""Tolerated noise of a constant-speed ray tracer and of HMC against step size.

The points are measurements with two published codes (Behroozi commit 0184db2),
and the dashed lines have no fitted parameters. The constant-speed ray tracer
tolerates noise proportional to 1 / h, and HMC only 1 / sqrt(h).
Writes figures/puzzle.pdf and .png at JMLR width (6.0 in) and numbers/puzzle.tex.
"""

from __future__ import annotations

import json
import math
import pathlib

import figkit
import numpy as np
import numpy.typing as npt

import macros
import marks
import published_code

HERE = pathlib.Path(__file__).resolve().parent
STEPS = (0.0075, 0.015, 0.03, 0.06, 0.12)
SAMPLERS = {
    "ray": ("constant speed (ray tracer)", figkit.OURS, "o", 5.2),
    "hmc": ("HMC", figkit.RIVAL, "s", 4.8),
}


def load() -> dict[str, npt.NDArray[np.float64]]:
    """Read the measured points, rows of (step, noise, error) for each code."""
    path = HERE.parent / "data" / "puzzle.json"
    points = json.loads(path.read_text(encoding="utf-8"))["points"]
    result: dict[str, list] = {name: [] for name in SAMPLERS}
    for point in points:
        step = published_code.quarter_step(point["nominal_step"])
        row = (step, point["noise"], point["error"])
        result[point["sampler"]].append(row)
    return {name: np.array(rows) for name, rows in result.items()}


def predict(sampler: str, step: float) -> float:
    """Give the critical noise on the line of a sampler."""
    if sampler == "ray":
        return published_code.ray_critical_noise(step)
    return published_code.hmc_critical_noise(round(math.pi / (2 * step)))


def main() -> None:
    """Draw the figure at JMLR width (6.0 in), write macros, print check."""
    figkit.use("jmlr")
    measured = load()
    fig, ax = figkit.subplots(height=2.55)
    curve = [math.pi / (2 * n) for n in range(11, 251)]
    scores = {}
    for sampler, (_, color, marker, size) in SAMPLERS.items():
        line = [predict(sampler, step) for step in curve]
        ax.plot(
            curve, line, color=figkit.INK, lw=1.0, ls=marks.DASHES, zorder=2
        )
        step, noise, error = measured[sampler].T
        ax.errorbar(
            step, noise, error, fmt=marker, ms=size, color=color, zorder=3
        )
        known = np.array([predict(sampler, h) for h in step])
        scores[sampler] = (noise - known) / error
        for row in zip(step, noise, error, known, scores[sampler]):
            print(sampler, "h %.6f noise %.5f(%.5f) known %.5f z %+.2f" % row)

    ratios = {}
    for index, side in ((0, "left"), (-1, "right")):
        step, high, high_error = measured["ray"][index]
        _, low, low_error = measured["hmc"][index]
        ratio = high / low
        error = ratio * math.hypot(high_error / high, low_error / low)
        ratios[side] = macros.uncertain(ratio, error)
        ax.annotate(
            "",
            (step, high / 1.18),
            (step, low * 1.18),
            arrowprops={"arrowstyle": "<->", "color": figkit.GREY, "lw": 1.0},
        )
        ax.annotate(
            rf"{ratio:.0f}$\times$",
            (step, math.sqrt(high * low)),
            (5 if side == "left" else -5, 0),
            textcoords="offset points",
            ha=side,
            va="center",
            fontsize=figkit.SMALL - 0.5,
        )

    # Slope triangles: ample room around both glyphs (especially HMC 1/2)
    top_ray = 0.032, 1.48 * predict("ray", 0.032)
    marks.slope_triangle(ax, top_ray, 1.85, -1, "1")
    top_hmc = 0.022, 0.72 * predict("hmc", 0.022)
    marks.slope_triangle(ax, top_hmc, 2.2, -0.5, "1/2", corner="left")

    ax.text(
        0.0155,
        4.6,
        "constant speed (ray tracer)",
        color=figkit.OURS,
        fontsize=figkit.SMALL - 0.4,
    )
    ax.text(
        0.0155,
        0.195,
        "HMC",
        color=figkit.RIVAL,
        fontsize=figkit.SMALL - 0.4,
    )
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(0.0058, 0.155)
    ax.set_ylim(0.038, 12.5)
    ax.set_xticks(STEPS, [str(step) for step in STEPS])
    ax.set_xticks([], minor=True)
    ax.set_yticks([0.1, 1, 10], ["0.1", "1", "10"])
    ax.set_xlabel(r"Step Size $h$")
    ax.set_ylabel(r"Tolerated Noise $\sigma_{\mathrm{c}}$")
    figkit.save(fig, HERE.parent / "figures" / "puzzle")

    largest = max(np.abs(score).max() for score in scores.values())
    smallest = {name: rows[0] for name, rows in measured.items()}
    macros.write(
        "puzzle",
        {
            "RaySmallest": macros.uncertain(*smallest["ray"][1:]),
            "HmcSmallest": macros.uncertain(*smallest["hmc"][1:]),
            "RaySmallestKnown": f"{predict('ray', smallest['ray'][0]):.2f}",
            "HmcSmallestKnown": f"{predict('hmc', smallest['hmc'][0]):.4f}",
            "SmallestStep": f"{smallest['ray'][0]:.4f}",
            "RatioSmallest": ratios["left"],
            "RatioLargest": ratios["right"],
            "LargestDeviation": f"{largest:.1f}",
        },
    )


if __name__ == "__main__":
    main()
