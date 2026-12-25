"""Paper 1 Section 5.3: cost per effective sample against noise friction.

The cost counts gradients of single data in units of the variance sigma_1^2 of
the score of one datum. The target is normal, and the slower of x_1 and x_1^2
counts. Partial refresh raises total friction to 1 whenever gamma_n < 1.
Writes figures/price.pdf and .png at JMLR width (6.0 in) and numbers/price.tex.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
import numpy as np
import numpy.typing as npt
from rtsampler import laws

import macros
import marks
import metropolis
import normal_reference

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FIGURES = HERE.parent / "figures"
START, STOP = 0.11, 9.5
RULES = {
    "none": ("no refresh", figkit.GREY),
    "partial": ("partial refresh", figkit.OURS),
}

Array = npt.NDArray[np.float64]


def points() -> dict[str, Array]:
    """Read the simulated costs for both refresh rules."""
    with np.load(DATA / "price.npz") as stored:
        runs = dict(stored)
    with np.load(DATA / "strong_noise_normal.npz") as stored:
        free = dict(stored)
    count = len(free["first"])
    exact, doubt = normal_reference.known_times(DATA)
    rules = [*runs["rule"], *["none"] * count]
    frictions = np.concatenate([runs["friction"], free["noise_friction"]])
    times = np.stack(
        [np.concatenate([runs[n], free[n]]) for n in ("first", "square")], 1
    )
    known = np.concatenate([runs["finite_step"], exact[:, :2]])
    doubts = np.concatenate([0 * runs["finite_step"], doubt[:, :2]])
    result: dict[str, list] = {rule: [] for rule in RULES}
    for index, rule in enumerate(rules):
        if rule not in RULES:
            continue
        worst = int(np.argmax(times[index, :, 0]))
        row = (*times[index, worst], known[index, worst], doubts[index, worst])
        friction = frictions[index]
        result[str(rule)].append([friction, *np.array(row) / (2 * friction)])
    return {rule: np.array(rows) for rule, rows in result.items()}


def compare(costs: dict[str, Array]) -> dict[str, str]:
    """Compare simulated costs with exact predictions and return macros."""
    numbers, largest = {}, 0.0
    for rule, rows in costs.items():
        friction, value, error, known, doubt = rows.T
        score = (value - known) / np.hypot(error, doubt)
        largest = max(largest, np.abs(score).max())
        for row in zip(friction, value, error, known, score):
            print(rule, "gamma_n %.3f %.4f(%.4f) known %.4f z %+.2f" % row)
        weakest = f"{rule.capitalize()}Weakest"
        numbers[weakest] = macros.uncertain(value[0], error[0])
    at_one = costs["none"][costs["none"][:, 0] == 1.0][0]
    numbers["NoneAtOne"] = macros.uncertain(at_one[1], at_one[2])
    numbers["WeakestFriction"] = f"{costs['none'][0, 0]:.3f}"
    return numbers | {"LargestDeviation": f"{largest:.1f}"}


def draw_costs(ax: axes.Axes, costs: dict[str, Array]) -> None:
    """Draw both rules, simulated points, lower bound, and full-gradient ref."""
    fine = np.geomspace(START, 1, 100)
    for rule, (label, color) in RULES.items():
        cost = [laws.sampling_cost(g, rule) for g in fine]
        is_ours = color == figkit.OURS
        ax.plot(
            fine,
            cost,
            color=color,
            lw=2.0 if is_ours else 1.3,
            ls="--",
            zorder=3 if is_ours else 2,
        )
        ax.annotate(
            label,
            (fine[0], cost[0]),
            (-5, 0),
            textcoords="offset points",
            ha="right",
            va="center",
            color=color,
            fontsize=figkit.SMALL - 0.5,
        )
        for friction, value, error in costs[rule][:, :3]:
            style = {**marks.RAY, "color": figkit.OURS}
            if friction < 1:
                style["color"] = color
            ax.errorbar(friction, value, error, zorder=5 if is_ours else 4, **style)
    ax.plot([1, STOP], [1, 1], color=figkit.OURS, lw=2.0, ls="--", zorder=3)
    ax.axhline(1, **{**marks.LAW, "zorder": 2})
    ax.text(0.036, 0.90, "minimax lower bound", va="top", color=figkit.INK, fontsize=figkit.SMALL - 0.6)
    level = metropolis.untested_cost()
    ax.axhline(level, color=figkit.DARK_GREY, lw=0.95, ls=":", zorder=1)
    ax.text(
        STOP,
        1.10 * level,
        f"unadjusted full gradients ({level:.2f} passes)",
        ha="right",
        va="bottom",
        color=figkit.DARK_GREY,
        fontsize=figkit.SMALL - 0.7,
    )


def main() -> None:
    """Draw the figure at JMLR width (6.0 in), write macros, print check."""
    figkit.use("jmlr")
    fig, ax = figkit.subplots(height=2.30)
    costs = points()
    draw_costs(ax, costs)
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(0.033, 10.5)
    ax.set_ylim(0.58, 58)
    ax.set_xticks([0.1, 1, 10], ["0.1", "1", "10"])
    ax.set_yticks([1, 10], ["1", "10"])
    ax.set_xlabel(r"Noise Friction $\gamma_n$")
    ax.set_ylabel(r"Cost per Effective Sample [$\sigma_1^2$]")
    figkit.save(fig, FIGURES / "price")
    macros.write("price", compare(costs))


if __name__ == "__main__":
    main()
