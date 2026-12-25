"""Paper 1 Section 4.2: strong noise acts as Langevin friction.

Autocorrelation times of the ray tracer without refresh against the friction
gamma_n = sigma^2 h / 2 supplied by noise, for a Gaussian target and a bimodal
target. Uses open markers + tiny horizontal dodge for the overlapping |x|^2
and x_1^2 points at gamma_n >= 4 so both series remain unmistakable.
Writes figures/strong_noise.pdf and .png at JMLR width (6.0 in) and
numbers/strong_noise.tex.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
from matplotlib import transforms
import numpy as np
import numpy.typing as npt

import langevin_line
import macros
import marks
import normal_reference
import strong_noise_runs

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FIGURES = HERE.parent / "figures"
LABELS = {"first": "$x_1$", "square": "$x_1^2$", "radius": r"$|x|^2$"}
MARKERS = {
    "first": {"fmt": "o", "ms": 4.5, "zorder": 4},
    "square": {"fmt": "s", "ms": 4.3, "mfc": "white", "mew": 1.05, "zorder": 5},
    "radius": {"fmt": "^", "ms": 4.9, "mfc": "white", "mew": 1.05, "zorder": 6},
}
TITLES = {"normal": "Gaussian target", "modes": "target with two modes"}

Array = npt.NDArray[np.float64]


def curves(target: str, frictions: Array) -> dict[str, Array]:
    """Give the times of the Langevin equation for many frictions."""
    if target == "normal":
        square = (1 + frictions**2) / frictions
        return {"first": 2 * frictions, "square": square, "radius": frictions}
    line = langevin_line.Line(strong_noise_runs.modes_potential, 13.0, 80, 300)
    return {
        "first": np.array([line.time(lambda x: x, g) for g in frictions]),
        "square": np.array([line.time(lambda x: x**2, g) for g in frictions]),
    }


def sketch_density(ax: axes.Axes, target: str) -> None:
    """Draw the density of one coordinate into a corner of the panel."""
    grid = np.linspace(-5.5, 5.5, 300)
    energy = (
        grid**2 / 2
        if target == "normal"
        else strong_noise_runs.modes_potential(grid)
    )
    density = np.exp(-energy)
    density /= density.sum()
    inset = ax.inset_axes((0.68, 0.17, 0.27, 0.17))
    inset.fill_between(grid, density, color=figkit.LIGHT, lw=0)
    inset.plot(grid, density, color=figkit.GREY, lw=1.0)
    inset.set_ylim(0, None)
    inset.text(
        0, -0.1 * density.max(), "density of $x_1$", ha="center", va="top"
    )
    figkit.bare(inset)


def known_times(target: str) -> tuple[Array, Array]:
    """Read the known times at the step of the runs, and their errors."""
    if target == "normal":
        return normal_reference.known_times(DATA)
    with np.load(DATA / "strong_noise_modes_reference.npz") as stored:
        return stored["times"], stored["error"]


def compare(target: str, runs: dict[str, Array]) -> dict[str, str]:
    """Compare simulated points with Langevin limit and exact finite-step times."""
    kind = target.capitalize()
    names = list(LABELS)[: 3 if target == "normal" else 2]
    value, error = np.stack([runs[name] for name in names], axis=1).T
    line = runs["known"][:, : len(names)].T
    score = (value - line) / error
    percent = 100 * (value / line - 1)[:2]
    numbers = {
        f"LargestDeviation{kind}": f"{np.abs(score).max():.1f}",
        f"LargestPercent{kind}": macros.at_most(np.abs(percent).max(), 1),
    }
    print(f"{target}: z against the curves\n{score.round(2)}")
    print(f"percent against the curves\n{percent.round(2)}")
    known, doubt = known_times(target)
    score = (value - known.T) / np.hypot(error, doubt.T)
    numbers[f"LargestDeviation{kind}Exact"] = f"{np.abs(score).max():.1f}"
    print(f"z against the known times at this step\n{score.round(2)}")
    if target == "normal":
        for ending, time, scatter in (
            ("", value[2, 0], error[2, 0]),
            ("Exact", known.T[2, 0], doubt.T[2, 0]),
        ):
            excess = 100 * (time / line[2, 0] - 1)
            numbers[f"RadiusPercent{ending}"] = macros.uncertain(
                excess, 100 * scatter / line[2, 0]
            )
    return numbers


def draw(ax: axes.Axes, target: str) -> dict[str, str]:
    """Draw one panel and return its numbers for the text."""
    with np.load(DATA / f"strong_noise_{target}.npz") as stored:
        runs = dict(stored)
    fine = np.geomspace(0.095, 10.5, 41)
    left_shift = transforms.ScaledTranslation(-2.0 / 72, 0, ax.figure.dpi_scale_trans)
    right_shift = transforms.ScaledTranslation(2.0 / 72, 0, ax.figure.dpi_scale_trans)

    for name, line in curves(target, fine).items():
        ax.plot(fine, line, color=figkit.INK, lw=1.0, ls=marks.DASHES, zorder=2)
        if target == "normal" and name == "radius":
            ax.annotate(
                LABELS[name],
                (0.24, 0.24),
                (5, -8),
                textcoords="offset points",
                ha="left",
                va="top",
            )
        else:
            ax.annotate(
                LABELS[name],
                (fine[0], line[0]),
                (-4, 0),
                textcoords="offset points",
                ha="right",
                va="center",
            )
        value, error = runs[name].T
        friction = runs["noise_friction"]
        if target == "normal" and name in ("square", "radius"):
            # Separate overlapping x_1^2 and |x|^2 cleanly for gamma_n >= 4
            low = friction < 3.5
            high = ~low
            ax.errorbar(
                friction[low], value[low], error[low], color=figkit.OURS, **MARKERS[name]
            )
            shift = left_shift if name == "square" else right_shift
            ax.errorbar(
                friction[high],
                value[high],
                error[high],
                color=figkit.OURS,
                transform=ax.transData + shift,
                **MARKERS[name],
            )
        else:
            ax.errorbar(
                friction, value, error, color=figkit.OURS, **MARKERS[name]
            )
    sketch_density(ax, target)
    if target == "normal":
        ax.axvline(1, color=figkit.LIGHT, lw=1.2, zorder=0)
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(0.04, 12)
    ax.set_ylim(0.06, 300)
    ax.set_xticks([0.1, 1, 10], ["0.1", "1", "10"])
    ax.set_xlabel(r"Noise Friction $\gamma_n$")
    return compare(target, runs)


def main() -> None:
    """Draw the figure at JMLR width (6.0 in) and write macros."""
    figkit.use("jmlr")
    fig, panels = figkit.subplots(1, 2, height=2.60, sharey=True)
    numbers: dict[str, str] = {}
    for ax, letter, (target, title) in zip(panels, "ab", TITLES.items()):
        numbers |= draw(ax, target)
        figkit.panel(ax, letter, title)
    panels[0].set_ylabel(r"Autocorrelation Time $\tau$")
    panels[0].set_yticks([0.1, 1, 10, 100], ["0.1", "1", "10", "100"])
    figkit.save(fig, FIGURES / "strong_noise")
    macros.write("strong_noise", numbers)


if __name__ == "__main__":
    main()
