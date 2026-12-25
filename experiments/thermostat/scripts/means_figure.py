"""Shift of posterior means from skewed gradient errors (Paper 2, Section 7.1).

One panel per posterior (standardized names matching prose). Horizontal: step
size over the median of our automatic steps. Vertical: root mean square error
of posterior means over principal directions, in posterior SDs, at the end of
`race.py`. Dashed O(h^2) theory lines from `skew.py` are styled to match mCCAdL
(long-dash green, filled triangle) and NOGIN (short-dash green, open triangle).

Reads data/race_*.npz and data/skew_*.npz and writes figures/means.pdf and
numbers/means.tex.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
from matplotlib import transforms
import numpy as np

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent
PANELS = (
    ("housing_student", "House", "California Housing (Student-$t$)"),
    ("doctor", "Doctor", "Doctor Visits (Poisson)"),
)
SAMPLERS = ("mccadl", "nogin")
FACTORS = {"mccadl": 0.5, "nogin": 0.25}
BATCH_SIZE = 16


def load_errors(problem: str, sampler: str) -> dict[str, np.ndarray]:
    """Load the last errors of a sampler at all multiples of the step."""
    rows = []
    pattern = f"race_{problem}_{sampler}_x*_B{BATCH_SIZE}.npz"
    for path in (ROOT / "data").glob(pattern):
        with np.load(path) as run:
            rows.append(
                (
                    float(run["multiple"]),
                    float(run["step_size"]),
                    float(run["variances"][-1]),
                    float(run["means"][-1]),
                )
            )
    names = ("multiples", "steps", "variances", "means")
    return dict(zip(names, np.array(sorted(rows)).T, strict=True))


def predicted_shift(
    problem: str, sampler: str, steps: np.ndarray
) -> np.ndarray:
    """Return the root mean square of the predicted shifts, shape (n,)."""
    with np.load(ROOT / "data" / f"skew_{problem}.npz") as stored:
        size = float(np.sqrt(np.mean(stored["shift"] ** 2)))
    return FACTORS[sampler] * steps**2 / BATCH_SIZE**2 * size


def draw_panel(ax: axes.Axes, problem: str) -> dict[str, float]:
    """Draw the errors of the three samplers and color-matched O(h^2) lines."""
    found = {}
    ours = load_errors(problem, "ours")
    unit = float(ours["steps"][0])
    line = np.array([0.4, 5.0])
    theory_styles = {
        "mccadl": {
            "color": figkit.SAME_BATCH,
            "linestyle": (0, (5.5, 2.0)),
            "linewidth": 1.3,
        },
        "nogin": {
            "color": figkit.SAME_BATCH,
            "linestyle": (0, (2.0, 1.8)),
            "linewidth": 1.2,
        },
    }
    for sampler, dodge in (("mccadl", -2.5), ("nogin", 2.5)):
        errors = load_errors(problem, sampler)
        move = transforms.ScaledTranslation(
            dodge / 72, 0, ax.figure.dpi_scale_trans
        )
        ax.plot(
            errors["multiples"],
            errors["means"],
            transform=ax.transData + move,
            zorder=4,
            **marks.points(sampler, 5.5),
        )
        shift = predicted_shift(problem, sampler, line * unit)
        ax.plot(line, shift, zorder=2, **theory_styles[sampler])
        best = int(np.argmin(errors["variances"]))
        at_steps = predicted_shift(problem, sampler, errors["steps"])
        found[sampler] = float(errors["means"][best])
        found[f"{sampler}_predicted"] = float(at_steps[best])
        found[f"{sampler}_multiple"] = float(errors["multiples"][best])
        for column in range(len(at_steps)):
            print(
                f"{problem:16s} {sampler:7s} x{errors['multiples'][column]:<4g}"
                f" measured {errors['means'][column]:.3f}, predicted "
                f"{at_steps[column]:.3f}, variances "
                f"{errors['variances'][column]:.3f}"
            )
    ax.axhline(
        ours["means"][0],
        color=figkit.OURS,
        linestyle=":",
        lw=0.8,
        alpha=0.65,
        zorder=1,
    )
    ax.plot(
        ours["multiples"], ours["means"], zorder=5, **marks.points("ours", 6.0)
    )
    found["ours"] = float(ours["means"][0])
    return found


def main() -> None:
    """Draw the figure and write the macros of its numbers."""
    figkit.use("jmlr")
    fig, panels = figkit.subplots(
        1, 2, 2.2, sharex=True, sharey=True, gridspec_kw={"wspace": 0.06}
    )
    macros = {}
    for ax, letter, (problem, short, title) in zip(
        panels, "ab", PANELS, strict=True
    ):
        for name, value in draw_panel(ax, problem).items():
            key = "".join(part.capitalize() for part in name.split("_"))
            is_multiple = name.endswith("multiple")
            macros[f"{short}{key}"] = f"{value:{'g' if is_multiple else '.2f'}}"
        figkit.panel(ax, letter, title)
        ax.set_xlabel("Step over Our Automatic Step")

    # Clean direct labels in panel (a) with color-matched theory callouts
    first = panels[0]
    first.text(
        1.65,
        0.58,
        "mCCAdL + $O(h^2)$",
        ha="right",
        va="bottom",
        fontsize=figkit.SMALL - 0.8,
        color=figkit.SAME_BATCH,
        fontweight="bold",
    )
    first.text(
        4.55,
        0.118,
        "NOGIN + $O(h^2)$",
        ha="right",
        va="top",
        fontsize=figkit.SMALL - 0.95,
        color=figkit.SAME_BATCH,
    )
    first.text(
        1.22,
        0.042,
        "ours (pre-kick)",
        ha="left",
        va="bottom",
        fontsize=figkit.SMALL - 0.6,
        color=figkit.OURS,
        fontweight="bold",
        bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.82, "pad": 0.4},
        zorder=6,
    )

    first.set_xscale("log")
    first.set_yscale("log")
    first.set_xlim(0.42, 4.8)
    first.set_ylim(0.02, 6.0)
    first.set_ylabel("Mean RMSE [Posterior SDs]")
    for ax in panels:
        ax.set_xticks([0.5, 1, 2, 4])
        ax.set_yticks([0.03, 0.1, 0.3, 1, 3])
        ax.minorticks_off()
        figkit.plain_ticks(ax.xaxis)
        figkit.plain_ticks(ax.yaxis)
    figkit.save(fig, ROOT / "figures" / "means")

    text = ["% Written by scripts/means_figure.py. Do not edit."]
    text += [f"\\newcommand{{\\Means{k}}}{{{v}}}" for k, v in macros.items()]
    (ROOT / "numbers" / "means.tex").write_text("\n".join(text) + "\n")
    print("\n".join(text))


if __name__ == "__main__":
    main()
