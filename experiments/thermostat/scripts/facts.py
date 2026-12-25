"""Numbers that the text quotes and that no figure shows.

Usage: python facts.py

Writes numbers/facts.tex with the cost of the warm-up on large data sets, the
size of the largest gradient in the regression for the doctor visits, the step
that a warm-up without this person chooses, the friction that the noise of the
batches requires on the house prices, and the gradients and steps for the
forest cover with all covariates.
"""

from __future__ import annotations

import pathlib

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt
from rtsampler import core

import labels
import limits
import problems

jax.config.update("jax_enable_x64", True)

ROOT = pathlib.Path(__file__).resolve().parent.parent
BATCH_SIZE = 16
FRICTION = 0.7
SEED_CHAINS = 4
LARGE = 20_000
# Gradients above this multiple of the median count as very large.
MANY = 20


def gradients_at_mode(problem: problems.Problem) -> npt.NDArray[np.float64]:
    """Return the centered scores of all data along the axes, shape (N, D)."""
    mode = jnp.asarray(problems.mode(problem.model))
    every = jnp.arange(problem.model.n_data)
    batch = problem.model.batch(mode, every)
    columns = [batch.mv(jnp.asarray(axis)) for axis in problem.axes.T]
    scores = np.stack([np.asarray(column) for column in columns], 1)
    return np.asarray(scores - scores.mean(0), dtype=np.float64)


def gradient_lengths(
    model: core.Model, position: np.ndarray
) -> npt.NDArray[np.float64]:
    """Return the length of the centered score of every datum, shape (N,)."""
    batch = model.batch(jnp.asarray(position), jnp.arange(model.n_data))
    squares = np.zeros(model.n_data)
    for axis in np.eye(model.dim):
        column = np.asarray(batch.mv(jnp.asarray(axis)))
        squares += (column - column.mean()) ** 2
    return np.sqrt(squares)


def main() -> None:
    """Calculate the numbers and write them as macros."""
    macros: dict[str, str] = {}
    passes = {}
    for name, _ in labels.ROWS:
        path = ROOT / f"data/seeds_{name}_B{BATCH_SIZE}.npz"
        if path.exists():
            size = problems.ALL[name]().model.n_data
            if size >= LARGE:
                passes[name] = np.load(path)["passes"].mean() / SEED_CHAINS
    macros["WarmLargeLeast"] = limits.at_least(min(passes.values()))
    macros["WarmLargeMost"] = limits.at_most(max(passes.values()))
    print("warm-up, passes per chain:", passes)

    doctor = problems.ALL["doctor"]()
    norms = np.sort(np.linalg.norm(gradients_at_mode(doctor), axis=1))[::-1]
    macros["DoctorGradientRatio"] = f"{norms[0] / np.median(norms):.0f}"
    macros["DoctorSecondRatio"] = f"{norms[0] / norms[1]:.1f}"
    steps = np.load(ROOT / f"data/seeds_doctor_B{BATCH_SIZE}.npz")["step_sizes"]
    macros["DoctorStepRatio"] = f"{steps.max() / np.median(steps):.1f}"
    print("doctor:", norms[:3], np.median(norms), np.sort(steps))

    house = problems.ALL["housing_student"]()
    step = np.median(
        np.load(ROOT / f"data/seeds_housing_student_B{BATCH_SIZE}.npz")[
            "step_sizes"
        ]
    )
    noise = gradients_at_mode(house).var(0) / BATCH_SIZE
    ratio = step * noise / 2 / FRICTION
    macros["HouseFrictionLeast"] = limits.at_least(ratio.min())
    macros["HouseFrictionMost"] = f"{round(ratio.max(), -2):,.0f}"
    print("noise friction over the refresh friction:", np.round(ratio, 1))

    model = problems.ALL["covertype_all"]().model
    norms = gradient_lengths(model, problems.mode(model))
    steps = np.load(ROOT / f"data/seeds_covertype_all_B{BATCH_SIZE}.npz")[
        "step_sizes"
    ]
    large = np.sum(norms > MANY * np.median(norms))
    macros["CoverAllMany"] = f"{MANY}"
    macros["CoverAllLarge"] = f"{large}"
    macros["CoverAllStepRatio"] = f"{steps.max() / steps.min():.1f}"
    steps = np.load(ROOT / f"data/seeds_covertype_B{BATCH_SIZE}.npz")[
        "step_sizes"
    ]
    macros["CoverStepRatio"] = f"{steps.max() / steps.min():.2f}"
    print("forest cover, all covariates:", large, macros["CoverAllStepRatio"])

    lines = ["% Written by scripts/facts.py. Do not edit."]
    lines += [f"\\newcommand{{\\{k}}}{{{v}}}" for k, v in macros.items()]
    (ROOT / "numbers/facts.tex").write_text("\n".join(lines) + "\n", "utf-8")
    print("\n".join(lines))


if __name__ == "__main__":
    main()
