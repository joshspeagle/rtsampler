"""Solve for the exact numbers of the figure "order".

Stores the relative errors of the posterior variance of panel (a), the errors
of the four epoch cases of panel (b) and the curve of panel (c). Nothing here
is random. All settings are constants, and no result changes them.
"""

from __future__ import annotations

from collections.abc import Callable
import pathlib
import time
from typing import Any

import numpy as np

import order_exact

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"

# Panel (a). The steps are the automatic step times powers of two. The spacing
# is finer where the cut of the friction begins to act.
POSTERIOR = order_exact.Posterior(successes=20, trials=1000)
VARIANTS = ("full", "none", "one", "halves")
OCTAVES = np.concatenate(
    [np.arange(-4.0, 0.0, 0.25), np.arange(0.0, 2.125, 0.125)]
)
# Smaller steps, which show the limit h -> 0.
SMALL_OCTAVES = np.array([-7.0, -6.0, -5.0])
# Hermite functions serve the steps up to this octave and the grid the steps
# from there on. Both solve the case in the middle.
CHANGE = -1.0
# Beyond the automatic step the law without friction needs too large a box.
LAST_WITHOUT_FRICTION = 0.0
# Octaves at which the solution is repeated with doubled bases.
DOUBLED = (-4.0, 0.0, 2.0)

# Panel (b). Batches of 16 from 32 data, so an epoch has two steps. The error
# of a batch mean has the variance one.
EPOCH_SUCCESSES = 8
EPOCH_TRIALS = 32
EPOCH_NOISE = 1.0
EPOCH_STEPS = 0.4 * 2.0 ** np.arange(-5.0, 0.25, 0.25)

# Panel (c). Lengths m h of an epoch at a small step h.
SHARE_STEP = 0.02
SHARE_LENGTHS = np.geomspace(0.2, 200.0, 121)


def temperature(variant: str, step: float) -> float:
    """Choose the temperature that sets the size of a box.

    Without friction the batches heat the velocity by about the heating
    noise * h / (2 * friction). With friction the law is colder, but rare
    batches give it wide tails.

    Args:
        variant: One of `VARIANTS`.
        step: Step size h.

    Returns:
        A temperature above that of the tails.
    """
    rate, trials = POSTERIOR.rate, POSTERIOR.trials
    noise = trials**2 * rate * (1 - rate) / order_exact.BATCH
    heating = noise * step / (2 * order_exact.FRICTION)
    share = {"full": 0.0, "none": 1.2, "one": 1 / 3, "halves": 1 / 3}
    return 1.0 + share[variant] * heating


def variance_error(
    variant: str, step: float, method: str, **sizes: Any
) -> float:
    """Solve for the relative error of the posterior variance.

    Args:
        variant: One of `VARIANTS`.
        step: Step size h.
        method: "hermite" or "grid".
        **sizes: Sizes of the bases, if they differ from the defaults.

    Returns:
        The variance of the recorded position over the exact one, minus one.
    """
    begin = time.perf_counter()
    solve: Callable[..., tuple[order_exact.Array, order_exact.Array]] = (
        order_exact.hermite_law if method == "hermite" else order_exact.grid_law
    )
    kick = order_exact.kicks(variant, step, POSTERIOR)
    law = solve(POSTERIOR, kick, step, temperature(variant, step), **sizes)
    error = order_exact.moments(*law)[1] / POSTERIOR.moments()[1] - 1
    seconds = time.perf_counter() - begin
    print(
        f"{variant:6s} h = {step:.4e} {method:7s} {error:+.8e} "
        f"{sizes or ''} {seconds:.0f} s",
        flush=True,
    )
    return error


def solve_posterior(automatic: float) -> dict[str, Any]:
    """Solve for all errors of panel (a).

    Args:
        automatic: The automatic step.

    Returns:
        Arrays with one row for each variant and one column for each step, NaN
        where a method was not used. The leading axis of "doubled" holds up to
        two solutions, with one basis doubled each or with both doubled.
    """
    shape = len(VARIANTS), len(OCTAVES)
    hermite, grid = np.full((2, *shape), np.nan)
    doubled = np.full((2, *shape), np.nan)
    small = np.full((len(VARIANTS), len(SMALL_OCTAVES)), np.nan)
    for i, variant in enumerate(VARIANTS):
        for j, octave in enumerate(SMALL_OCTAVES):
            step = automatic * 2.0**octave
            small[i, j] = variance_error(variant, step, "hermite")
        for j, octave in enumerate(OCTAVES):
            if variant == "none" and octave > LAST_WITHOUT_FRICTION:
                continue
            step = automatic * 2.0**octave
            smooth = octave <= CHANGE or variant == "full"
            if smooth:
                hermite[i, j] = variance_error(variant, step, "hermite")
            if octave >= CHANGE and variant != "full":
                grid[i, j] = variance_error(variant, step, "grid")
            if octave not in DOUBLED:
                continue
            if smooth:
                doubled[:, i, j] = (
                    variance_error(variant, step, "hermite", spacing=0.15),
                    variance_error(variant, step, "hermite", modes=80),
                )
            else:
                doubled[0, i, j] = variance_error(
                    variant, step, "grid", spacing=(0.125, 0.05)
                )
    return {
        "variants": VARIANTS,
        "steps": automatic * 2.0**OCTAVES,
        "hermite": hermite,
        "grid": grid,
        "doubled": doubled,
        "small_steps": automatic * 2.0**SMALL_OCTAVES,
        "small": small,
        "expansion": order_exact.expansion(POSTERIOR),
    }


def solve_epochs() -> dict[str, Any]:
    """Solve for the errors of panel (b).

    Returns:
        The steps, and the errors with the axes (independent or shuffled,
        without or with friction, step).
    """
    epochs = np.empty((2, 2, len(EPOCH_STEPS)))
    for index in np.ndindex(epochs.shape):
        shuffled, damped, j = index
        epochs[index] = order_exact.normal_variance(
            float(EPOCH_STEPS[j]),
            "halves" if damped else "none",
            EPOCH_SUCCESSES,
            EPOCH_TRIALS,
            EPOCH_NOISE,
            bool(shuffled),
        )
    return {"epoch_steps": EPOCH_STEPS, "epochs": epochs - 1}


def main() -> None:
    """Solve everything and write data/order_runs.npz."""
    begin = time.perf_counter()
    automatic, limit = order_exact.automatic_step(POSTERIOR)
    mean, variance, skewness = POSTERIOR.moments()
    print(f"automatic step {automatic:.6f}, limited by the {limit}")
    lengths = np.unique(np.round(SHARE_LENGTHS / SHARE_STEP).astype(int))
    np.savez(
        DATA / "order_runs.npz",
        successes=POSTERIOR.successes,
        trials=POSTERIOR.trials,
        automatic=automatic,
        limit=limit,
        mean=mean,
        variance=variance,
        skewness=skewness,
        share_lengths=SHARE_STEP * lengths,
        shares=order_exact.share_left(SHARE_STEP, lengths),
        **solve_epochs(),
        **solve_posterior(automatic),
    )
    print(f"{time.perf_counter() - begin:.0f} s")


if __name__ == "__main__":
    main()
