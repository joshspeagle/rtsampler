# SPDX-License-Identifier: MIT
"""Monte Carlo errors of correlated chains, and the verdict on a run.

Draws have the shape (C, T) or (C, T, Q), for C chains, T kept values per chain
and Q quantities, and the functions return one number per quantity. The
arithmetic uses NumPy with 64-bit floats, whatever the precision of the sampler.
"""

from collections.abc import Sequence
import math
from typing import Any, NamedTuple

import jax
import numpy as np
import numpy.typing as npt

FloatArray = npt.NDArray[np.float64]
BoolArray = npt.NDArray[np.bool_]

_BLOCKS_PER_CHAIN = 16
_MIN_TIMES_PER_BLOCK = 20
_MAX_ROWS = 20
_MAX_RHAT = 1.01


class AutocorrelationTime(NamedTuple):
    """Integrated autocorrelation times tau = 1 + 2 (rho_1 + rho_2 + ...).

    An average over T correlated draws is as accurate as an average over
    T / tau independent draws.

    Attributes:
        time: Estimates of tau in kept values, shape () or (Q,). These are steps
            if every step was kept. NaN where `enough` is false.
        error: Their standard errors, same shape.
        enough: Whether the blocks are at least 20 autocorrelation times long,
            same shape. If not, the run is too short to measure tau.
        block_length: Number of kept values in a block.
    """

    time: FloatArray
    error: FloatArray
    enough: BoolArray
    block_length: int


class Summary(NamedTuple):
    """Accuracy of the averages of Q quantities. ``print`` shows it as a table.

    Attributes:
        names: Names of the quantities.
        mean: Averages over all chains and kept values, shape (Q,).
        deviation: Standard deviations of single draws, shape (Q,).
        error: Standard errors of the averages, shape (Q,).
        time: Integrated autocorrelation times in kept values, shape (Q,). Like
            `error`, `size` and `cost` it is NaN where the run is too short to
            measure it.
        time_error: Standard errors of `time`, shape (Q,).
        size: Effective sample sizes over all chains, shape (Q,).
        rhat: Split R-hat, shape (Q,).
        cost: Datum-gradients per effective sample, shape (Q,). NaN if the cost
            of the run was not given.
        diverged: Whether a chain has draws that are not finite, shape (C,).
    """

    names: tuple[str, ...]
    mean: FloatArray
    deviation: FloatArray
    error: FloatArray
    time: FloatArray
    time_error: FloatArray
    size: FloatArray
    rhat: FloatArray
    cost: FloatArray
    diverged: BoolArray

    def __str__(self) -> str:
        columns = {
            "mean": self.mean,
            "sd": self.deviation,
            "error": self.error,
            "tau": self.time,
            "ESS": self.size,
            "R-hat": self.rhat,
            "cost/ES": self.cost,
        }
        order = np.arange(len(self.names))
        if order.size > _MAX_ROWS:  # NaN counts as the smallest size.
            order = np.argsort(np.nan_to_num(self.size))[:_MAX_ROWS]
        width = max(len(self.names[row]) for row in order)
        lines = [" " * width + "".join(f"{name:>11}" for name in columns)]
        for row in order:
            cells = [f"{values[row]:11.4g}" for values in columns.values()]
            lines.append(f"{self.names[row]:<{width}}" + "".join(cells))
        if order.size < len(self.names):
            lines.append(
                f"The {order.size} slowest of {len(self.names)} quantities."
            )
        n_short = int(np.isnan(self.time).sum())
        if self.diverged.any():
            chains = np.flatnonzero(self.diverged).tolist()
            lines.append(f"Chains with draws that are not finite: {chains}.")
        elif n_short:
            lines.append(
                f"Not enough data for tau of {n_short} quantities: the run is "
                f"shorter than {_MIN_TIMES_PER_BLOCK} tau per block."
            )
        return "\n".join(lines)


def _as_draws(draws: npt.ArrayLike, min_steps: int) -> FloatArray:
    """Convert to 64-bit floats and check the shape."""
    array = np.asarray(draws, dtype=np.float64)
    if array.ndim not in (2, 3):
        raise ValueError(
            "draws need the shape (chains, steps) or (chains, steps, "
            f"quantities): {array.shape=}"
        )
    if array.shape[1] < min_steps:
        raise ValueError(
            f"draws need at least {min_steps} steps per chain: {array.shape=}"
        )
    return array


def _block_times(
    array: FloatArray, blocks_per_chain: int
) -> tuple[FloatArray, int]:
    """Estimate tau from blocks of any length, see `autocorrelation_time`.

    Returns:
        The estimates, shape () or (Q,), which are too small if the blocks are
        short, and the length of a block.
    """
    length = array.shape[1] // blocks_per_chain
    used = array[:, array.shape[1] - length * blocks_per_chain :]
    blocks = used.reshape(-1, length, *used.shape[2:])
    # Constant or nonfinite draws give NaN, which counts as too little data.
    with np.errstate(divide="ignore", invalid="ignore"):
        variance = used.var(axis=(0, 1))
        times = length * blocks.mean(1).var(0, ddof=1) / variance
    return np.asarray(times), length


def diverged(draws: npt.ArrayLike) -> BoolArray:
    """Find the chains with draws that are not finite.

    Args:
        draws: Recorded quantities, shape (C, T) or (C, T, Q).

    Returns:
        One flag per chain, shape (C,).
    """
    array = _as_draws(draws, 1)
    return ~np.isfinite(array).all(axis=tuple(range(1, array.ndim)))


def autocorrelation_time(
    draws: npt.ArrayLike, blocks_per_chain: int = _BLOCKS_PER_CHAIN
) -> AutocorrelationTime:
    r"""Estimate integrated autocorrelation times from the means of long blocks.

    The mean of b successive draws has a variance of about tau / b times the
    variance of one draw, once b is much larger than all correlation times.
    With M blocks from all chains, their mean m and the variance s^2 of all
    draws around m,

        tau = b / s^2 * sum_j (mean of block j - m)^2 / (M - 1),

    with the relative standard error (2 / (M - 1))^(1/2). No sum over lags is
    cut off. Series with several time scales, or with oscillating correlations,
    therefore need no special treatment. The deviations are taken from the mean
    of all chains, so chains that sit in different places give a large tau.

    A finite block length changes the expectation by a term
    -(2 / b) (rho_1 + 2 rho_2 + 3 rho_3 + ...). This is at most tau / 40 for
    correlations rho_k = r^k in blocks of 20 tau. It is larger if a slow part
    of the series has a small variance.

    Args:
        draws: Recorded quantities, shape (C, T) or (C, T, Q).
        blocks_per_chain: Number of blocks in each chain. The first steps are
            left out if it does not divide T.

    Returns:
        The estimates, and whether the run is long enough for them.

    Raises:
        ValueError: If the draws have another shape, or if there are fewer than
            two blocks or fewer steps than blocks.
    """
    array = _as_draws(draws, max(blocks_per_chain, 1))
    n_blocks = array.shape[0] * blocks_per_chain
    if n_blocks < 2:
        raise ValueError(f"need at least two blocks: {blocks_per_chain=}")
    time, length = _block_times(array, blocks_per_chain)
    enough = np.asarray(length >= _MIN_TIMES_PER_BLOCK * time)
    time = np.where(enough, time, np.nan)
    error = time * np.sqrt(2 / (n_blocks - 1))
    return AutocorrelationTime(time, error, enough, length)


def effective_size(
    draws: npt.ArrayLike, blocks_per_chain: int = _BLOCKS_PER_CHAIN
) -> FloatArray:
    """Count the independent draws that would give equally accurate averages.

    Args:
        draws: Recorded quantities, shape (C, T) or (C, T, Q).
        blocks_per_chain: As in `autocorrelation_time`.

    Returns:
        C T / tau, shape () or (Q,). NaN if the run is too short to measure
        tau.
    """
    n_draws = np.prod(np.shape(draws)[:2])
    return np.asarray(
        n_draws / autocorrelation_time(draws, blocks_per_chain).time
    )


def split_rhat(draws: npt.ArrayLike) -> FloatArray:
    """Compare the halves of all chains with each other (split R-hat).

    With the variance W inside the 2 C half chains of length n and the variance
    V of their means, the ratio is ((n - 1) / n + V / W)^(1/2). It is close to
    1 if all halves explore the same region.

    Args:
        draws: Recorded quantities, shape (C, T) or (C, T, Q).

    Returns:
        The ratios, shape () or (Q,). NaN for constant or nonfinite draws.
    """
    array = _as_draws(draws, 4)
    half = array.shape[1] // 2
    halves = np.concatenate([array[:, -2 * half : -half], array[:, -half:]])
    with np.errstate(divide="ignore", invalid="ignore"):
        within = halves.var(1, ddof=1).mean(0)
        between = halves.mean(1).var(0, ddof=1)
        return np.asarray(np.sqrt((half - 1) / half + between / within))


def summary(
    draws: npt.ArrayLike,
    cost: float | None = None,
    names: Sequence[str] | None = None,
) -> Summary:
    """Summarize the accuracy of the averages of all quantities.

    Args:
        draws: Recorded quantities, shape (C, T) or (C, T, Q).
        cost: Datum-gradients that all chains used together, warm-up included.
        names: Names of the Q quantities. The default is x[0], x[1], ...

    Returns:
        The numbers. Print them for a table.

    Raises:
        ValueError: If the number of names is not Q.
    """
    array = _as_draws(draws, _BLOCKS_PER_CHAIN)
    array = array.reshape(*array.shape[:2], -1)
    if names is None:
        names = [f"x[{index}]" for index in range(array.shape[2])]
    if len(names) != array.shape[2]:
        raise ValueError(
            f"names must have one entry per quantity: {len(names)=}, "
            f"quantities={array.shape[2]}"
        )
    times = autocorrelation_time(array)
    size = array.shape[0] * array.shape[1] / times.time
    with np.errstate(invalid="ignore"):
        mean = array.mean((0, 1))
        deviation = array.std((0, 1))
    return Summary(
        names=tuple(names),
        mean=mean,
        deviation=deviation,
        error=deviation / np.sqrt(size),
        time=times.time,
        time_error=times.error,
        size=size,
        rhat=split_rhat(array),
        cost=(np.nan if cost is None else cost) / size,
        diverged=diverged(array),
    )


class Finding(NamedTuple):
    """Outcome of one check of a run.

    Attributes:
        name: What was checked.
        value: The measured value and the allowed range, in words.
        passed: Whether the check was passed.
        advice: What to do if it was not, or if the result is not clear.
        is_clear: Whether the result needs no further look. The report says "not
            clear" if a check was passed without this.
    """

    name: str
    value: str
    passed: bool
    advice: str
    is_clear: bool = True


def check_draws(draws: Any) -> list[Finding]:
    """Check whether the chains agree and are long enough.

    Args:
        draws: Recorded quantities, an array with the leading axes (C, T) or a
            pytree of such arrays.

    Returns:
        Three findings: all draws are finite, split R-hat is at most 1.01 for
        every quantity, and the run is long enough to measure every
        autocorrelation time. If fewer than 16 values per chain were kept, the
        last two are not possible, and the finding on the length says so.
        Quantities that never change have a finding of their own. It is not
        clear if others do change, because this can be right, as for an event
        that never happened. The list is empty if there are no quantities.
    """
    leaves = [np.asarray(leaf) for leaf in jax.tree.leaves(draws)]
    if not leaves:
        return []
    flat = [leaf.reshape(*leaf.shape[:2], -1) for leaf in leaves]
    array = np.concatenate(flat, axis=2)
    n_bad = int(diverged(array).sum())
    findings = [
        Finding(
            "finite draws",
            f"{len(array) - n_bad} of {len(array)} chains",
            n_bad == 0,
            "Chains have diverged. Do not use their draws.",
        )
    ]
    varies = (array != array[:1, :1]).any(axis=(0, 1))
    if not varies.all():
        findings.append(
            Finding(
                "constant draws",
                f"{int((~varies).sum())} of {varies.size} quantities",
                bool(varies.any()),
                "Some quantities never change. Leave them out of observe if "
                "this is right. Otherwise the chains do not move.",
                is_clear=not varies.any(),
            )
        )
    if array.shape[1] < _BLOCKS_PER_CHAIN:
        findings.append(
            Finding(
                "effective size",
                f"too short, {array.shape[1]} values per chain",
                False,
                "The run has too few kept values. The checks need about "
                f"{_BLOCKS_PER_CHAIN * _MIN_TIMES_PER_BLOCK} independent ones "
                "per chain. Use more steps (n_steps) or a smaller thin.",
            )
        )
    elif varies.any():
        findings += _check_agreement(array[..., varies])
    return findings


def _check_agreement(draws: npt.ArrayLike) -> list[Finding]:
    """Check split R-hat and the length of a run, see `check_draws`."""
    result = summary(draws)
    largest = float(np.max(result.rhat))
    size = f"{result.size.min():.0f} for the slowest quantity"
    longer = "more steps (n_steps)"
    n_short = int(np.isnan(result.size).sum())
    if n_short:
        size = f"not enough data for {n_short} of {result.size.size} quantities"
        times, length = _block_times(_as_draws(draws, 1), _BLOCKS_PER_CHAIN)
        factors = _MIN_TIMES_PER_BLOCK * times[np.isfinite(times)] / length
        if factors.size:  # The estimates from short blocks are too small.
            factor = math.ceil(factors.max())
            longer = f"at least {factor} times as many steps (n_steps)"
    return [
        Finding(
            "split R-hat",
            f"at most {largest:.4g}, allowed {_MAX_RHAT}",
            largest <= _MAX_RHAT,
            "The chains do not agree with each other. Use more steps "
            "(n_steps). If this does not help, the posterior may have separate "
            "modes.",
        ),
        Finding(
            "effective size",
            size,
            n_short == 0,
            f"The run is too short to measure its accuracy. Use {longer}.",
        ),
    ]


def report(
    title: str, facts: Sequence[tuple[str, str]], findings: Sequence[Finding]
) -> str:
    """Write the verdict on a run in words.

    Args:
        title: First line.
        facts: Names and values that need no judgment.
        findings: Outcomes of the checks.

    Returns:
        One line for each fact and each finding, then either the statement that
        all checks were passed or the advice of those that were not, or whose
        result is not clear.
    """
    lines = [title]
    lines += [f"  {name:<16}{value}" for name, value in facts]
    failed, unclear = [], []
    for finding in findings:
        verdict = "ok"
        if not finding.passed:
            verdict = "FAILED"
            failed.append(f"- {finding.advice}")
        elif not finding.is_clear:
            verdict = "not clear"
            unclear.append(f"- {finding.advice}")
        lines.append(f"  {finding.name:<16}{finding.value:<48}{verdict}")
    if failed:
        lines.append("Do not trust these draws yet.")
    elif unclear:
        lines.append("No check failed, but not all results are clear.")
    else:
        lines.append("All checks were passed.")
    return "\n".join(lines + failed + unclear)
