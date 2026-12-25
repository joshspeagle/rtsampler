"""Runs for the figure `exact_gradients`: four samplers on eight posteriors.

Usage: python exact_gradients_runs.py reference|second|race NAME

* `reference`: means and variances of the parameters from a long run of NUTS,
  for posteriors without exact moments.
* `second`: the same from an independent run of MAMS of about four times the
  effective size. `posteriors.moments` pools both.
* `race`: all four samplers on one posterior.

The metric is the one of Robnik, Cohn-Gordon and Seljak (2025), for variances:
the squared error of the average of (x_i - m_i)^2 over the first n draws of a
chain, divided by the variance of this square, for the worst coordinate i. A
sampler has reached the goal at the first n at which the median over all chains
is below 0.01. Its cost is n times the mean number of gradients per trajectory,
without the warm-up.

NUTS finds its step size and the scale of every coordinate in its own warm-up.
The samplers with constant speed get the scales from a pilot run of NUTS with
four chains, start at its draws, and then find their own step sizes. The ray
tracer without a test takes the step size and the trajectory length of the ray
tracer with a test, so the two differ in nothing but the test.
"""

from __future__ import annotations

import pathlib
import sys
import time
from typing import Any, NamedTuple

import jax
import numpy as np
import rtsampler
from rtsampler import adjusted
from rtsampler import chains
from rtsampler import core
from rtsampler import diagnostics
from rtsampler import raytrace
from rtsampler import steps
from rtsampler import whitening

import posteriors

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

GOAL = 0.01
# Trajectories of the sampler without a test before the first recorded draw.
BURN_IN = 20
SAMPLERS = ("nuts", "mams", "tested", "untested")
# Posteriors with many data or parameters, which get shorter runs.
COSTLY = ("housing", "digits", "survey")
# Trajectories per chain in the second run for the moments.
SECOND = {
    "housing": 10_000,
    "cancer": 25_000,
    "digits": 12_000,
    "schools": 60_000,
    "survey": 10_000,
}
# Chains per sampler, and trajectories per chain in the order of `SAMPLERS`.
SETTINGS = {
    "normal": (128, (4_000, 6_000, 9_000, 6_000)),
    "curved": (32, (7_000, 8_000, 13_000, 13_000)),
    "diabetes": (128, (2_000, 3_000, 2_000, 2_000)),
    "housing": (32, (2_000, 3_000, 2_000, 2_000)),
    "cancer": (32, (4_000, 5_000, 6_000, 4_000)),
    "digits": (32, (4_000, 5_000, 4_000, 3_000)),
    "schools": (128, (3_000, 4_000, 4_000, 4_000)),
    "survey": (32, (5_000, 5_000, 10_000, 4_000)),
}


class Run(NamedTuple):
    """Draws of one sampler and their cost in gradients of all data.

    Attributes:
        draws: Positions, shape (C, T, D), in the original coordinates.
        gradients: Mean number of gradients per trajectory.
        warm_up: Gradients per chain before the first draw, without the pilot.
        step_size: Mean step size over the chains.
        acceptance: Mean acceptance rate.
        seconds: Wall time.
    """

    draws: np.ndarray
    gradients: float
    warm_up: float
    step_size: float
    acceptance: float
    seconds: float


def _single(x: jax.Array) -> jax.Array:
    """Store positions with 32 bits to save memory."""
    return x.astype("float32")


def pilot(
    model: core.Model, key: jax.Array, n_chains: int
) -> tuple[whitening.Coordinates, np.ndarray, float]:
    """Find the scales of all coordinates with a short run of NUTS.

    Args:
        model: The posterior.
        key: Random key.
        n_chains: Number C of starting points for other samplers.

    Returns:
        Coordinates in which the draws of the pilot run have the mean 0 and the
        variance 1, C draws in these coordinates, shape (C, D), and the number
        of gradients per chain. Four chains make 1,000 trajectories after 1,000
        of warm-up.
    """
    found = adjusted.sample_nuts(model, key, n_steps=1000, n_chains=4)
    draws = found.draws.reshape(-1, model.dim)
    center, scale = draws.mean(0), draws.std(0)
    chosen = np.linspace(0, len(draws) - 1, n_chains).round().astype(int)
    starts = (draws[chosen] - center) / scale
    coordinates = whitening.Coordinates(
        jax.numpy.asarray(center), jax.numpy.asarray(scale)
    )
    return coordinates, starts, found.cost / (4 * model.n_data)


def sample(
    sampler: str,
    model: core.Model,
    coordinates: whitening.Coordinates,
    starts: np.ndarray,
    key: jax.Array,
    n_draws: int,
    step_size: float = 0.0,
) -> Run:
    """Run one sampler with its default settings.

    Args:
        sampler: One of `SAMPLERS`.
        model: The posterior.
        coordinates: Scales for the samplers with constant speed.
        starts: Starting points in these coordinates, shape (C, D).
        key: Random key.
        n_draws: Number T of trajectories per chain after the warm-up.
        step_size: Step h of the sampler without a test. The others find it.

    Returns:
        The draws and their cost.
    """
    begin = time.perf_counter()
    n_chains = len(starts)
    if sampler == "nuts":
        result = adjusted.sample_nuts(
            model, key, n_steps=n_draws, n_chains=n_chains, observe=_single
        )
        return _collect(result, model, begin)

    scaled = whitening.transformed(model, coordinates)

    def observe(x: jax.Array) -> jax.Array:
        return _single(coordinates.to_original(x))

    options: dict[str, Any] = {
        "n_steps": n_draws,
        "n_chains": n_chains,
        "start": starts,
        "observe": observe,
    }
    if sampler == "mams":
        result = adjusted.sample_mams(scaled, key, **options)
        return _collect(result, model, begin)
    if sampler == "tested":
        result = raytrace.sample_tested(scaled, key, **options)
        return _collect(result, model, begin)
    _, trace = chains.run_chains(
        steps.trajectory(scaled, test=False),
        jax.numpy.asarray(starts),
        steps.TrajectoryParams(step_size),
        raytrace.quarter_turns(step_size),
        key,
        BURN_IN + n_draws,
        observe=observe,
    )
    n_gradients = trace.cost / (model.n_data * n_chains * (BURN_IN + n_draws))
    return Run(
        draws=trace.draws[:, BURN_IN:],
        gradients=n_gradients,
        warm_up=BURN_IN * n_gradients,
        step_size=step_size,
        acceptance=1.0,
        seconds=time.perf_counter() - begin,
    )


def _collect(result: adjusted.Result, model: core.Model, begin: float) -> Run:
    """Convert the result of a sampler of the package."""
    n_chains = len(result.draws)
    return Run(
        draws=result.draws,
        gradients=result.mean_steps,
        warm_up=result.warm_up_cost / (n_chains * model.n_data),
        step_size=float(result.step_size.mean()),
        acceptance=float(result.acceptance.mean()),
        seconds=time.perf_counter() - begin,
    )


def errors(draws: np.ndarray, moments: posteriors.Moments) -> np.ndarray:
    """Compute the squared error of the worst variance after n draws.

    Args:
        draws: Positions, shape (C, T, D).
        moments: Reference moments.

    Returns:
        The errors for n = 1, ..., T, shape (C, T).
    """
    counts = np.arange(1, draws.shape[1] + 1)[:, None]
    worst = []
    for chain in draws:
        squares = (chain.astype(np.float64) - moments.mean) ** 2
        average = np.cumsum(squares, axis=0) / counts
        relative = (average - moments.variance) ** 2 / moments.spread
        worst.append(relative.max(1))
    return np.stack(worst)


def draws_needed(
    curves: np.ndarray, key: int, n_resamples: int = 1000
) -> tuple[float, np.ndarray]:
    """Find the number of draws at which the median error reaches the goal.

    Args:
        curves: Errors after n draws, shape (C, T).
        key: Seed of the bootstrap over the chains.
        n_resamples: Number of bootstrap samples.

    Returns:
        The number of draws, infinite if the run ends before, and the values of
        all bootstrap samples, shape (n_resamples,).
    """
    n_chains, n_draws = curves.shape
    grid = np.unique(np.geomspace(1, n_draws, 600).round().astype(int))
    curves = curves[:, grid - 1]

    def first(median: np.ndarray) -> float:
        reached = median <= GOAL
        return float(grid[reached.argmax()]) if reached.any() else np.inf

    rng = np.random.default_rng(key)
    chosen = rng.integers(0, n_chains, (n_resamples, n_chains))
    resampled = [first(np.median(curves[rows], axis=0)) for rows in chosen]
    return first(np.median(curves, axis=0)), np.array(resampled)


def reference(name: str) -> dict[str, np.ndarray]:
    """Estimate the moments of one posterior with a long run of NUTS.

    32 chains make 5,000 trajectories after 1,000 of warm-up, or 2,000 if the
    posterior is costly.

    Args:
        name: Name in `posteriors.ALL`.

    Returns:
        The estimates of `summary`, and about 2,000 draws, shape (n, D).
    """
    model = posteriors.ALL[name]().model
    seed = 9100 + list(posteriors.ALL).index(name)
    n_steps = 2_000 if name in COSTLY else 5_000
    found = adjusted.sample_nuts(
        model, jax.random.key(seed), n_steps=n_steps, n_chains=32
    )
    draws = found.draws[:, :: n_steps // 62].reshape(-1, model.dim)
    return summary(found) | {"draws": draws}


def second_reference(name: str) -> dict[str, np.ndarray]:
    """Estimate the moments again with 32 chains of MAMS and new seeds."""
    model = posteriors.ALL[name]().model
    seed = 9200 + list(posteriors.ALL).index(name)
    pilot_key, key = jax.random.split(jax.random.key(seed))
    coordinates, starts, _ = pilot(model, pilot_key, n_chains=32)
    found = adjusted.sample_mams(
        whitening.transformed(model, coordinates),
        key,
        n_steps=SECOND[name],
        n_chains=32,
        start=starts,
        observe=coordinates.to_original,
    )
    return summary(found)


def summary(found: adjusted.Result) -> dict[str, np.ndarray]:
    """Compute the moments of all coordinates and print checks.

    Args:
        found: Result of a long run.

    Returns:
        For every coordinate its mean, its variance, the variance of the square
        (x - m)^2, split R-hat, and the effective sizes of x and of the square,
        and the number of failed trajectories of each chain.
    """
    columns = []
    for draws in np.moveaxis(found.draws, -1, 0):
        mean = draws.mean()
        squares = (draws - mean) ** 2
        columns.append(
            {
                "mean": mean,
                "variance": squares.mean(),
                "spread": squares.var(),
                "rhat": diagnostics.split_rhat(draws),
                "rhat_squares": diagnostics.split_rhat(squares),
                "effective": diagnostics.effective_size(draws, 4),
                "effective_squares": diagnostics.effective_size(squares, 4),
            }
        )
    result = {
        key: np.array([column[key] for column in columns]) for key in columns[0]
    }
    result["failures"] = found.n_failures
    for key in ("rhat", "rhat_squares"):
        print(f"{key}: at most {result[key].max():.4f}")
    for key in ("effective", "effective_squares"):
        print(f"{key}: at least {result[key].min():.0f}")
    print(f"failed trajectories: {found.n_failures.sum()}")
    return result


def assess(
    run: Run, moments: posteriors.Moments, seed: int
) -> dict[str, np.ndarray]:
    """Compute the cost and the errors of one sampler.

    Args:
        run: The draws and their cost.
        moments: Moments of the posterior.
        seed: Seed of the bootstrap over the chains.

    Returns:
        The cost to reach the goal in gradients per chain, its bootstrap
        interval of 95% and all bootstrap values, the settings, the cost of the
        warm-up, gradients per effective draw of the slowest square, and all D
        variances over their reference values with standard errors, which
        include those of the reference. The largest relative error is `bias`,
        and `deviation` is the largest one in units of its standard error.
    """
    n_chains, n_draws, _ = run.draws.shape
    curves = errors(run.draws, moments)
    needed, resampled = draws_needed(curves, seed)
    low, high = np.percentile(resampled, [2.5, 97.5])
    means, times = [], []
    # The squares of all coordinates together would take too much memory.
    for draws, mean in zip(
        np.moveaxis(run.draws, -1, 0), moments.mean, strict=True
    ):
        squares = (draws.astype(np.float64) - mean) ** 2
        means.append(squares.mean(1))
        times.append(diagnostics.autocorrelation_time(squares, 2).time)
    ratio = np.mean(means, axis=1) / moments.variance
    own_error = np.std(means, axis=1, ddof=1) / n_chains**0.5
    error = np.hypot(own_error, moments.error) / moments.variance
    worst = np.abs(ratio - 1).argmax()
    found = {
        "cost": needed * run.gradients,
        "low": low * run.gradients,
        "high": high * run.gradients,
        "draws_needed": needed,
        "n_draws": n_draws,
        "gradients": run.gradients,
        "warm_up": run.warm_up,
        "step_size": run.step_size,
        "acceptance": run.acceptance,
        "last_error": np.median(curves[:, -1]),
        "bias": ratio[worst] - 1,
        "bias_error": error[worst],
        "deviation": np.abs((ratio - 1) / error).max(),
        "per_effective": np.max(times) * run.gradients,
        "seconds": run.seconds,
        "resampled": resampled * run.gradients,
        "ratio": ratio,
        "ratio_error": error,
    }
    return {key: np.asarray(value) for key, value in found.items()}


def race(
    name: str, n_chains: int, lengths: tuple[int, ...], seed: int
) -> dict[str, np.ndarray]:
    """Compare the samplers on one posterior.

    Args:
        name: Name in `posteriors.ALL`.
        n_chains: Number of chains of each sampler.
        lengths: Number of trajectories per chain, in the order of `SAMPLERS`.
        seed: Seed of all runs.

    Returns:
        The cost of the pilot run in gradients per chain, and the results of
        `assess` for each sampler, whose name comes first in the keys.
    """
    model = posteriors.ALL[name]().model
    moments = posteriors.moments(name)
    pilot_key, key = jax.random.split(jax.random.key(seed))
    coordinates, starts, pilot_cost = pilot(model, pilot_key, n_chains)
    result = {"pilot_cost": np.array(pilot_cost)}
    step_size = 0.0
    print(f"{name}: D={model.dim}, pilot {pilot_cost:.0f} gradients per chain")
    for number, (sampler, length) in enumerate(
        zip(SAMPLERS, lengths, strict=True)
    ):
        run = sample(
            sampler,
            model,
            coordinates,
            starts,
            jax.random.fold_in(key, number),
            length,
            step_size,
        )
        step_size = run.step_size
        found = assess(run, moments, seed + number)
        text = (f"{k}={v:.4g}" for k, v in found.items() if v.ndim == 0)
        print(f"  {sampler}:", *text, flush=True)
        result |= {f"{sampler}_{k}": value for k, value in found.items()}
    return result


def main() -> None:
    """Make one run and store it with its settings."""
    part, name = sys.argv[1:]
    begin = time.perf_counter()
    if part == "reference":
        found = reference(name)
    elif part == "second":
        found = second_reference(name)
    else:
        n_chains, lengths = SETTINGS[name]
        seed = 9000 + 10 * list(posteriors.ALL).index(name)
        found = race(name, n_chains, lengths, seed)
        found["n_chains"] = np.array(n_chains)
    seconds = time.perf_counter() - begin
    np.savez(
        DATA / f"exact_gradients_{part}_{name}.npz",
        **found,
        package=PACKAGE,
        wall_seconds=seconds,
    )
    print(f"{part} {name}: {seconds:.0f} s")


if __name__ == "__main__":
    main()
