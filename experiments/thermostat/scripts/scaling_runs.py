"""Exact prices and simulations for the scaling figure.

Usage: scaling_runs.py lines
       scaling_runs.py crossing
       scaling_runs.py friction
       scaling_runs.py SAMPLER [FIRST]

`lines` computes the exact prices of the three mini-batch samplers for the two
panels and writes data/scaling_lines.npz. `crossing` compares them for few data
at many condition numbers and writes data/scaling_crossing.npz. `friction`
computes our sampler for few data with two refresh frictions, the default and
one over the largest posterior standard deviation, which is the one of SMS-UBU,
and writes data/scaling_friction.npz. SAMPLER is
ours, undamped, ubu or nuts. It is simulated on all its problems, from the
number FIRST on, with one file data/scaling_SAMPLER_N_CONDITION.npz for each.

The chains of a mini-batch sampler start from exact posterior draws. The first
part of every chain, five times the largest exact price in passes, is left out.
The rest consists of blocks of 20 times this price, and the variance of the
block means gives the simulated prices.
"""

from __future__ import annotations

import pathlib
import sys
import time
from typing import Any

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import adjusted
from rtsampler import chains
from rtsampler import core
from rtsampler import diagnostics
from rtsampler import directional
from rtsampler import steps
from rtsampler.models import regression

import rivals
import scaling_exact
from scaling_exact import BATCH_SIZE
from scaling_exact import DIM

DATA = pathlib.Path(__file__).resolve().parents[1] / "data"
CONDITION = 30.0
N_DATA = 100_000
SIZES = (1_008, 10_000, 100_000, 1_000_000)
FEW_DATA = tuple((size, CONDITION) for size in (112, 320))
CONDITIONS = (1.0, 3.0, 10.0, 100.0, 300.0, 1_000.0)
CHECKS = tuple((10_000, condition) for condition in (1.0, 10.0, 100.0))
BY_SIZE = tuple((size, CONDITION) for size in SIZES)
BY_CONDITION = tuple((N_DATA, condition) for condition in CONDITIONS)
SHUFFLED = (
    *CHECKS,
    *BY_SIZE[:2],
    *BY_CONDITION[:1],
    *BY_CONDITION[2:4],
    *FEW_DATA,
)
PROBLEMS = {
    "ours": (*CHECKS, *FEW_DATA, *BY_SIZE[:3], *BY_CONDITION, BY_SIZE[3]),
    "undamped": SHUFFLED,
    "ubu": SHUFFLED,
    "nuts": (*BY_SIZE, *BY_CONDITION, *FEW_DATA),
}
SEEDS = {"ours": 21, "undamped": 22, "ubu": 23, "nuts": 24}
N_CHAINS = 32
BURN_IN, BLOCK = 5.0, 20.0
N_NUTS_CHAINS, N_NUTS_DRAWS, NUTS_BLOCK = 4, 40_000, 200


def predict_all(
    n_data: int, condition: float
) -> dict[str, scaling_exact.Prediction]:
    """Compute the exact prices of the three mini-batch samplers."""
    problem = scaling_exact.make_problem(n_data, condition)
    step_size = float(np.median(scaling_exact.automatic_steps(problem)))
    found = {
        "ours": scaling_exact.thermostat(problem, step_size),
        "undamped": scaling_exact.best_shuffled(
            problem, scaling_exact.undamped, reverse=False
        ),
        "ubu": scaling_exact.best_shuffled(
            problem, scaling_exact.ubu, reverse=True
        ),
    }
    shown = "  ".join(
        f"{name} {one.prices.max():.4g}" for name, one in found.items()
    )
    print(f"N {n_data} condition {condition:.4g}: {shown}", flush=True)
    return found


def stack(
    prefix: str, points: list[dict[str, scaling_exact.Prediction]]
) -> dict[str, Any]:
    """Join predictions into arrays with the names PREFIX_SAMPLER_FIELD."""
    arrays: dict[str, Any] = {}
    for name in points[0]:
        for field in scaling_exact.Prediction._fields:
            values = [getattr(point[name], field) for point in points]
            arrays[f"{prefix}_{name}_{field}"] = np.array(values)
    return arrays


def compute_lines() -> None:
    """Compute the lines of both panels."""
    batches = 10 ** np.linspace(2, 6, 17) / BATCH_SIZE
    sizes = [int(number) * BATCH_SIZE for number in np.ceil(batches)]
    conditions = np.logspace(0, 3, 13)
    by_size = [predict_all(size, CONDITION) for size in sizes]
    by_condition = [predict_all(N_DATA, value) for value in conditions]
    arrays = stack("size", by_size) | stack("condition", by_condition)
    arrays |= {"sizes": sizes, "conditions": conditions}
    np.savez(DATA / "scaling_lines.npz", **arrays)


def compute_crossing() -> None:
    """Compare the prices for few data.

    The condition numbers end where the prior has a quarter of the smallest
    posterior precision.
    """
    arrays: dict[str, Any] = {"sizes": (112, 192, 320, 576, 1_008, 3_168)}
    for size in arrays["sizes"]:
        conditions = [
            value
            for value in np.logspace(0, 3, 13)
            if scaling_exact.posterior_precisions(size, value)[-1] >= 4.0
        ]
        points = [predict_all(size, value) for value in conditions]
        arrays |= stack(f"size{size}", points)
        arrays[f"size{size}_conditions"] = conditions
    np.savez(DATA / "scaling_crossing.npz", **arrays)


def compute_friction() -> None:
    """Compare two refresh frictions of our sampler for few data."""
    arrays: dict[str, Any] = {"sizes": (112, 320, 1_008, 10_000, 100_000)}
    for name in ("default", "widest"):
        points = []
        for size in arrays["sizes"]:
            problem = scaling_exact.make_problem(size, CONDITION)
            friction = scaling_exact.FRICTION
            if name == "widest":
                friction = float(np.sqrt(problem.precisions[-1]))
            step_size = float(
                np.median(
                    scaling_exact.automatic_steps(problem, friction=friction)
                )
            )
            found = scaling_exact.thermostat(
                problem, step_size, friction=friction
            )
            points.append({"ours": found})
            print(
                f"N {size} friction {friction:.3g}: step {step_size:.4g}, "
                f"largest cost {found.prices.max():.3g}, variances "
                f"{found.variances.min():.3f} to {found.variances.max():.3f}",
                flush=True,
            )
        arrays |= stack(name, points)
    np.savez(DATA / "scaling_friction.npz", **arrays)


def relative_error(kurtosis: Any, count: int) -> Any:
    """Return the standard error of a variance relative to this variance.

    Args:
        kurtosis: Excess kurtosis of the values, any shape.
        count: Number of independent values behind the variance.
    """
    return np.sqrt((2 + kurtosis) / (count - 1))


def summarize(means: scaling_exact.Array, passes: float) -> dict[str, Any]:
    """Turn block means into variances, prices and their standard errors.

    Args:
        means: Averages of z and z^2 over M blocks, shape (M, D, 2), with the
            principal coordinates z in posterior standard deviations.
        passes: Passes over the data in one block.

    Returns:
        Variances of z, shape (D,), and prices in passes per draw of z and of
        z^2, shape (D, 2). Block means of z are normal. Those of z^2 have an
        excess kurtosis of up to 30 prices per block, which is the value for
        exponential correlations, and the standard errors contain this value.
    """
    count = len(means)
    squares = means[..., 1]
    prices = means.var(0, ddof=1) * passes / np.array([1.0, 2.0])
    kurtosis = np.array([0.0, 30.0]) * prices / passes
    return {
        "sim_variances": squares.mean(0),
        "sim_variance_errors": squares.std(0, ddof=1) / np.sqrt(count),
        "sim_prices": prices,
        "sim_price_errors": prices * relative_error(kurtosis, count),
        "n_blocks": count,
        "block_passes": passes,
    }


def choose_sampler(name: str, model: core.Model) -> tuple[core.Step, Any, int]:
    """Return the kernel, the rule for its batches and the steps per record.

    A record of a sampler on epochs covers whole epochs, and for SMS-UBU whole
    pairs of epochs.
    """
    epoch = model.n_data // BATCH_SIZE
    if name == "ours":
        kernel = steps.directional(model)
        return kernel, core.independent_batches, epoch // 4
    if name == "undamped":
        kernel = steps.directional(model, damped=False)
        return kernel, core.shuffled_epochs, epoch
    return rivals.sms_ubu(model), rivals.symmetric_epochs, 2 * epoch


def simulate(
    name: str,
    problem: scaling_exact.Problem,
    prediction: scaling_exact.Prediction,
    n_blocks: int,
    key: jax.Array,
) -> dict[str, Any]:
    """Simulate a mini-batch sampler with the step size of a prediction.

    Args:
        name: "ours", "undamped" or "ubu".
        problem: The regression.
        prediction: Exact properties of the sampler on it.
        n_blocks: Number of blocks per chain.
        key: Random key.
    """
    model = regression.linear(problem.features, problem.responses)
    kernel, batches, unit = choose_sampler(name, model)
    passes = unit * BATCH_SIZE / model.n_data
    records = prediction.prices.max() / passes
    burn_in = int(np.ceil(BURN_IN * records))
    size = int(np.ceil(BLOCK * records))

    position_key, velocity_key, run_key = jax.random.split(key, 3)
    scale = jnp.sqrt(problem.precisions)
    draws = jax.random.normal(position_key, (N_CHAINS, DIM))
    states = steps.ThermostatState(
        jnp.asarray(problem.mean + (draws / scale) @ problem.axes.T),
        jax.random.normal(velocity_key, draws.shape),
    )
    whitener = scale[:, None] * problem.axes.T

    def observe(position: jax.Array) -> jax.Array:
        z = whitener @ (position - problem.mean)
        return jnp.stack([z, z**2], 1)

    begin = time.time()
    _, trace = chains.run_chains(
        kernel,
        states,
        steps.ThermostatParams(prediction.step_size, prediction.friction),
        chains.batch_indices(model, BATCH_SIZE, batches),
        run_key,
        (burn_in + n_blocks * size) * unit,
        observe=observe,
        thin=unit,
        average=True,
        block_length=max(unit, 1_000),
    )
    kept = np.asarray(trace.draws)[:, burn_in:]
    means = kept.reshape(N_CHAINS * n_blocks, size, DIM, 2).mean(1)
    return summarize(means, size * passes) | {
        "diverged": int(trace.diverged.sum()),
        "seconds": time.time() - begin,
    }


def run_batches(
    name: str, n_data: int, condition: float, key: jax.Array
) -> dict[str, Any]:
    """Predict and simulate a mini-batch sampler on one problem.

    Our sampler takes its step from the default warm-up. The other two have the
    friction and the largest step with the smallest exact price.
    """
    problem = scaling_exact.make_problem(n_data, condition)
    extra: dict[str, Any] = {}
    if name == "ours":
        found = directional.warm_up(
            regression.linear(problem.features, problem.responses),
            jax.random.fold_in(key, 1),
            batch_size=BATCH_SIZE,
        )
        gap = np.asarray(found.states.position) - problem.mean
        gap = gap @ problem.axes * np.sqrt(problem.precisions)
        extra = {
            "limit": found.limit,
            "warm_up_steps": found.step_sizes,
            "warm_up_passes": found.cost / len(gap) / n_data,
            "warm_up_distance": np.abs(gap).max(),
        }
        step_size = float(found.params.step_size)
        prediction = scaling_exact.thermostat(problem, step_size)
        n_blocks = 8 if n_data <= 10_000 else 2
    else:
        kind = getattr(scaling_exact, name)
        reverse = name == "ubu"
        prediction = scaling_exact.best_shuffled(problem, kind, reverse)
        n_blocks = 8 if n_data <= 10_000 else 1
    result = simulate(name, problem, prediction, n_blocks, key)
    return prediction._asdict() | extra | result


def run_nuts(n_data: int, condition: float, key: jax.Array) -> dict[str, Any]:
    """Run NUTS on the posterior as a function of x.

    The negative log density of a linear regression is a quadratic form, so it
    is computed as such and not as a sum over the data. Every gradient counts
    as one pass, and the 1,000 iterations of the warm-up do not count.
    """
    problem = scaling_exact.make_problem(n_data, condition)
    precision = (problem.axes * problem.precisions) @ problem.axes.T

    def loss(position: jax.Array) -> jax.Array:
        gap = position - problem.mean
        return gap @ precision @ gap / 2

    model = regression.linear(problem.features, problem.responses)
    begin = time.time()
    run = adjusted.sample_nuts(
        model._replace(loss=loss),
        key,
        n_steps=N_NUTS_DRAWS,
        n_chains=N_NUTS_CHAINS,
    )
    z = (np.asarray(run.draws) - problem.mean) @ problem.axes
    values = np.stack([z, z**2 * np.sqrt(problem.precisions)], -1)
    values *= np.sqrt(problem.precisions)[:, None]
    means = values.reshape(-1, NUTS_BLOCK, DIM, 2).mean(1)
    passes = NUTS_BLOCK * run.mean_steps
    result = summarize(means, passes)
    # One half of the blocks chooses the worst quantity and the other half
    # gives its price, so the noise of 20 estimates does not raise the maximum.
    first, second = (
        summarize(means[part::2], passes)["sim_prices"] for part in (0, 1)
    )
    price = (second.flat[first.argmax()] + first.flat[second.argmax()]) / 2
    return result | {
        "price": price,
        "price_error": price * relative_error(30 * price / passes, len(means)),
        "gradients_per_draw": run.mean_steps,
        "step_size": run.step_size,
        "acceptance": run.acceptance,
        "rhat": diagnostics.split_rhat(
            values.reshape(N_NUTS_CHAINS, N_NUTS_DRAWS, -1)
        ).max(),
        "n_failures": run.n_failures,
        "seconds": time.time() - begin,
    }


def describe(name: str, result: dict[str, Any]) -> str:
    """Compare the simulated numbers of a problem with the exact ones."""
    prices, errors = result["sim_prices"], result["sim_price_errors"]
    known_variances = result.get("variances", 1.0)
    gaps = result["sim_variances"] - known_variances
    gaps = gaps / result["sim_variance_errors"]
    variances = (
        f"variances off by up to {np.abs(gaps).max():.1f} errors (mean square "
        f"{np.mean(gaps**2):.2f}), {result['seconds']:.0f} s"
    )
    if name == "nuts":
        return (
            f"price {result['price']:.2f} +- {result['price_error']:.2f}, "
            f"{result['gradients_per_draw']:.2f} gradients per draw, R-hat "
            f"{result['rhat']:.4f}, {variances}"
        )
    known = result["prices"]
    worst = known.argmax()
    gaps = (prices / known - 1) * prices / errors
    text = (
        f"h {result['step_size']:.4g}, price {prices.flat[worst]:.3f} +- "
        f"{errors.flat[worst]:.3f}, exact {known.flat[worst]:.3f} (direction "
        f"{worst // 2}, {('x', 'x^2')[worst % 2]}), all 20 prices off by up to "
        f"{np.abs(gaps).max():.1f} errors (mean square {np.mean(gaps**2):.2f},"
        f" mean ratio {np.mean(prices / known):.3f}), exact variances "
        f"{known_variances.min():.4f} to {known_variances.max():.4f}, "
        f"{variances}, {result['diverged']} diverged"
    )
    if name == "ours":
        text += (
            f", warm-up {result['warm_up_passes']:.3g} passes per chain, ends "
            f"{result['warm_up_distance']:.2g} deviations from the mean"
        )
    return text


def main() -> None:
    """Run one command."""
    command = sys.argv[1]
    begin = time.time()
    if command == "lines":
        compute_lines()
    elif command == "crossing":
        compute_crossing()
    elif command == "friction":
        compute_friction()
    else:
        first = int(sys.argv[2]) if len(sys.argv) > 2 else 0
        base = jax.random.key(SEEDS[command])
        for index, (n_data, condition) in enumerate(PROBLEMS[command]):
            if index < first:
                continue
            key = jax.random.fold_in(base, index)
            if command == "nuts":
                result = run_nuts(n_data, condition, key)
            else:
                result = run_batches(command, n_data, condition, key)
            stem = f"scaling_{command}_{n_data}_{condition:g}"
            np.savez(DATA / f"{stem}.npz", **result)
            print(f"{stem}: {describe(command, result)}", flush=True)
    print(f"{command}: {time.time() - begin:.0f} s")


if __name__ == "__main__":
    main()
