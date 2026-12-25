"""Simulate the chains of the figure "order" with the package.

Every simulated number has an exact one next to it. The script also applies
the step rule of the package to the posterior of panel (a). The points of panel
(c) come from here. It needs data/order_runs.npz.
"""

from __future__ import annotations

import pathlib
import time
from typing import Any

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import chains
from rtsampler import core
from rtsampler import directional
from rtsampler import steps

import order_exact
import order_runs

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"

N_CHAINS = 256
SEED = 20261223
# Batches at the mode for the step rule.
RULE_BATCHES = 200_000

# Panel (a): octave, friction along the noise, and steps of each chain.
POSTERIOR_CASES = (
    (-1.0, True, 60_000),
    (0.0, True, 60_000),
    (-2.0, False, 20_000),
)
# Panel (b): all four cases at the largest step.
EPOCH_CHAIN_STEPS = 10_000
# Panel (c): steps in an epoch at this step size. The errors are large, so that
# the heating is easy to measure. The share does not depend on their size.
SHARE_STEP = 0.1
SHARE_EPOCHS = np.array([5, 10, 20, 50, 100, 200])
SHARE_NOISE = 60.0
SHARE_CHAIN_STEPS = 10_000


def log_odds_model(posterior: order_exact.Posterior) -> core.Model:
    """Build the posterior of panel (a) from the losses of its data."""
    success = jnp.arange(posterior.trials) < posterior.successes

    def datum_loss(x: jax.Array, i: jax.Array) -> jax.Array:
        prior = x @ x / (2 * posterior.trials)
        return prior + jax.nn.softplus(x[0]) - success[i] * x[0]

    return core.from_losses(1, posterior.trials, datum_loss)


def normal_model(errors: np.ndarray) -> core.Model:
    """Build N(0, 1) with the score estimates -x + errors[i], shape (N,)."""
    values = jnp.asarray(errors)

    def datum_loss(x: jax.Array, i: jax.Array) -> jax.Array:
        return (x @ x / 2 - values[i] * x[0]) / len(errors)

    return core.from_losses(1, len(errors), datum_loss)


def simulated_variance(
    model: core.Model,
    step: float,
    key: jax.Array,
    n_steps: int,
    *,
    damped: bool,
    epoch: int = 0,
    center: float = 0.0,
    width: float = 1.0,
) -> tuple[float, float]:
    """Run chains of `steps.directional` and average over their positions.

    The chains start near the target, and the first tenth of a run is left out.

    Args:
        model: The posterior, with one parameter.
        step: Step size h.
        key: Random key.
        n_steps: Number of recorded steps of each chain.
        damped: Whether to use the friction along the noise.
        epoch: Number of steps in a shuffled epoch, 0 for independent batches.
        center: Exact posterior mean.
        width: Exact standard deviation of the posterior.

    Returns:
        The variance and its standard error, from the spread of the chains.
    """
    start_key, warm_key, run_key = jax.random.split(key, 3)
    normal = jax.random.normal(start_key, (2, N_CHAINS, 1))
    start = steps.ThermostatState(center + width * normal[0], normal[1])
    batches = core.shuffled_epochs if epoch else core.independent_batches
    # A block of a run consists of whole epochs.
    block = 1000 if epoch == 0 else epoch * -(-1000 // epoch)
    n_blocks = -(-n_steps // block)

    def powers(x: jax.Array) -> jax.Array:
        return jnp.stack([x[0] - center, (x[0] - center) ** 2])

    def advance(
        states: Any, run_key: jax.Array, blocks: int
    ) -> tuple[Any, chains.Trace]:
        return chains.run_chains(
            steps.directional(model, damped=damped),
            states,
            steps.ThermostatParams(step, order_exact.FRICTION),
            chains.batch_indices(model, order_exact.BATCH, batches),
            run_key,
            blocks * block,
            observe=powers,
            thin=block,
            average=True,
            block_length=block,
        )

    warm, _ = advance(start, warm_key, -(-n_blocks // 10))
    _, trace = advance(warm, run_key, n_blocks)
    first, second = trace.draws.mean(1).T
    values = second - first.mean() ** 2
    return float(values.mean()), float(values.std(ddof=1) / N_CHAINS**0.5)


def compare(
    name: str, value: float, error: float, known: float
) -> tuple[float, float, float]:
    """Print a simulated number next to its exact value and return the three."""
    print(
        f"{name}: {value:+.5f} +- {error:.5f}, exact {known:+.5f}, "
        f"{(value - known) / error:+.1f} standard errors",
        flush=True,
    )
    return value, error, known


def rule_of_package(posterior: order_exact.Posterior, key: jax.Array) -> float:
    """Apply `directional.largest_step` to many batches at the mode."""
    model = log_odds_model(posterior)
    mode = jnp.array([posterior.mode])
    indices = core.independent_batches(
        key, RULE_BATCHES, model.n_data, order_exact.BATCH
    )
    values = jax.lax.map(
        lambda batch: directional.noise_eigenvalues(model.batch(mode, batch)),
        indices,
        batch_size=1000,
    )
    step, limit = directional.largest_step(
        posterior.width**-2, np.asarray(values), order_exact.FRICTION
    )
    exact, _ = order_exact.automatic_step(posterior)
    print(
        f"step rule of the package: {step:.6f}, limited by the {limit}, "
        f"with exact averages {exact:.6f}",
        flush=True,
    )
    return step


def check_posterior(
    stored: Any, keys: list[jax.Array]
) -> list[tuple[float, float, float]]:
    """Simulate `POSTERIOR_CASES`, as relative errors of the variance."""
    posterior = order_runs.POSTERIOR
    model = log_odds_model(posterior)
    mean, variance, _ = posterior.moments()
    laws = np.where(np.isnan(stored["grid"]), stored["hermite"], stored["grid"])
    rows = []
    for key, case in zip(keys, POSTERIOR_CASES, strict=True):
        octave, damped, n_steps = case
        value, error = simulated_variance(
            model,
            float(stored["automatic"]) * 2.0**octave,
            key,
            n_steps,
            damped=damped,
            center=mean,
            width=variance**0.5,
        )
        variant = "halves" if damped else "none"
        row = order_runs.VARIANTS.index(variant)
        known = laws[row, order_runs.OCTAVES == octave].item()
        name = f"posterior, {variant}, 2^{octave:.0f} automatic steps"
        rows.append(
            compare(name, value / variance - 1, error / variance, known)
        )
    return rows


def check_epochs(
    stored: Any, keys: list[jax.Array]
) -> list[tuple[float, float, float]]:
    """Simulate the four cases of panel (b) at the largest step."""
    trials = order_runs.EPOCH_TRIALS
    rate = order_runs.EPOCH_SUCCESSES / trials
    outcomes = np.arange(trials) < order_runs.EPOCH_SUCCESSES
    scale = order_exact.BATCH * order_runs.EPOCH_NOISE / (rate * (1 - rate))
    model = normal_model(scale**0.5 * (outcomes - rate))
    rows = []
    for key, (i, j) in zip(keys, np.ndindex(2, 2), strict=True):
        value, error = simulated_variance(
            model,
            order_runs.EPOCH_STEPS[-1],
            key,
            EPOCH_CHAIN_STEPS,
            damped=bool(j),
            epoch=i * trials // order_exact.BATCH,
        )
        name = f"N(0, 1), shuffled {bool(i)}, friction {bool(j)}"
        known = float(stored["epochs"][i, j, -1])
        rows.append(compare(name, value - 1, error, known))
    return rows


def check_shares(keys: list[jax.Array]) -> list[tuple[float, float, float]]:
    """Simulate shuffled epochs without friction, as shares of the heating."""
    quiet, noisy = (
        order_exact.normal_variance(SHARE_STEP, "none", 8, 32, noise, False)
        for noise in (0.0, SHARE_NOISE)
    )
    heating = noisy - quiet
    shares = order_exact.share_left(SHARE_STEP, SHARE_EPOCHS)
    rows = []
    for key, epoch, known in zip(keys, SHARE_EPOCHS, shares, strict=True):
        n_data = epoch * order_exact.BATCH
        errors = np.sin(2 * np.pi * (np.arange(n_data) + 0.5) / n_data)
        errors *= (2 * order_exact.BATCH * SHARE_NOISE) ** 0.5
        value, error = simulated_variance(
            normal_model(errors),
            SHARE_STEP,
            key,
            SHARE_CHAIN_STEPS,
            damped=False,
            epoch=int(epoch),
        )
        name = f"share of the heating at the length {epoch * SHARE_STEP:g}"
        rows.append(
            compare(
                name, (value - quiet) / heating, error / heating, float(known)
            )
        )
    return rows


def main() -> None:
    """Run all simulations and write data/order_checks.npz."""
    begin = time.perf_counter()
    stored = np.load(DATA / "order_runs.npz")
    keys = list(jax.random.split(jax.random.key(SEED), 14))
    np.savez(
        DATA / "order_checks.npz",
        rule=rule_of_package(order_runs.POSTERIOR, keys[0]),
        share_lengths=SHARE_STEP * SHARE_EPOCHS,
        shares=check_shares(keys[8:]),
        epochs=check_epochs(stored, keys[4:8]),
        posterior=check_posterior(stored, keys[1:4]),
    )
    print(f"{time.perf_counter() - begin:.0f} s")


if __name__ == "__main__":
    main()
