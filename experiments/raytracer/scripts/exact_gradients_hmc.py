"""Runs for `exact_gradients.py`: HMC with the settings of the ray tracer.

Usage: python exact_gradients_hmc.py NAME

Does the gain over NUTS come from the constant speed or from the trajectories
and the scales? This script answers with a sampler that differs from the ray
tracer in nothing but the dynamics. It repeats the pilot run of the race with
the same random numbers, so the scales and the starting points agree. HMC then
finds its step with the rule of the ray tracer with a test, makes quarter turns
with a full refresh, and runs with and without a Metropolis test.
"""

from __future__ import annotations

import pathlib
import sys
import time

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import adjusted
from rtsampler import chains
from rtsampler import core
from rtsampler import raytrace
from rtsampler import steps
from rtsampler import whitening

import exact_gradients_runs as runs
import posteriors

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
FIRST_STEP = (6 * 0.01) ** 0.5
PHASE_LENGTH = 50


def find_step(
    kernel: core.Step, starts: jax.Array, key: jax.Array
) -> tuple[jax.Array, float, int]:
    """Halve the step until the energy errors in the bulk are at most 1.

    This is the rule of `raytrace.sample_tested`, except that every phase begins
    at the starting points, because a trajectory of HMC with a step that is too
    long can leave for infinity.

    Args:
        kernel: HMC without the test.
        starts: Starting points, shape (C, D).
        key: Random key.

    Returns:
        The positions, the step size and the datum-gradients of all chains.
    """
    step_size, cost = FIRST_STEP, 0
    for phase_key in jax.random.split(key, 10):
        ends, trace = chains.run_chains(
            raytrace._report_size(kernel),  # noqa: SLF001
            starts,
            steps.TrajectoryParams(step_size),
            raytrace.quarter_turns(step_size),
            phase_key,
            PHASE_LENGTH,
            observe=lambda _: (),
            block_length=PHASE_LENGTH // 2,
        )
        cost += trace.cost
        error = float(trace.diagnostic[:, 1].mean())
        print(f"  step {step_size:.4g}: energy error {error:.3g}", flush=True)
        if error <= 1:
            return ends, step_size, cost
        step_size /= 2
    raise RuntimeError("no step size below the limit")


def race(
    name: str, n_chains: int, n_draws: int, seed: int
) -> dict[str, np.ndarray]:
    """Run HMC with and without a test on one posterior.

    Args:
        name: Name in `posteriors.ALL`.
        n_chains: Number of chains.
        n_draws: Number of trajectories per chain after the warm-up.
        seed: Seed of the race.

    Returns:
        The results of `exact_gradients_runs.assess` for both samplers, whose
        names `hmc` and `hmc_untested` come first in the keys, and the number
        `n_lost` of the chains that left for infinity.
    """
    model = posteriors.ALL[name]().model
    moments = posteriors.moments(name)
    pilot_key, key = jax.random.split(jax.random.key(seed))
    coordinates, starts, _ = runs.pilot(model, pilot_key, n_chains)
    scaled = whitening.transformed(model, coordinates)
    tested = steps.trajectory(scaled, dynamics="hamiltonian")
    free = steps.trajectory(scaled, dynamics="hamiltonian", test=False)

    def observe(x: jax.Array) -> jax.Array:
        return coordinates.to_original(x).astype("float32")

    result = {}
    warm_up_key, *keys = jax.random.split(jax.random.fold_in(key, 100), 3)
    states, step_size, cost = find_step(free, jnp.asarray(starts), warm_up_key)
    for number, sampler in enumerate(("hmc", "hmc_untested")):
        begin = time.perf_counter()
        _, trace = chains.run_chains(
            adjusted.report_acceptance(tested) if number == 0 else free,
            states,
            steps.TrajectoryParams(step_size),
            raytrace.quarter_turns(step_size),
            keys[number],
            runs.BURN_IN + n_draws,
            observe=observe,
        )
        n_gradients = trace.cost / (
            model.n_data * n_chains * (runs.BURN_IN + n_draws)
        )
        acceptance = 1.0 if number else float(trace.diagnostic.mean())
        run = runs.Run(
            draws=trace.draws[:, runs.BURN_IN :],
            gradients=n_gradients,
            warm_up=cost / (n_chains * model.n_data),
            step_size=step_size,
            acceptance=acceptance,
            seconds=time.perf_counter() - begin,
        )
        found = runs.assess(run, moments, seed + 50 + number)
        # A chain without a test can leave for infinity.
        lost = ~np.isfinite(trace.draws).all((1, 2))
        found["n_lost"] = np.asarray(lost.sum())
        text = (f"{k}={v:.4g}" for k, v in found.items() if v.ndim == 0)
        print(f"  {sampler}:", *text, flush=True)
        result |= {f"{sampler}_{k}": value for k, value in found.items()}
    return result


def main() -> None:
    """Make the runs for one posterior and store them."""
    name = sys.argv[1]
    begin = time.perf_counter()
    n_chains, lengths = runs.SETTINGS[name]
    seed = 9000 + 10 * list(posteriors.ALL).index(name)
    # As many trajectories as the ray tracer with a test.
    found = race(name, n_chains, lengths[runs.SAMPLERS.index("tested")], seed)
    seconds = time.perf_counter() - begin
    np.savez(
        DATA / f"exact_gradients_hmc_{name}.npz",
        **found,
        n_chains=n_chains,
        package=runs.PACKAGE,
        wall_seconds=seconds,
    )
    print(f"hmc {name}: {seconds:.0f} s")


if __name__ == "__main__":
    main()
