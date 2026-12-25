"""Runs for `exact_gradients.py`: NUTS with the pilot run of the others.

Usage: python exact_gradients_nuts.py NAME [NAME ...]

Does the gain over NUTS come from the pilot run? All other samplers get the
scales of the parameters and their starting points from it. This script repeats
the pilot run of the race with the same random numbers and gives both to NUTS.
The warm-up then only adapts the step. The number of trajectories is that of
NUTS in the race.
"""

from __future__ import annotations

import pathlib
import sys
import time
from typing import Any

import jax
import jax.numpy as jnp
import numpy as np
from numpyro import infer
from rtsampler import chains
from rtsampler import core
from rtsampler import whitening

import exact_gradients_runs as runs
import posteriors

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
WARM_UP = 500
TARGET_ACCEPTANCE = 0.8


def kernel(model: core.Model) -> tuple[Any, core.Step]:
    """Write NumPyro's NUTS with a fixed metric as a kernel of the package.

    It is the sampler of `adjusted.sample_nuts` without the adaptation of the
    scales.

    Returns:
        A function that maps a key and a position to the initial state, and the
        kernel.
    """
    sampler = infer.NUTS(
        potential_fn=model.loss,
        target_accept_prob=TARGET_ACCEPTANCE,
        adapt_mass_matrix=False,
        find_heuristic_step_size=False,
    )

    def initialize(key: jax.Array, position: jax.Array) -> Any:
        return sampler.init(key, WARM_UP, position, (), {})

    def step(state: Any, params: Any, inputs: Any, key: jax.Array) -> Any:
        del params, inputs
        state = sampler.sample(state._replace(rng_key=key), (), {})
        cost = state.num_steps * model.n_data
        return state, core.Info(state.z, cost, diagnostic=state.accept_prob)

    return initialize, step


def count(key: jax.Array, n: int) -> jax.Array:
    """Build the inputs of a kernel that needs none."""
    del key
    return jnp.arange(n)


def race(
    name: str, n_chains: int, n_draws: int, seed: int
) -> dict[str, np.ndarray]:
    """Run NUTS in the coordinates and from the starts of the pilot run.

    Args:
        name: Name in `posteriors.ALL`.
        n_chains: Number of chains.
        n_draws: Number of trajectories per chain after the warm-up.
        seed: Seed of the race.

    Returns:
        The results of `exact_gradients_runs.assess`, whose keys begin with
        `nuts_pilot`.
    """
    begin = time.perf_counter()
    model = posteriors.ALL[name]().model
    moments = posteriors.moments(name)
    pilot_key, key = jax.random.split(jax.random.key(seed))
    coordinates, starts, _ = runs.pilot(model, pilot_key, n_chains)
    initialize, step = kernel(whitening.transformed(model, coordinates))
    keys = jax.random.split(jax.random.fold_in(key, 200), 3)
    states = jax.vmap(initialize)(
        jax.random.split(keys[0], n_chains), jnp.asarray(starts)
    )

    def observe(x: jax.Array) -> jax.Array:
        return coordinates.to_original(x).astype("float32")

    states, warm_up = chains.run_chains(
        step, states, None, count, keys[1], WARM_UP, observe=lambda _: ()
    )
    _, trace = chains.run_chains(
        step, states, None, count, keys[2], n_draws, observe=observe
    )
    run = runs.Run(
        draws=trace.draws,
        gradients=trace.cost / (model.n_data * n_chains * n_draws),
        warm_up=warm_up.cost / (model.n_data * n_chains),
        step_size=float(states.adapt_state.step_size.mean()),
        acceptance=float(trace.diagnostic.mean()),
        seconds=time.perf_counter() - begin,
    )
    found = runs.assess(run, moments, seed + 70)
    text = (f"{k}={v:.4g}" for k, v in found.items() if v.ndim == 0)
    print(f"{name}:", *text, flush=True)
    return {f"nuts_pilot_{key}": value for key, value in found.items()}


def main() -> None:
    """Make the runs for the given posteriors and store them."""
    for name in sys.argv[1:]:
        n_chains, lengths = runs.SETTINGS[name]
        seed = 9000 + 10 * list(posteriors.ALL).index(name)
        n_draws = lengths[runs.SAMPLERS.index("nuts")]
        found = race(name, n_chains, n_draws, seed)
        np.savez(
            DATA / f"exact_gradients_nuts_{name}.npz",
            **found,
            n_chains=n_chains,
            package=runs.PACKAGE,
        )


if __name__ == "__main__":
    main()
