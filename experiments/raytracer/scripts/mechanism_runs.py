"""Run for the figure `mechanism`: energy of HMC and the ray tracer under noise.

Both samplers move in a standard normal target without any refresh and see the
same noise in the score. The energy per parameter is (|x|^2 + |v|^2) / (2 D).
"""

from __future__ import annotations

from collections.abc import Callable
import math
import pathlib
import time

import jax
import numpy as np
import numpy.typing as npt
import rtsampler
from rtsampler import baselines
from rtsampler import kicks
from rtsampler import steps

import limit_chain
import normal_noise

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
DIM = 100
STEP = 0.1
SIGMA = 2.0
STEPS = 200
CHAINS = 4000
SEED = 2002

Array = npt.NDArray[np.float64]


def simulate() -> dict[str, Array]:
    """Run both samplers from equilibrium with the same noise.

    Returns:
        Energies per parameter for each sampler, shape (CHAINS, STEPS).
    """
    model = normal_noise.noisy_model(DIM, lambda x: x @ x / 2, SIGMA)
    keys = jax.random.split(jax.random.key(SEED), 4)
    position = jax.random.normal(keys[0], (CHAINS, DIM))
    velocity = jax.random.normal(keys[1], (CHAINS, DIM))
    words = jax.vmap(normal_noise.noise_words, (0, None))(
        jax.random.split(keys[2], CHAINS), STEPS
    )

    def energies(kernel: Callable, params: object, states: object) -> Array:
        def advance(state: tuple, word: jax.Array) -> tuple:
            state, _ = kernel(state, params, word, keys[3])
            x, v = state
            # The ray tracer stores the unit vector v / sqrt(D).
            square = v @ v * (DIM if kernel is ray else 1)
            return state, (x @ x + square) / (2 * DIM)

        def one(state: tuple, inputs: jax.Array) -> jax.Array:
            return jax.lax.scan(advance, state, inputs)[1]

        return np.asarray(jax.jit(jax.vmap(one))(states, words))

    ray, hmc = steps.ray(model), baselines.sghmc(model)
    directions = jax.vmap(kicks.unit)(velocity)
    return {
        "ray": energies(
            ray,
            steps.RayParams(STEP, 0.0),
            steps.RayState(position, directions),
        ),
        "hmc": energies(
            hmc,
            baselines.SghmcParams(STEP, 0.0, 0.0),
            steps.ThermostatState(position, velocity),
        ),
    }


def exact() -> dict[str, Array]:
    """Give the mean energies per parameter, shape (STEPS,) for each sampler.

    Those of HMC follow from the linear recursion of the second moments, and
    those of the ray tracer from the limit of many dimensions.
    """
    drift = np.array([[1.0, STEP / 2], [0.0, 1.0]])
    matrix = drift @ np.array([[1.0, 0.0], [-STEP, 1.0]]) @ drift
    noise = drift @ np.array([0.0, STEP * SIGMA])
    moments, bulk = np.eye(2), np.array([1.0, 0.0])
    result: dict[str, list[float]] = {"ray": [], "hmc": []}
    for _ in range(STEPS):
        moments = matrix @ moments @ matrix.T + np.outer(noise, noise)
        bulk = limit_chain.bulk_step(bulk, STEP, SIGMA**2)
        result["hmc"].append(np.trace(moments) / 2)
        result["ray"].append((bulk[0] + 1) / 2)
    return {name: np.array(values) for name, values in result.items()}


def main() -> None:
    """Run both samplers and store the mean energies."""
    begin = time.time()
    runs, known = simulate(), exact()
    results = {}
    for name, energy in runs.items():
        results[f"{name}_mean"] = energy.mean(0)
        results[f"{name}_error"] = energy.std(0, ddof=1) / math.sqrt(CHAINS)
        results[f"{name}_known"] = known[name]
    np.savez(
        DATA / "mechanism.npz",
        dim=DIM,
        step=STEP,
        sigma=SIGMA,
        steps=STEPS,
        chains=CHAINS,
        seed=SEED,
        package=pathlib.Path(rtsampler.__file__).parents[2].name,
        seconds=time.time() - begin,
        **results,
    )
    print(f"{time.time() - begin:.0f} s")


if __name__ == "__main__":
    main()
