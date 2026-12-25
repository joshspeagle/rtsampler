"""Our step with one estimate of the noise in place of the two halves.

Usage: one_estimate.py NAME

This is an ablation. The step size, the starting states, the batches and the
random numbers of the refresh are those of our sampler in `bands.py NAME`, so
the two runs differ only in the matrix that damps the velocity. Writes
data/one_estimate_NAME.npz and prints one line.
"""

from __future__ import annotations

import sys
from typing import Any

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import core
from rtsampler import kicks
from rtsampler import steps

import bench
import problems
import rts_compat


def one_estimate(model: core.Model) -> core.Step:
    """Build the step that damps with the covariance of the whole batch.

    The kick is (I - Z / 2) v + h g with the unbiased estimate Z of the
    covariance of h g from all B scores, whose eigenvalues above 3/2 are
    replaced by 3/2. Everything else is as in `steps.directional`.
    """

    def step(
        state: steps.ThermostatState,
        params: steps.ThermostatParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[steps.ThermostatState, core.Info]:
        batch_size = indices.shape[0]
        step_size = jnp.asarray(params.step_size, state.position.dtype)
        midpoint = state.position + step_size / 2 * state.velocity
        batch = model.batch(midpoint, indices)
        reading = rts_compat.thermometer(batch, state.velocity)
        damping = kicks.covariance_weights(
            batch,
            state.velocity,
            step_size**2 / (batch_size * (batch_size - 1)),
            lambda values: 1 - jnp.minimum(values, kicks.CUT) / 2,
        )
        velocity = state.velocity + batch.rmv(damping + step_size / batch_size)
        position = midpoint + step_size / 2 * velocity
        decay = jnp.exp(-step_size * params.friction)
        noise = jax.random.normal(key, velocity.shape, velocity.dtype)
        velocity = decay * velocity + jnp.sqrt(1 - decay**2) * noise
        return (
            steps.ThermostatState(position, velocity),
            core.Info(position, batch_size, reading, jnp.zeros(())),
        )

    return step


ONE = bench.Sampler(
    "one",
    "one estimate",
    one_estimate,
    lambda x, v, *_: steps.ThermostatState(x, v),
    lambda h, g, _: steps.ThermostatParams(h, g),
)


def main() -> None:
    """Repeat the run of our sampler with one estimate."""
    name = sys.argv[1]
    problem = problems.ALL[name]()
    with np.load(problems.DATA / f"bands_{name}_B16_s1.npz") as file:
        stored: dict[str, Any] = dict(file)
    batch_size, n_chains = int(stored["batch_size"]), int(stored["n_chains"])
    keys = jax.random.split(jax.random.key(1), 3 + len(bench.SAMPLERS))
    found = bench.warm(
        problem, keys[0], batch_size=batch_size, n_chains=n_chains
    )
    if not np.isclose(found.params[0], stored["step_size"], rtol=1e-9):
        raise ValueError(f"another step size than stored: {found.params[0]}")
    raw = bench.measure(
        problem,
        ONE,
        ONE.state(*found.states, *found.params, 0.0),
        ONE.params(*found.params, 0.0),
        keys[3],
        batch_size=batch_size,
        n_steps=int(stored["n_steps"]),
        every=64 if problem.model.dim > 300 else 1,
    )
    short = bench.summarize(raw, relaxation=stored["relaxation_steps"])
    ours = stored["ours_ratio"]
    print(
        f"{name}: D={problem.model.dim} h={found.params[0]:.4g} | one estimate"
        f" pooled {short['pooled']:.4f}({short['pooled_error']:.4f}), range "
        f"{short['low']:.3f} to {short['high']:.3f}, thermometer "
        f"{short['thermometer']:.3f} | two halves pooled {ours.mean():.4f}, "
        f"range {ours.min():.3f} to {ours.max():.3f}, thermometer "
        f"{float(stored['ours_thermometer']):.3f} | {short['seconds']:.0f} s"
    )
    np.savez(
        problems.DATA / f"one_estimate_{name}.npz",
        step_size=found.params[0],
        **{key: np.asarray(value) for key, value in short.items()},
    )


if __name__ == "__main__":
    main()
