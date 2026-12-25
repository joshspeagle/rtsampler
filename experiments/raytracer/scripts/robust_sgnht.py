"""Runs for the figure `robust`: SGNHT with a wrong or varying noise level.

Usage: python robust_sgnht.py level|position|inertia

SGNHT adapts its friction during the run, so it can correct a wrong level. The
runs repeat those of `robust_runs.py` with the same settings, starts and
batches. In `level` the friction starts at the value that balances the assumed
noise, and the refresh of the ray tracer becomes the added friction. In
`position` the friction starts at the value that is correct on average, and no
noise is added. In `inertia` the position-dependent skewness test is repeated
across three thermostat inertia (mass) values Q in {0.1, 1.0, 10.0}, where
d xi / dt = (|v|^2 / D - 1) / Q.
"""

from __future__ import annotations

import math
import pathlib
import sys
import time

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import baselines
from rtsampler import chains

import batch_settings
import robust_runs as runs
import uneven_noise

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
N_CHAINS = 64


def level() -> dict[str, np.ndarray]:
    """Return the variance for the assumed levels of `robust_runs.level`."""
    ratios = np.geomspace(0.1, 10.0, 9)
    model = uneven_noise.model(runs.DIM, runs.NOISE_VARIANCE)
    batch_size = uneven_noise.BATCH_SIZE
    rows = []
    for number, ratio in enumerate(ratios):
        assumed = ratio * runs.NOISE_VARIANCE
        settings = batch_settings.choose_settings(
            assumed * batch_size, 1.0, runs.DIM, batch_size
        )
        h = settings.step_size
        n_steps = 100 * math.ceil(400 / h / 100)
        keys = jax.random.split(jax.random.key(8000 + number), 4)
        starts = jax.random.normal(keys[0], (N_CHAINS, runs.DIM))
        velocities = jax.random.normal(keys[2], (N_CHAINS, runs.DIM))
        balance = assumed * h / 2
        added = max(1 - balance, 0.0)
        _, trace = chains.run_chains(
            baselines.sgnht(model),
            baselines.NoseHooverState(
                starts, velocities, jnp.full(N_CHAINS, balance + added)
            ),
            baselines.NoseHooverParams(h, added),
            chains.batch_indices(model, batch_size),
            keys[3],
            n_steps,
            observe=lambda x: jnp.mean(x**2),
        )
        late = trace.draws[:, trace.draws.shape[1] // 10 :]
        value, error = runs.mean_and_error(late)
        print(
            f"ratio {ratio:.3g}: h={h:.3g}, variance {value:.4f}({error:.4f})"
        )
        rows.append((ratio, value, error))
    columns = np.array(rows).T
    return dict(zip(("ratio", "sgnht", "sgnht_error"), columns, strict=True))


def position(step_size: float = 0.1) -> dict[str, np.ndarray]:
    """Return the skewness for the slopes of `robust_runs.position`."""
    rows = []
    first = [(slope, 8100 + k) for k, slope in enumerate(np.arange(6) / 10)]
    steep = [(slope, 8110 + k) for k, slope in enumerate((0.6, 0.8, 1.0, 1.2))]
    for slope, seed in first + steep:
        model = uneven_noise.model(
            runs.DIM, 2 / step_size, profile=runs.profile(slope)
        )
        keys = jax.random.split(jax.random.key(seed), 4)
        starts = jax.random.normal(keys[0], (N_CHAINS, runs.DIM))
        velocities = jax.random.normal(keys[1], (N_CHAINS, runs.DIM))
        _, trace = chains.run_chains(
            baselines.sgnht(model),
            baselines.NoseHooverState(starts, velocities, jnp.ones(N_CHAINS)),
            baselines.NoseHooverParams(step_size, 0.0),
            chains.batch_indices(model, uneven_noise.BATCH_SIZE),
            keys[2],
            40_000,
            observe=lambda x: x[0] ** jnp.arange(1, 4),
            block_length=5_000,
        )
        value, error = runs.skewness(trace.draws[:, 5_000:])
        print(f"slope {slope:.1f}: skewness {value:.4f}({error:.4f})")
        rows.append((slope, value, error))
    columns = np.array(rows).T
    return dict(zip(("slope", "sgnht", "sgnht_error"), columns, strict=True))


def sgnht_with_inertia(model: baselines.core.Model, inertia: float) -> baselines.core.Step:
    """SGNHT with thermostat inertia Q: d xi / dt = (|v|^2 / D - 1) / Q."""

    def step(
        state: baselines.NoseHooverState,
        params: baselines.NoseHooverParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[baselines.NoseHooverState, baselines.core.Info]:
        step_size, added = baselines._cast(params, state.position)
        batch = model.batch(state.position, indices)
        score = baselines._mean_score(batch, state.position)
        velocity = state.velocity + step_size * score
        position = state.position + step_size / 2 * velocity
        heat1 = (velocity @ velocity / model.dim - 1) / inertia
        friction = state.friction + step_size / 2 * heat1
        velocity = baselines._rub(key, velocity, friction, added, step_size)
        heat2 = (velocity @ velocity / model.dim - 1) / inertia
        friction = friction + step_size / 2 * heat2
        position = position + step_size / 2 * velocity
        info = baselines.core.Info(position, indices.size)
        return baselines.NoseHooverState(position, velocity, friction), info

    return step


def inertia(
    step_size: float = 0.1,
    inertias: tuple[float, ...] = (0.1, 1.0, 10.0),
) -> dict[str, np.ndarray]:
    """Skewness vs slope for SGNHT across 3 thermostat inertia values Q."""
    slopes_list = [0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.8, 1.0, 1.2]
    seeds = [8100 + k for k in range(6)] + [8110 + k for k in range(4)]
    out_val = np.empty((len(inertias), len(slopes_list)))
    out_err = np.empty((len(inertias), len(slopes_list)))
    for qi, q_val in enumerate(inertias):
        for si, (slope, seed) in enumerate(zip(slopes_list, seeds, strict=True)):
            model = uneven_noise.model(
                runs.DIM, 2 / step_size, profile=runs.profile(slope)
            )
            keys = jax.random.split(jax.random.key(seed), 4)
            starts = jax.random.normal(keys[0], (N_CHAINS, runs.DIM))
            velocities = jax.random.normal(keys[1], (N_CHAINS, runs.DIM))
            kernel = (
                baselines.sgnht(model)
                if q_val == 1.0
                else sgnht_with_inertia(model, q_val)
            )
            _, trace = chains.run_chains(
                kernel,
                baselines.NoseHooverState(
                    starts, velocities, jnp.ones(N_CHAINS)
                ),
                baselines.NoseHooverParams(step_size, 0.0),
                chains.batch_indices(model, uneven_noise.BATCH_SIZE),
                keys[2],
                40_000,
                observe=lambda x: x[0] ** jnp.arange(1, 4),
                block_length=5_000,
            )
            val, err = runs.skewness(trace.draws[:, 5_000:])
            out_val[qi, si] = val
            out_err[qi, si] = err
            print(
                f"Q={q_val:g} slope={slope:.1f}: skewness {val:.4f}({err:.4f})",
                flush=True,
            )
    return {
        "inertia": np.array(inertias),
        "slope": np.array(slopes_list),
        "sgnht": out_val,
        "sgnht_error": out_err,
    }


def main() -> None:
    """Make one part of the runs and store it."""
    part = sys.argv[1]
    begin = time.perf_counter()
    found = {"level": level, "position": position, "inertia": inertia}[part]()
    np.savez(DATA / f"robust_sgnht_{part}.npz", **found, package=runs.PACKAGE)
    print(f"{part}: {time.perf_counter() - begin:.0f} s")


if __name__ == "__main__":
    main()
