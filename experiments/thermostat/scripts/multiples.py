"""Variance ratios at multiples of the automatic step, for one problem.

Usage: multiples.py NAME [draws per direction] [batch size] [seed] [one]
Runs this paper's sampler at multiples of the step of its own warm-up and
writes data/multiples_NAME_B.npz. With the last argument `one`, the friction
comes from one estimate of the noise (see `one_estimate.py`), at the same steps
and with the same random numbers, and the file name ends with _one.
"""

from __future__ import annotations

import sys

import jax
import numpy as np
from rtsampler import steps

import bench
import one_estimate
import problems

N_CHAINS = 32
MULTIPLES = (0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0, 8.0)


def main() -> None:
    """Warm up once and run all multiples from the same states."""
    name = sys.argv[1]
    draws = float(sys.argv[2]) if len(sys.argv) > 2 else 3000.0
    batch_size = int(sys.argv[3]) if len(sys.argv) > 3 else 16
    seed = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    single = sys.argv[5:] == ["one"]
    sampler = one_estimate.ONE if single else bench.BY_NAME["ours"]
    problem = problems.ALL[name]()
    model = problem.model
    keys = jax.random.split(jax.random.key(seed), 2 + len(MULTIPLES))
    found = bench.warm(
        problem, keys[0], batch_size=batch_size, n_chains=N_CHAINS
    )
    step_size, friction = found.params
    data_passes = bench.predicted_passes(
        problem, found.states.position, keys[1]
    )
    spread = 1 / (np.asarray(problem.whitener()) ** 2).sum(1)
    every = 8 if model.dim > 300 else 1
    unit = 40 * every
    rows = []
    for key, multiple in zip(keys[2:], MULTIPLES, strict=True):
        h = step_size * multiple
        refresh = 4 * np.tanh(friction * h / 2) / h**2 * spread
        per_draw = (data_passes * model.n_data / batch_size + refresh).max()
        n_steps = int(np.ceil(draws * per_draw / N_CHAINS / 0.8 / unit)) * unit
        raw = bench.measure(
            problem,
            sampler,
            found.states,
            steps.ThermostatParams(h, friction),
            key,
            batch_size=batch_size,
            n_steps=n_steps,
            every=every,
        )
        short = bench.summarize(raw)
        excess = float(np.nanmean(raw["excess"]))
        limit = 0.41 * np.tanh(friction * h / 2)
        print(
            f"{name} x{multiple:<4g} h={h:.4g} pooled {short['pooled']:.4f}"
            f"({short['pooled_error']:.4f}), range {short['low']:.3f} to "
            f"{short['high']:.3f}, thermometer {short['thermometer']:.3f}, "
            f"excess over its limit {excess / limit:.3g}, effective "
            f"{short['effective']:.0f}, diverged {short['diverged']}, "
            f"{short['seconds']:.0f} s",
            flush=True,
        )
        rows.append((short, excess / limit))
    np.savez(
        problems.DATA
        / f"multiples_{name}_B{batch_size}{'_one' if single else ''}.npz",
        multiples=MULTIPLES,
        step_size=step_size,
        friction=friction,
        limit=found.limit,
        ratio=[row["ratio"] for row, _ in rows],
        error=[row["error"] for row, _ in rows],
        thermometer=[row["thermometer"] for row, _ in rows],
        diverged=[row["diverged"] for row, _ in rows],
        excess=[value for _, value in rows],
    )


if __name__ == "__main__":
    main()
