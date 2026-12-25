"""Every posterior variance at the automatic step, for one problem.

Usage: bands.py NAME [--draws 5000] [--batch-size 16] [--seed 1]
       [--max-passes P] [--samplers ours,sgnht]
A chain is long enough for the given number of draws of all chains together in
the most expensive direction, and lasts at least 100 relaxation times of the
slowest direction, unless this takes more than P passes. Writes
data/bands_NAME_B16_s1.npz with the block averages of our sampler and prints one
line per sampler.
"""

from __future__ import annotations

import argparse
import time

import jax
import numpy as np

import bench
import problems

N_CHAINS = 32


def arguments() -> argparse.Namespace:
    """Read the command line."""
    parser = argparse.ArgumentParser()
    parser.add_argument("name")
    parser.add_argument("--draws", type=float, default=5000.0)
    parser.add_argument("--batch-size", type=int, default=16)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--max-passes", type=float, default=np.inf)
    parser.add_argument("--samplers", default="")
    return parser.parse_args()


def main() -> None:
    """Run the warm-up once and all samplers at its step size."""
    options = arguments()
    name, seed = options.name, options.seed
    batch_size = options.batch_size
    wanted = options.samplers.split(",") if options.samplers else []
    problem = problems.ALL[name]()
    model = problem.model
    begin = time.time()
    keys = jax.random.split(jax.random.key(seed), 3 + len(bench.SAMPLERS))
    found = bench.warm(
        problem, keys[0], batch_size=batch_size, n_chains=N_CHAINS
    )
    step_size, friction = found.params
    print(
        f"{name}: D={model.dim} N={model.n_data} B={batch_size} "
        f"h={step_size:.4g} ({found.limit}), steps "
        f"{' '.join(f'{h:.3g}' for h in found.step_sizes)}, warm-up "
        f"{found.cost / N_CHAINS / model.n_data:.3g} passes per chain, "
        f"{time.time() - begin:.0f} s",
        flush=True,
    )
    noise = bench.mean_noise(model, found.states.position, batch_size, keys[1])
    # The refresh costs 4 tanh(gamma h / 2) / h^2 steps times the variance of a
    # direction, in addition to the price of the data.
    data_passes = bench.predicted_passes(
        problem, found.states.position, keys[2]
    )
    spread = 1 / (np.asarray(problem.whitener()) ** 2).sum(1)
    refresh_passes = (
        4
        * np.tanh(friction * step_size / 2)
        / step_size**2
        * spread
        * batch_size
        / model.n_data
    )
    relaxation = bench.relaxation_steps(
        data_passes, spread, found.params, model.n_data / batch_size
    )
    passes = float((data_passes + refresh_passes).max())
    per_draw = passes * model.n_data / batch_size
    # The whitened coordinates cost D^2 operations, so with many parameters
    # only every 64th position is used. The fastest direction of the access
    # data needs about 6,000 steps for one oscillation.
    every = 64 if model.dim > 300 else 1
    unit = 40 * every
    length = options.draws * per_draw / N_CHAINS / 0.8
    length = max(length, 100 * relaxation.max())
    length = min(length, options.max_passes * model.n_data / batch_size)
    n_steps = int(np.ceil(length / unit)) * unit
    print(
        f"  noise per coordinate {noise:.4g}, steps per draw about "
        f"{per_draw:.3g} ({passes:.3g} passes, data {data_passes.min():.3g} to "
        f"{data_passes.max():.3g}), relaxation at most "
        f"{relaxation.max():.3g} steps, {n_steps} steps",
        flush=True,
    )
    results = {}
    for number, sampler in enumerate(bench.SAMPLERS):
        if wanted and sampler.name not in wanted:
            continue
        numbers = (step_size, friction, noise)
        states = sampler.state(*found.states, *numbers)
        params = sampler.params(*numbers)
        raw = bench.measure(
            problem,
            sampler,
            states,
            params,
            keys[3 + number],
            batch_size=batch_size,
            n_steps=n_steps,
            every=every,
        )
        short = bench.summarize(raw, relaxation=relaxation)
        if sampler.name == "ours":
            results["ours_blocks"] = np.asarray(raw["means"], np.float32)
            results["steps_per_block"] = raw["steps_per_block"]
        print(
            f"  {sampler.name:9s} pooled {short['pooled']:.4f}"
            f"({short['pooled_error']:.4f}), range {short['low']:.3f} to "
            f"{short['high']:.3f}, error {np.median(short['error']):.3f}, "
            f"effective {short['effective']:.0f}, thermometer "
            f"{short['thermometer']:.3f}, diverged {short['diverged']}, "
            f"{short['seconds']:.0f} s",
            flush=True,
        )
        for key in (
            "ratio",
            "error",
            "steps_per_draw",
            "thermometer",
            "seconds",
            "diverged",
        ):
            results[f"{sampler.name}_{key}"] = short[key]
    np.savez(
        problems.DATA / f"bands_{name}_B{batch_size}_s{seed}.npz",
        step_size=step_size,
        friction=friction,
        noise=noise,
        n_steps=n_steps,
        n_chains=N_CHAINS,
        batch_size=batch_size,
        dim=model.dim,
        n_data=model.n_data,
        step_sizes=np.asarray(found.step_sizes),
        limit=found.limit,
        warm_up_cost=found.cost,
        data_passes=data_passes,
        refresh_passes=refresh_passes,
        relaxation_steps=relaxation,
        **results,
    )


if __name__ == "__main__":
    main()
