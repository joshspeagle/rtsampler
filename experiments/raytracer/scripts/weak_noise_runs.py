"""Runs for the figure `weak_noise`: shifts of expectations and variances.

Every number is the difference between two runs, with and without noise in the
score, that share their starts and all other random numbers. Standard errors
come from the spread of long blocks.

Usage: weak_noise_runs.py shifts | variances
"""

from __future__ import annotations

from collections.abc import Callable
import math
import pathlib
import sys
import time

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt
import rtsampler
from rtsampler import baselines
from rtsampler import chains
from rtsampler import core
from rtsampler import steps

import normal_noise
import weak_noise_targets

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

# Standard deviation of the noise in both panels. It raises the temperature of
# the ray tracer by h^2.
SIGMA = math.sqrt(12.0)

# (a) A temperature rise of about 1% for four targets.
STEP = 0.1
LENGTH = 15
CHAINS = 1000
BLOCK = 50
BLOCKS = 40

# (b) Excess variance of a standard normal target in 1000 dimensions. The step
# is a quarter turn over the length. Budgets are pairs (chains, blocks).
DIM = 1000
LENGTHS = (32, 16, 8, 4)
FRICTION = 1.0
BUDGETS = {
    "ray": (32, 100),
    "hmc": (8, 20),
    "langevin": (2, 20),
    "sghmc": (8, 20),
}

Array = npt.NDArray[np.float64]
Setup = tuple[Callable[[core.Model], core.Step], object, object, Callable, int]


def paired(
    setup: Setup,
    model: Callable[[float], core.Model],
    sigma: float,
    key: jax.Array,
    n_blocks: int,
    observe: Callable[[jax.Array], jax.Array],
) -> tuple[Array, bool]:
    """Run a sampler with and without noise from the same random numbers.

    Args:
        setup: Builder of the kernel, starting states, parameters, inputs, and
            the number of iterations in a block.
        model: Maps the standard deviation of the noise to a model.
        sigma: Standard deviation of the noise.
        key: Random key of both runs.
        n_blocks: Number of blocks that are kept. One more goes before them.
        observe: Function of the position with the shape (Q,).

    Returns:
        Block averages without and with noise, shape (2, C, n_blocks, Q), and
        whether any chain diverged.
    """
    build, states, params, inputs, block = setup
    results = []
    bad = False
    for level in (0.0, sigma):
        _, trace = chains.run_chains(
            build(model(level)),
            states,
            params,
            inputs,
            key,
            (n_blocks + 1) * block,
            observe=observe,
            thin=block,
            average=True,
            block_length=block,
        )
        results.append(trace.draws[:, 1:])
        bad = bad or bool(trace.diverged.any())
    return np.stack(results), bad


def moving(dynamics: str) -> Callable[[core.Model], core.Step]:
    """Build trajectories without a test at constant or free speed."""
    return lambda model: steps.trajectory(
        model, dynamics=dynamics, test=False, full_gradient=False
    )


def reference(
    target: weak_noise_targets.Target, key: jax.Array
) -> tuple[Array, Array]:
    """Estimate E f, E f^2 and Cov(f, L) with a Metropolis test.

    Args:
        target: The target.
        key: Random key.

    Returns:
        The moments and their standard errors, both with the shape (3, 5).
    """
    model = core.Model(target.dim, 1, target.loss, lambda *_: None)
    start_key, run_key = jax.random.split(key)
    _, trace = chains.run_chains(
        steps.trajectory(model),
        target.start(start_key, CHAINS),
        steps.TrajectoryParams(STEP),
        lambda _, n: steps.TrajectoryInputs(jnp.full(n, LENGTH)),
        run_key,
        22 * BLOCK,
        observe=weak_noise_targets.functions(target),
        block_length=BLOCK,
    )
    draws = trace.draws[:, 2 * BLOCK :]
    mean = draws.mean((0, 1))
    parts = [
        draws.mean(1),
        (draws**2).mean(1),
        ((draws - mean) * (draws[..., :1] - mean[0])).mean(1),
    ]
    values = np.stack([part.mean(0) for part in parts])
    errors = np.stack([part.std(0, ddof=1) for part in parts])
    return values, errors / math.sqrt(CHAINS)


def shifts() -> None:
    """Measure the shifts of five expectations for the four targets."""
    for number, (name, build) in enumerate(weak_noise_targets.TARGETS.items()):
        begin = time.time()
        target = build()
        start_key, run_key, reference_key = jax.random.split(
            jax.random.key(3000 + number), 3
        )
        moments, errors = target.moments, np.zeros((3, 5))
        if moments is None:
            moments, errors = reference(target, reference_key)
        setup = (
            moving("constant_speed"),
            target.start(start_key, CHAINS),
            steps.TrajectoryParams(STEP),
            normal_noise.trajectory_words(LENGTH),
            BLOCK,
        )
        draws, bad = paired(
            setup,
            lambda sigma, t=target: normal_noise.noisy_model(
                t.dim, t.loss, sigma
            ),
            SIGMA,
            run_key,
            BLOCKS,
            weak_noise_targets.functions(target),
        )
        means = draws.mean(2)
        change = means[1] - means[0]
        rise = target.dim / (target.dim - 1) * SIGMA**2 * STEP**2 / 12
        spread = np.sqrt(moments[1] - moments[0] ** 2)
        shift = change.mean(0) / spread
        error = change.std(0, ddof=1) / math.sqrt(CHAINS) / spread
        known = rise * moments[2] / spread
        noise_free = (means[0].mean(0) - moments[0]) / spread
        seconds = time.time() - begin
        np.savez(
            DATA / f"weak_noise_shift_{name}.npz",
            label=target.name,
            shift=shift,
            error=error,
            known=known,
            known_error=rise * errors[2] / spread,
            noise_free=noise_free,
            temperature_rise=rise,
            step=STEP,
            sigma=SIGMA,
            steps_per_trajectory=LENGTH,
            chains=CHAINS,
            trajectories=BLOCK * BLOCKS,
            seed=3000 + number,
            package=PACKAGE,
            seconds=seconds,
            diverged=bad,
        )
        print(f"{target.name}: eta {rise:.5f}, {seconds:.0f} s, bad {bad}")
        for row in zip(shift, error, known, (shift - known) / error):
            print("  shift %+.5f(%.5f) known %+.5f z %+.2f" % row, flush=True)


def arrange(sampler: str, length: int, key: jax.Array) -> Setup:
    """Prepare a sampler for the standard normal target.

    Args:
        sampler: Key of `BUDGETS`.
        length: Number K of steps in a quarter turn.
        key: Random key of the starting states.

    Returns:
        The setup for `paired`. The states start in equilibrium.
    """
    step = math.pi / (2 * length)
    keys = jax.random.split(key)
    shape = BUDGETS[sampler][0], DIM
    states = jax.random.normal(keys[0], shape)
    if sampler in ("ray", "hmc"):
        dynamics = {"ray": "constant_speed", "hmc": "hamiltonian"}[sampler]
        words = normal_noise.trajectory_words(length)
        params = steps.TrajectoryParams(step)
        return moving(dynamics), states, params, words, 25
    words = normal_noise.noise_words
    if sampler == "langevin":
        block = round(40 / step**2)
        params = baselines.OverdampedParams(step)
        return baselines.sgld, states, params, words, block
    states = steps.ThermostatState(states, jax.random.normal(keys[1], shape))
    params = baselines.SghmcParams(step, FRICTION, 0.0)
    return baselines.sghmc, states, params, words, round(40 / step)


def variances() -> None:
    """Measure the excess variance of four samplers at four step sizes."""
    rows = []
    for length in LENGTHS:
        for sampler, (n_chains, n_blocks) in BUDGETS.items():
            begin = time.time()
            seed = 3010 + len(rows)
            start_key, run_key = jax.random.split(jax.random.key(seed))
            setup = arrange(sampler, length, start_key)
            draws, bad = paired(
                setup,
                lambda sigma: normal_noise.noisy_model(
                    DIM, lambda x: x @ x / 2, sigma
                ),
                SIGMA,
                run_key,
                n_blocks,
                lambda x: x @ x / DIM,
            )
            change = (draws[1] - draws[0]).ravel()
            row = {
                "sampler": sampler,
                "length": length,
                "step": math.pi / (2 * length),
                "excess": change.mean(),
                "error": change.std(ddof=1) / math.sqrt(change.size),
                "noise_free": draws[0].mean(),
                "chains": n_chains,
                "iterations": n_blocks * setup[-1],
                "seed": seed,
                "seconds": time.time() - begin,
                "diverged": bad,
            }
            rows.append(row)
            print(row, flush=True)
    np.savez(
        DATA / "weak_noise_variance.npz",
        dim=DIM,
        sigma=SIGMA,
        friction=FRICTION,
        package=PACKAGE,
        **{name: np.array([row[name] for row in rows]) for name in rows[0]},
    )


if __name__ == "__main__":
    {"shifts": shifts, "variances": variances}[sys.argv[1]]()
