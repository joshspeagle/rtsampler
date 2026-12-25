"""Why the variances of mCCAdL and NOGIN are too large in many directions.

Usage: second_batch.py [posterior]
Both samplers take the friction from the batch that also gives the kick. The
fluctuations of this friction heat the chain, and its correlation with the kick
shifts the posterior means if the gradients are skewed. The script separates
the two effects. It runs both samplers at our automatic step once as they are
and once with the friction from a second, independent batch. The second version
has the same fluctuations and no correlation. The chains start at independent
draws of the posterior. Writes data/second_batch_NAME.npz and, for the
simulated logistic regression, numbers/second_batch.tex.
"""

# The two kernels repeat those of `baselines` and use its private helpers.
# ruff: noqa: SLF001

from __future__ import annotations

import pathlib
import sys
import time

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import baselines
from rtsampler import core
from rtsampler import kicks
from rtsampler import steps

import bench
import problems

ROOT = pathlib.Path(__file__).resolve().parent.parent
BATCH_SIZE = 16
N_CHAINS, N_STEPS, N_BLOCKS, BURN_IN = 32, 14_000, 20, 4
SEED = 99
SAMPLERS = ("mccadl", "nogin")


def another(
    model: core.Model, position: jax.Array, indices: jax.Array, key: jax.Array
) -> core.Batch:
    """Return an independent batch of the same size at the same position."""
    chosen = jax.random.randint(
        jax.random.fold_in(key, 1), indices.shape, 0, model.n_data
    )
    return model.batch(position, chosen)


def nogin(model: core.Model) -> core.Step:
    """Build `baselines.nogin` with the friction from a second batch."""

    def step(
        state: steps.ThermostatState,
        params: steps.ThermostatParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[steps.ThermostatState, core.Info]:
        step_size, friction = params
        midpoint = state.position + step_size / 2 * state.velocity
        batch = model.batch(midpoint, indices)
        added = jnp.tanh(friction * step_size / 2)
        noise = jax.random.normal(key, midpoint.shape, midpoint.dtype)
        push = step_size / 2 * kicks.mean_score(batch)
        push = push + jnp.sqrt(added) * noise
        velocity = push + baselines._apply_to_covariance(
            another(model, midpoint, indices, key),
            state.velocity + push,
            step_size**2,
            lambda z: (1 - added - z / 4) / (1 + added + z / 4),
        )
        position = midpoint + step_size / 2 * velocity
        info = core.Info(position, indices.size)
        return steps.ThermostatState(position, velocity), info

    return step


def mccadl(model: core.Model) -> core.Step:
    """Build `baselines.mccadl` with the friction from a second batch."""

    def step(
        state: baselines.NoseHooverState,
        params: baselines.NoseHooverParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[baselines.NoseHooverState, core.Info]:
        step_size, added = params
        half = step_size / 2
        first_key, second_key = jax.random.split(key)
        batch = model.batch(state.position, indices)
        other = another(model, state.position, indices, key)
        velocity = state.velocity + step_size * kicks.mean_score(batch)
        position = state.position + half * velocity
        velocity = baselines._rub(
            first_key, velocity, state.friction, added, half
        )
        friction = state.friction + half * baselines._heat(velocity, model.dim)
        velocity = baselines._apply_to_covariance(
            other, velocity, step_size**2, lambda z: jnp.exp(-z / 2)
        )
        friction = friction + half * baselines._heat(velocity, model.dim)
        velocity = baselines._rub(second_key, velocity, friction, added, half)
        position = position + half * velocity
        info = core.Info(position, indices.size)
        return baselines.NoseHooverState(position, velocity, friction), info

    return step


def posterior_draws(
    problem: problems.Problem, name: str, rng: np.random.Generator
) -> np.ndarray:
    """Return independent draws of the posterior, shape (N_CHAINS, D)."""
    files = sorted((problems.DATA / "chains").glob(f"{name}_[0-9].npz"))
    if files:
        draws = np.concatenate([np.load(file)["draws"] for file in files])
        return draws[rng.choice(len(draws), N_CHAINS, replace=False)]
    root = np.linalg.cholesky(np.asarray(problem.covariance))
    normal = rng.standard_normal((N_CHAINS, problem.model.dim))
    return np.asarray(problem.mean) + normal @ root.T


def run(
    problem: problems.Problem,
    name: str,
    which: str,
    independent: bool,
    settings: dict[str, float],
) -> dict[str, np.ndarray]:
    """Run a sampler and return its ratios and shifts along the axes.

    Returns:
        `ratio` is the mean square distance from the true mean over the true
        variance, and `shift` is the error of the mean in posterior standard
        deviations, both with the shape (D,). The errors are standard errors
        from the scatter of the chains.
    """
    rng = np.random.default_rng(7)
    start = jnp.asarray(posterior_draws(problem, name, rng))
    velocity = jnp.asarray(rng.standard_normal(start.shape))
    sampler = bench.BY_NAME[which]
    if independent:
        sampler = sampler._replace(
            kernel={"nogin": nogin, "mccadl": mccadl}[which]
        )
    numbers = settings["step_size"], settings["friction"], settings["noise"]
    raw = bench.measure(
        problem,
        sampler,
        sampler.state(start, velocity, *numbers),
        sampler.params(*numbers),
        jax.random.key(SEED),
        batch_size=BATCH_SIZE,
        n_steps=N_STEPS,
        n_blocks=N_BLOCKS,
    )
    means = np.asarray(raw["means"])[:, BURN_IN:].mean(1)
    squares = np.asarray(raw["squares"])[:, BURN_IN:].mean(1)
    return {
        "ratio": squares.mean(0),
        "shift": means.mean(0),
        "shift_error": means.std(0, ddof=1) / N_CHAINS**0.5,
        "pooled_error": np.array(squares.mean(1).std(ddof=1) / N_CHAINS**0.5),
    }


def main() -> None:
    """Run all four versions, store them and write the macros."""
    name = sys.argv[1] if len(sys.argv) > 1 else "binary"
    problem = problems.ALL[name]()
    stored = np.load(problems.DATA / f"bands_{name}_B{BATCH_SIZE}_s1.npz")
    settings = {k: float(stored[k]) for k in ("step_size", "friction", "noise")}
    arrays, macros = {}, {}
    for which in SAMPLERS:
        worst = int(np.argmax(stored[f"{which}_ratio"]))
        for version, independent in (("same", False), ("second", True)):
            begin = time.time()
            found = run(problem, name, which, independent, settings)
            arrays |= {f"{which}_{version}_{k}": v for k, v in found.items()}
            print(
                f"{name} {which}, friction from {version} batch: mean ratio "
                f"{found['ratio'].mean():.3f}({found['pooled_error']:.3f}), "
                f"largest {found['ratio'].max():.2f}, along axis {worst} ratio "
                f"{found['ratio'][worst]:.2f} and shift "
                f"{found['shift'][worst]:.2f}({found['shift_error'][worst]:.2f})"
                f", stored mean ratio {stored[f'{which}_ratio'].mean():.3f}, "
                f"{time.time() - begin:.0f} s",
                flush=True,
            )
        title = which.capitalize()
        shift = arrays[f"{which}_same_shift"][worst]
        macros[f"Shift{title}"] = f"{abs(shift):.1f}"
        excess = arrays[f"{which}_second_ratio"].mean() - 1
        macros[f"Excess{title}"] = f"{100 * excess:.0f}"
        macros[f"Largest{title}"] = (
            f"{arrays[f'{which}_second_ratio'].max():.2f}"
        )
    np.savez(problems.DATA / f"second_batch_{name}.npz", **arrays)
    if name != "binary":
        return
    text = ["% Written by scripts/second_batch.py. Do not edit."]
    text += [f"\\newcommand{{\\Second{k}}}{{{v}}}" for k, v in macros.items()]
    path = ROOT / "numbers" / "second_batch.tex"
    path.write_text("\n".join(text) + "\n", encoding="utf-8")
    print("\n".join(text))


if __name__ == "__main__":
    main()
