"""Runs for the figure `strong_noise`: autocorrelation times and friction.

The ray tracer runs without any refresh, so that the noise of the score is the
only source of friction. The targets are the normal law and a law with two modes
in every coordinate, both in 400 dimensions.

Usage: strong_noise_runs.py normal | modes
"""

from __future__ import annotations

import pathlib
import sys

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt
import rtsampler

import correlation_runs
import langevin_line
import limit_chain

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name
DIM = 400
FRICTIONS = (0.125, 0.25, 0.5, 1.0, 2.0, 4.0, 8.0)
MODE = 2.0
CHAINS = 16
BLOCKS = {"normal": 200, "modes": 30}
STEP = 0.05

Array = npt.NDArray[np.float64]


def step_for(friction: float) -> float:
    """Choose the step so that h and gamma_n h are at most 0.05."""
    return STEP / max(1.0, friction)


def normal_loss(x: jax.Array) -> jax.Array:
    """Loss of the standard normal law."""
    return x @ x / 2


def normal_start(key: jax.Array, shape: tuple[int, int]) -> jax.Array:
    """Draw from the standard normal law."""
    return jax.random.normal(key, shape)


def modes_potential(x: Array) -> Array:
    """Loss of one coordinate, up to a constant: half N(-2, 1), half N(2, 1)."""
    return x**2 / 2 - np.logaddexp(MODE * x, -MODE * x)


def modes_loss(x: jax.Array) -> jax.Array:
    """Loss of the law with two modes in every coordinate."""
    return x @ x / 2 - jnp.logaddexp(MODE * x, -MODE * x).sum()


def modes_start(key: jax.Array, shape: tuple[int, int]) -> jax.Array:
    """Draw from the law with two modes in every coordinate."""
    side, noise = jax.random.split(key)
    sign = jax.random.rademacher(side, shape, float)
    return MODE * sign + jax.random.normal(noise, shape)


def known_times(target: str, friction: float) -> list[float]:
    """Give the autocorrelation times of the Langevin equation."""
    if target == "normal":
        return [2 * friction, (1 + friction**2) / friction, friction]
    line = langevin_line.Line(modes_potential, 13.0, 80, 300)
    times = [
        line.time(lambda x: x, friction),
        line.time(lambda x: x**2, friction),
    ]
    return [*times, np.nan]


def main(target: str) -> None:
    """Measure the times and store the finished ones after every friction."""
    loss, start = {
        "normal": (normal_loss, normal_start),
        "modes": (modes_loss, modes_start),
    }[target]
    rows = []
    for number, friction in enumerate(FRICTIONS):
        known = known_times(target, friction)
        slow = max(2 / friction, friction)
        if target == "modes":
            slow = known[0] / 2
        setting = correlation_runs.Setting(
            step_size=step_for(friction),
            noise_friction=friction,
            refresh_friction=0.0,
            block_time=8 * slow,
            n_chains=CHAINS,
            n_blocks=BLOCKS[target],
            seed={"normal": 4000, "modes": 4010}[target] + number,
        )
        row = correlation_runs.measure(loss, start, DIM, setting)
        row["known"] = np.array(known)
        finite = np.full(3, np.nan)
        if target == "normal":
            finite = np.array(
                limit_chain.autocorrelation_times(setting.step_size, friction)
            )
        row["finite_step"] = finite
        rows.append(row)
        print(
            f"gamma {friction} h {setting.step_size} {row['seconds']:.0f} s "
            f"variance {row['variance']:.5f} bad {row['diverged']}"
        )
        names = ("first", "square", "radius")
        for name, line, exact in zip(names, known, finite):
            value, error = row[name]
            print(
                f"  {name} {value:.4f}({error:.4f}) Langevin {line:.4f} "
                f"z {(value - line) / error:+.2f}, limit chain {exact:.4f} "
                f"z {(value - exact) / error:+.2f}",
                flush=True,
            )
        np.savez(
            DATA / f"strong_noise_{target}.npz",
            package=PACKAGE,
            **{name: np.array([row[name] for row in rows]) for name in row},
        )


if __name__ == "__main__":
    main(sys.argv[1])
