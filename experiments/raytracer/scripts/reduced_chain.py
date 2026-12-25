"""The noisy ray tracer on N(0, I) in four numbers, exact in every dimension.

The target and the noise do not change under rotations. Therefore the products
|x|^2, x.v and the coordinates x_1, v_1 form a Markov chain of their own for
every D >= 4. One step costs the same in all dimensions, so long reference runs
are cheap. This module shares no code with the kernels of `rtsampler`.

Usage: reduced_chain.py
"""

from __future__ import annotations

import math
import pathlib
import time

import numpy as np
import numpy.typing as npt

import correlation_runs
import strong_noise_runs

CHAINS = 10_000
BLOCKS = 50
RUNS = (
    (100, 0.125),
    (400, 0.125),
    (1600, 0.125),
    (400, 0.25),
    (400, 0.5),
    (400, 1.0),
)

Array = npt.NDArray[np.float64]


def step(
    state: tuple[Array, Array, Array, Array],
    dim: int,
    step_size: float,
    sigma: float,
    rng: np.random.Generator,
) -> tuple[Array, Array, Array, Array]:
    """Make one step: half a drift, the exact kick, half a drift.

    Args:
        state: The products |x|^2 and x.v and the coordinates x_1 and v_1, each
            with the shape (C,).
        dim: Number D of coordinates.
        step_size: Step h.
        sigma: Standard deviation of the noise in every coordinate.
        rng: Generator.

    Returns:
        The new state. The length of v is sqrt(D) in all steps.
    """
    square, product, first, speed = state
    half = step_size / 2
    square = square + step_size * product + half**2 * dim
    product = product + half * dim
    first = first + half * speed

    # Products of the noise with x, v and e_1 from the factor of their Gram
    # matrix, and the squared length of the noise.
    normal = rng.standard_normal((3, first.size))
    rest = rng.chisquare(dim - 3, first.size)
    root = np.sqrt(square)
    lower = product / root
    height = np.sqrt(dim - lower**2)
    a, b = first / root, 0.0
    b = (speed - lower * a) / height
    c = np.sqrt(np.maximum(1 - a**2 - b**2, 0.0))
    noise_x = root * normal[0]
    noise_v = lower * normal[0] + height * normal[1]
    noise_first = a * normal[0] + b * normal[1] + c * normal[2]
    noise_square = (normal**2).sum(0) + rest

    # The score is -x + sigma zeta.
    length = np.sqrt(square - 2 * sigma * noise_x + sigma**2 * noise_square)
    cosine = (-product + sigma * noise_v) / (length * math.sqrt(dim))
    rapidity = step_size * math.sqrt(dim) / (dim - 1) * length
    sinh, cosh = np.sinh(rapidity), np.cosh(rapidity)
    push = math.sqrt(dim) * (sinh + cosine * (cosh - 1)) / length
    scale = cosh + cosine * sinh
    product = (product + push * (sigma * noise_x - square)) / scale
    speed = (speed + push * (sigma * noise_first - first)) / scale

    square = square + step_size * product + half**2 * dim
    return square, product + half * dim, first + half * speed, speed


def reference(dim: int, friction: float, seed: int) -> dict[str, object]:
    """Measure the autocorrelation times of x_1, x_1^2 and |x|^2.

    Args:
        dim: Number D of coordinates.
        friction: Noise friction gamma_n. There is no refresh.
        seed: Seed of the run.

    Returns:
        The times in units of time with their errors, each with the shape (2,),
        and a description of the run.
    """
    begin = time.time()
    rng = np.random.default_rng(seed)
    step_size = strong_noise_runs.step_for(friction)
    sigma = math.sqrt(2 * friction / step_size)
    length = round(8 * max(2 / friction, friction) / step_size)
    x = rng.standard_normal((2, CHAINS))
    v = rng.standard_normal((2, CHAINS))
    # Axis 0 is e_1. The other coordinates of x lie on axis 1.
    rest = np.sqrt(rng.chisquare(dim - 1, CHAINS))
    v_length = np.sqrt((v**2).sum(0) + rng.chisquare(dim - 2, CHAINS))
    v = v * math.sqrt(dim) / v_length
    state = x[0] ** 2 + rest**2, x[0] * v[0] + rest * v[1], x[0], v[0]
    means = np.zeros((5, CHAINS, BLOCKS + 1))
    for block in range(BLOCKS + 1):
        for _ in range(length):
            state = step(state, dim, step_size, sigma, rng)
            radius, first = state[0] / dim, state[2]
            means[:, :, block] += (
                first,
                first**2,
                first**4,
                radius,
                radius**2,
            )
    means = means[:, :, 1:] / length
    first, square, fourth, radius, wide = means
    second, center = square.mean(), radius.mean()
    estimates = {
        "first": (first, second),
        "square": (square - second, fourth.mean() - second**2),
        "radius": (radius - center, wide.mean() - center**2),
    }
    times = {
        name: step_size
        * correlation_runs.block_estimate(value[..., None], length, variance)
        for name, (value, variance) in estimates.items()
    }
    return times | {
        "dim": dim,
        "friction": friction,
        "step": step_size,
        "variance": center,
        "seed": seed,
        "seconds": time.time() - begin,
    }


def main() -> None:
    """Run all settings and store the reference times."""
    rows = []
    for number, (dim, friction) in enumerate(RUNS):
        row = reference(dim, friction, 4030 + number)
        rows.append(row)
        text = " ".join(
            f"{name} {row[name][0]:.4f}({row[name][1]:.4f})"
            for name in ("first", "square", "radius")
        )
        print(
            f"D {dim} gamma_n {friction} h {row['step']} {text} variance "
            f"{row['variance']:.5f} {row['seconds']:.0f} s",
            flush=True,
        )
    np.savez(
        pathlib.Path(strong_noise_runs.DATA) / "strong_noise_reference.npz",
        chains=CHAINS,
        blocks=BLOCKS,
        **{name: np.array([row[name] for row in rows]) for name in rows[0]},
    )


if __name__ == "__main__":
    main()
