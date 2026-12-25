"""Critical noise of two published codes on a normal target, without fits.

The codes are the ray tracer and the HMC of one C file (raytrace.c). They share
the scheme: every step is either drift-kick-drift or kick-drift-kick, with equal
probability, and a kick that directly follows a kick reuses the last score. A
trajectory is a quarter turn of N steps h = pi / (2 N) with a fresh velocity,
and there is no Metropolis test. The target is N(0, I) in D dimensions. Every
evaluation of the score has new normal errors of variance sigma^2.

The critical noise sigma_c is the noise at which |x|^2 / 2, averaged over the
positions of the evaluations, is larger by 1 than without noise. In terms of the
excess variance b sigma^2 of a coordinate this means sigma_c^2 = 2 / (D b).
"""

from __future__ import annotations

import math

import numpy as np
import numpy.typing as npt

DIM = 10_000
SCHEME_FACTOR = 13 / 16

Matrix = npt.NDArray[np.float64]


def quarter_step(nominal: float) -> float:
    """Round a step so that a whole number of steps makes a quarter turn."""
    return math.pi / (2 * round(math.pi / (2 * nominal)))


def ray_critical_noise(step_size: float) -> float:
    """Predict the critical noise of the ray tracer, to leading order in h.

    Weak noise raises the temperature by D / (D - 1) sigma^2 h^2 / 12, times the
    factor 13 / 16 of the random scheme.

    Args:
        step_size: Step h.

    Returns:
        The standard deviation sigma_c per coordinate of the score.
    """
    excess = SCHEME_FACTOR * DIM / (DIM - 1) * step_size**2 / 12
    return math.sqrt(2 / (DIM * excess))


def hmc_critical_noise(n_steps: int) -> float:
    """Predict the critical noise of HMC from its exact second moments.

    Args:
        n_steps: Number N of steps of a quarter turn.

    Returns:
        The standard deviation sigma_c per coordinate of the score.
    """
    kept_end, kept_mean = _hmc_moments(n_steps, 1.0, 0.0, 0.0)
    heat_end, heat_mean = _hmc_moments(n_steps, 0.0, 0.0, 1.0)
    excess_end = heat_end / (1 - kept_end)
    excess = kept_mean * excess_end + heat_mean
    return math.sqrt(2 / (DIM * excess))


def _hmc_moments(
    n_steps: int, position: float, velocity: float, noise: float
) -> tuple[float, float]:
    """Propagate second moments through one trajectory, averaged over the coins.

    The moments of (x, v, z), where z is the noise of the last evaluation, are
    kept separately for the two possible types of the last step.

    Args:
        n_steps: Number N of steps of a quarter turn.
        position: Variance of x at the start.
        velocity: Variance of v at the start.
        noise: Variance sigma^2 of z.

    Returns:
        The mean square of x at the end, and its average over the evaluations.
    """
    step = math.pi / (2 * n_steps)
    half_drift, drift = _shear(0, 1, step / 2), _shear(0, 1, step)
    half_kick, kick = (_shear(1, 0, -a, a) for a in (step / 2, step))
    total = count = 0.0

    def evaluate(moments: Matrix, weight: float) -> Matrix:
        nonlocal total, count
        total += moments[0, 0]
        count += weight
        fresh = moments.copy()
        fresh[2], fresh[:, 2] = 0.0, 0.0
        fresh[2, 2] = noise * weight
        return fresh

    def move(moments: Matrix, *maps: Matrix) -> Matrix:
        for matrix in maps:
            moments = matrix @ moments @ matrix.T
        return moments

    empty = np.zeros((3, 3))
    after_drift, drift_weight = np.diag([position, velocity, 0.0]), 1.0
    after_kick, kick_weight = empty, 0.0
    for _ in range(n_steps):
        both, weight = after_drift + after_kick, drift_weight + kick_weight
        centered = evaluate(move(both / 2, half_drift), weight / 2)
        # A kick that follows a kick keeps the score of the last evaluation.
        begun = evaluate(after_drift / 2, drift_weight / 2) + after_kick / 2
        ended = evaluate(move(begun, half_kick, drift), weight / 2)
        after_drift = move(centered, kick, half_drift)
        after_kick = move(ended, half_kick)
        drift_weight = kick_weight = weight / 2
    return (after_drift + after_kick)[0, 0], total / count


def _shear(row: int, column: int, size: float, noise: float = 0.0) -> Matrix:
    """Build the matrix of a drift or a kick for the vector (x, v, z)."""
    matrix = np.eye(3)
    matrix[row, column] = size
    if noise:
        matrix[row, 2] = noise
    return matrix
