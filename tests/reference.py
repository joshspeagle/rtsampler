# SPDX-License-Identifier: MIT
"""Independent versions of the kernels in plain NumPy.

They follow the formulas of the papers literally: (D, D) matrices instead of
Gram matrices, explicit inverses, loops over the data and over the steps. They
share no code with the package. The random numbers are arguments, so a test can
give the same numbers to both versions.

Conventions: x and v have the shape (D,). `rows_at(x)` returns the score
estimates -N grad L_i(x) of the batch as a (B, D) matrix, and h is the step per
coordinate.
"""

from collections.abc import Callable
import decimal

import numpy as np
from scipy import linalg

Rows = Callable[[np.ndarray], np.ndarray]


def kick(
    direction: np.ndarray, impulse: np.ndarray, digits: int = 420
) -> tuple[np.ndarray, float]:
    """Apply the exact kick with cosh and sinh in long decimal arithmetic.

    Z = cosh r + c sinh r and u' = (u + (sinh r + (cosh r - 1) c) e) / Z with
    the rapidity r = |impulse|, e = impulse / r and c = u . e.
    """
    with decimal.localcontext(prec=digits):
        start = [decimal.Decimal(float(value)) for value in direction]
        length = sum(value * value for value in start).sqrt()
        start = [value / length for value in start]
        push = [decimal.Decimal(float(value)) for value in impulse]
        rapidity = sum(value * value for value in push).sqrt()
        if rapidity == 0:
            return np.array(direction, float), 0.0
        target = [value / rapidity for value in push]
        cosine = sum(a * b for a, b in zip(start, target, strict=True))
        growth, decay = rapidity.exp(), (-rapidity).exp()
        cosh, sinh = (growth + decay) / 2, (growth - decay) / 2
        z = cosh + cosine * sinh
        along = sinh + (cosh - 1) * cosine
        turned = [
            (a + along * b) / z for a, b in zip(start, target, strict=True)
        ]
        return np.array([float(value) for value in turned]), float(z.ln())


def refresh_direction(
    direction: np.ndarray, strength: float, noise: np.ndarray
) -> np.ndarray:
    """Return (u + nu xi) / |u + nu xi|."""
    mixed = direction + strength * noise
    return mixed / np.sqrt(np.sum(mixed**2))


def scatter(rows: np.ndarray) -> np.ndarray:
    """Sum (g_j - g)(g_j - g)' over the rows, shape (D, D)."""
    mean = rows.mean(0)
    total = np.zeros((rows.shape[1], rows.shape[1]))
    for row in rows:
        total += np.outer(row - mean, row - mean)
    return total


def matrix_function(
    matrix: np.ndarray, function: Callable[[np.ndarray], np.ndarray]
) -> np.ndarray:
    """Apply a function to the eigenvalues of a symmetric matrix."""
    values, vectors = np.linalg.eigh(matrix)
    return vectors @ np.diag(function(values)) @ vectors.T


def half_covariances(
    rows: np.ndarray, step_size: float, factor: float = 1.0
) -> list[np.ndarray]:
    """Estimate the covariance of the noise of a kick from each half.

    Z_a = factor * 2 h^2 / (B (B - 2)) * sum_{j in a} (g_j - g_a)(g_j - g_a)'.
    """
    size = len(rows)
    scale = factor * 2 * step_size**2 / (size * (size - 2))
    return [
        scale * scatter(rows[: size // 2]),
        scale * scatter(rows[size // 2 :]),
    ]


def damping_matrix(
    rows: np.ndarray, step_size: float, factor: float = 1.0, cut: float = 1.5
) -> np.ndarray:
    """Return I - (X_1 + X_2) / 4 - (X_1 - X_2)^2 / 32."""
    first, second = (
        matrix_function(estimate, lambda values: np.minimum(values, cut))
        for estimate in half_covariances(rows, step_size, factor)
    )
    difference = first - second
    identity = np.eye(rows.shape[1])
    return identity - (first + second) / 4 - difference @ difference / 32


def thermometer(velocity: np.ndarray, rows: np.ndarray) -> float:
    """Return (v . n)^2 for the unit vector n along g_1 - g_2.

    The halves have the size B // 2, so an odd batch has one row left over.
    """
    half = len(rows) // 2
    normal = rows[:half].mean(0) - rows[half : 2 * half].mean(0)
    return float((velocity @ normal) ** 2 / (normal @ normal))


def ray_step(
    position: np.ndarray,
    direction: np.ndarray,
    step_size: float,
    strength: float,
    rows_at: Rows,
    noise: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, float]:
    """Make one step of the ray tracer.

    Returns:
        The new position, the new direction and the thermometer.
    """
    dim = len(position)
    arc = step_size * np.sqrt(dim)
    middle = position + arc / 2 * direction
    rows = rows_at(middle)
    turned, _ = kick(direction, arc / (dim - 1) * rows.mean(0))
    end = middle + arc / 2 * turned
    reading = thermometer(np.sqrt(dim) * direction, rows)
    return end, refresh_direction(turned, strength, noise), reading


def trajectory(
    position: np.ndarray,
    velocity: np.ndarray,
    step_size: float,
    n_steps: int,
    score_at: Callable[[np.ndarray, int], np.ndarray],
    loss: Callable[[np.ndarray], float],
    dynamics: str,
    scheme: str,
) -> tuple[np.ndarray, np.ndarray, float]:
    """Make K steps, each with its own kicks.

    Returns:
        The end point, the velocity there and the energy error W.
    """
    dim = len(position)
    speed = np.sqrt(dim)

    def push(
        velocity: np.ndarray, impulse: np.ndarray
    ) -> tuple[np.ndarray, float]:
        if dynamics == "hamiltonian":
            new = velocity + impulse
            return new, (new @ new - velocity @ velocity) / 2
        turned, log_z = kick(velocity / speed, speed / (dim - 1) * impulse)
        return speed * turned, (dim - 1) * log_z

    x, v, work = position, velocity, 0.0
    for index in range(n_steps):
        if scheme == "dkd":
            x = x + step_size / 2 * v
            v, gain = push(v, step_size * score_at(x, index))
            x = x + step_size / 2 * v
            work += gain
        else:
            v, gain = push(v, step_size / 2 * score_at(x, index))
            work += gain
            x = x + step_size * v
            v, gain = push(v, step_size / 2 * score_at(x, index))
            work += gain
    return x, v, work + loss(x) - loss(position)


def directional_step(
    position: np.ndarray,
    velocity: np.ndarray,
    step_size: float,
    friction: float,
    rows_at: Rows,
    noise: np.ndarray,
    factor: float = 1.0,
    damped: bool = True,
) -> tuple[np.ndarray, np.ndarray, float, float]:
    """Make one step of the directional thermostat.

    Returns:
        The new position, the new velocity, the thermometer and the mean excess
        of the largest eigenvalues over 3/2.
    """
    middle = position + step_size / 2 * velocity
    rows = rows_at(middle)
    damping, excess = np.eye(len(position)), 0.0
    if damped:
        damping = damping_matrix(rows, step_size, factor)
        for estimate in half_covariances(rows, step_size, factor):
            largest = np.linalg.eigvalsh(estimate)[-1]
            excess += max(largest - 1.5, 0.0) / 2
    kicked = damping @ velocity + step_size * rows.mean(0)
    end = middle + step_size / 2 * kicked
    kept = np.exp(-friction * step_size)
    refreshed = kept * kicked + np.sqrt(1 - kept**2) * noise
    return end, refreshed, thermometer(velocity, rows), excess


def batch_covariance(rows: np.ndarray) -> np.ndarray:
    """Estimate the covariance of the mean score, shape (D, D)."""
    return scatter(rows) / (len(rows) * (len(rows) - 1))


def sgld_step(
    position: np.ndarray, step_size: float, rows_at: Rows, noise: np.ndarray
) -> np.ndarray:
    """Return x + h^2 / 2 g + h xi."""
    score = rows_at(position).mean(0)
    return position + step_size**2 / 2 * score + step_size * noise


def sghmc_step(
    position: np.ndarray,
    velocity: np.ndarray,
    step_size: float,
    friction: float,
    noise_friction: float,
    rows_at: Rows,
    noise: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Make one step of SGHMC between two positions at mid-drift."""
    middle = position + step_size / 2 * velocity
    variance = 2 * (friction - noise_friction) * step_size
    new = (1 - friction * step_size) * velocity
    new = new + step_size * rows_at(middle).mean(0) + np.sqrt(variance) * noise
    return middle + step_size / 2 * new, new


def friction_step(
    velocity: np.ndarray,
    friction: float,
    added: float,
    time: float,
    noise: np.ndarray,
) -> np.ndarray:
    """Solve dv = -xi v dt + sqrt(2 A) dW over a time."""
    if friction == 0:
        return velocity + np.sqrt(2 * added * time) * noise
    kept = np.exp(-friction * time)
    return kept * velocity + np.sqrt(added * (1 - kept**2) / friction) * noise


def sgnht_step(
    position: np.ndarray,
    velocity: np.ndarray,
    friction: float,
    step_size: float,
    added: float,
    rows_at: Rows,
    noise: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, float]:
    """Make one step of the symmetric SGNHT, from a kick to the next one."""
    dim = len(position)
    v = velocity + step_size * rows_at(position).mean(0)
    x = position + step_size / 2 * v
    xi = friction + step_size / 2 * (np.sum(v**2) / dim - 1)
    v = friction_step(v, xi, added, step_size, noise)
    xi = xi + step_size / 2 * (np.sum(v**2) / dim - 1)
    return x + step_size / 2 * v, v, xi


def mccadl_step(
    position: np.ndarray,
    velocity: np.ndarray,
    friction: float,
    step_size: float,
    added: float,
    rows_at: Rows,
    noise: np.ndarray,
) -> tuple[np.ndarray, np.ndarray, float]:
    """Make one step of the scheme BAODCDOAB, from a kick to the next one.

    The noise has the shape (2, D), one row for each half step of friction.
    """
    dim = len(position)
    rows = rows_at(position)
    v = velocity + step_size * rows.mean(0)
    x = position + step_size / 2 * v
    v = friction_step(v, friction, added, step_size / 2, noise[0])
    xi = friction + step_size / 2 * (np.sum(v**2) / dim - 1)
    v = linalg.expm(-(step_size**2) / 2 * batch_covariance(rows)) @ v
    xi = xi + step_size / 2 * (np.sum(v**2) / dim - 1)
    v = friction_step(v, xi, added, step_size / 2, noise[1])
    return x + step_size / 2 * v, v, xi


def nogin_step(
    position: np.ndarray,
    velocity: np.ndarray,
    step_size: float,
    friction: float,
    rows_at: Rows,
    noise: np.ndarray,
) -> tuple[np.ndarray, np.ndarray]:
    """Make one step of NOGIN with lambda^2 = tanh(gamma h / 2)."""
    middle = position + step_size / 2 * velocity
    rows = rows_at(middle)
    identity = np.eye(len(position))
    strength = np.sqrt(np.tanh(friction * step_size / 2))
    half_kick = step_size / 2 * rows.mean(0) + strength * noise
    total = strength**2 * identity + step_size**2 / 4 * batch_covariance(rows)
    v = velocity + half_kick
    v = (identity - total) @ np.linalg.inv(identity + total) @ v
    v = v + half_kick
    return middle + step_size / 2 * v, v


def nc_sglm_step(
    position: np.ndarray, step_size: float, rows_at: Rows, noise: np.ndarray
) -> tuple[np.ndarray, np.ndarray]:
    """Make one step of the noise-corrected Leimkuhler-Matthews scheme.

    Returns:
        The new state and the recorded position.
    """
    time = step_size**2 / 2
    record = position + np.sqrt(time / 2) * noise
    corrector = matrix_function(
        np.eye(len(position)) - time / 2 * batch_covariance(rows_at(position)),
        lambda values: np.sqrt(np.maximum(values, 0.0)),
    )
    score = rows_at(record).mean(0)
    new = position + time * score + np.sqrt(2 * time) * corrector @ noise
    return new, record
