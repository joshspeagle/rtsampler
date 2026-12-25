r"""The noisy ray tracer on N(0, I) in the limit of many dimensions.

At a fixed step size h the chain has a limit as D grows. The scaled products
R = |x|^2 / D and Q = x.v / D follow a map without randomness, and a single
coordinate (x_1, v_1) follows a linear recursion with normal noise, whose
coefficients depend on (R, Q). At the next order, sqrt(D) times the deviations
of (R, Q) follow a linear recursion too. All stationary laws and
autocorrelation times are therefore solutions of small linear systems.

One step is half a drift, the exact kick by the score -x + sigma zeta, half a
drift, and a partial refresh of the friction gamma_r. The velocity v = sqrt(D) u
has the length sqrt(D), and time is the number of steps times h.
"""

from __future__ import annotations

from collections.abc import Callable
import math
from typing import NamedTuple

import numpy as np
import numpy.typing as npt

Array = npt.NDArray[np.float64]

# The last corrections of the Newton iterations stall at rounding errors of the
# order 1e-16 sigma^2, which is 7e-13 for the largest noise in use.
TOLERANCE = 1e-11


class Kick(NamedTuple):
    """Coefficients of the kick v' = (v + push g) / scale.

    Attributes:
        push: Weight of the noisy score g.
        scale: The factor Z that restores the length of the velocity.
    """

    push: float
    scale: float


def _kick(step_size: float, length: float, slope: float) -> Kick:
    """Solve the kick for a score of the given length.

    Args:
        step_size: Step h.
        length: Length |g| / sqrt(D) of the noisy score.
        slope: The product g.v / D.

    Returns:
        The coefficients.
    """
    rapidity = step_size * length
    cosine = slope / length
    along = math.sinh(rapidity) + cosine * (math.cosh(rapidity) - 1)
    scale = math.cosh(rapidity) + cosine * math.sinh(rapidity)
    return Kick(along / length, scale)


def bulk_step(
    bulk: Array,
    step_size: float,
    noise_variance: float,
    refresh_friction: float = 0.0,
    disturbance: Array | None = None,
) -> Array:
    """Advance (R, Q) by one step.

    Args:
        bulk: The products (|x|^2, x.v) / D, shape (2,).
        step_size: Step h.
        noise_variance: Variance sigma^2 of the errors of the score.
        refresh_friction: Friction gamma_r of the partial refresh.
        disturbance: Deviations from the limit of (zeta.v, zeta.y, |zeta|^2,
            xi.v', xi.x', |xi|^2) / D with the midpoint y and the noise xi of
            the refresh, shape (6,). The default is zero.

    Returns:
        The new products, shape (2,).
    """
    noise = np.zeros(6) if disturbance is None else disturbance
    sigma = math.sqrt(noise_variance)
    middle = bulk[0] + step_size * bulk[1] + step_size**2 / 4
    radial = bulk[1] + step_size / 2
    square = middle - 2 * sigma * noise[1] + noise_variance * (1 + noise[2])
    kick = _kick(step_size, math.sqrt(square), -radial + sigma * noise[0])
    radial = (radial + kick.push * (-middle + sigma * noise[1])) / kick.scale
    radius = middle + step_size * radial + step_size**2 / 4
    radial = radial + step_size / 2
    mixed = math.sqrt(2 * refresh_friction * step_size)
    length = 1 + 2 * mixed * noise[3] + mixed**2 * (1 + noise[5])
    return np.array([radius, (radial + mixed * noise[4]) / math.sqrt(length)])


def stationary_bulk(
    step_size: float, noise_variance: float, refresh_friction: float = 0.0
) -> Array:
    """Find the fixed point of `bulk_step`, shape (2,).

    Args:
        step_size: Step h.
        noise_variance: Variance sigma^2 of the errors of the score.
        refresh_friction: Friction gamma_r of the partial refresh.

    Returns:
        The products (R, Q) in equilibrium.
    """

    def advance(point: Array) -> Array:
        return bulk_step(point, step_size, noise_variance, refresh_friction)

    bulk = np.array([1.0, 0.0])
    for _ in range(50):
        slopes = _slopes(advance, bulk)
        change = np.linalg.solve(np.eye(2) - slopes, advance(bulk) - bulk)
        bulk = bulk + change
        if np.abs(change).max() < TOLERANCE:
            return bulk
    raise RuntimeError(f"no fixed point: {step_size=}, {noise_variance=}")


def _slopes(
    function: Callable[[Array], Array], point: Array, size: float = 1e-5
) -> Array:
    """Differentiate a function of a vector by central differences."""
    columns = []
    for unit in np.eye(point.size):
        up, down = function(point + size * unit), function(point - size * unit)
        columns.append((up - down) / (2 * size))
    return np.stack(columns, axis=1)


def coordinate_recursion(
    step_size: float, noise_variance: float, refresh_friction: float = 0.0
) -> tuple[Array, Array]:
    """Build the recursion of a coordinate in equilibrium.

    Args:
        step_size: Step h.
        noise_variance: Variance sigma^2 of the errors of the score.
        refresh_friction: Friction gamma_r of the partial refresh.

    Returns:
        The matrix M and the noise covariance C, both of shape (2, 2), of
        (x_1, v_1)' = M (x_1, v_1) + noise.
    """
    bulk = stationary_bulk(step_size, noise_variance, refresh_friction)
    middle = bulk[0] + step_size * bulk[1] + step_size**2 / 4
    length = math.sqrt(middle + noise_variance)
    push, scale = _kick(step_size, length, -bulk[1] - step_size / 2)
    drift = np.array([[1.0, step_size / 2], [0.0, 1.0]])
    kick = np.array([[1.0, 0.0], [-push / scale, 1 / scale]])
    kept = 1 / math.sqrt(1 + 2 * refresh_friction * step_size)
    refresh = np.diag([1.0, kept])
    matrix = refresh @ drift @ kick @ drift
    kicked = refresh @ drift @ np.array([0.0, push / scale])
    noise = noise_variance * np.outer(kicked, kicked)
    noise[1, 1] += 1 - kept**2
    return matrix, noise


def _stationary_covariance(matrix: Array, noise: Array) -> Array:
    """Solve S = M S M' + C."""
    size = matrix.shape[0]
    system = np.eye(size**2) - np.kron(matrix, matrix)
    return np.linalg.solve(system, noise.ravel()).reshape(size, size)


def _total_correlation(matrix: Array, start: Array) -> float:
    """Sum 1 + 2 (rho_1 + rho_2 + ...) for rho_k = (M^k s)_1 / s_1."""
    later = np.linalg.solve(np.eye(start.size) - matrix, matrix @ start)
    return float(1 + 2 * later[0] / start[0])


def autocorrelation_times(
    step_size: float, noise_friction: float, refresh_friction: float = 0.0
) -> tuple[float, float, float]:
    """Give the autocorrelation times of x_1, x_1^2 and |x|^2.

    Args:
        step_size: Step h.
        noise_friction: Friction gamma_n = sigma^2 h / 2.
        refresh_friction: Friction gamma_r of the partial refresh.

    Returns:
        The three integrated autocorrelation times in units of time. As h goes
        to zero they tend to 2 g, (1 + g^2) / g and g for the total friction g.
    """
    noise_variance = 2 * noise_friction / step_size
    settings = step_size, noise_variance, refresh_friction
    matrix, noise = coordinate_recursion(*settings)
    covariance = _stationary_covariance(matrix, noise)
    first = _total_correlation(matrix, covariance[:, 0])
    # A normal coordinate has corr(x^2, x_k^2) = rho_k^2.
    column = covariance[:, 0]
    squared = np.kron(matrix, matrix)
    square = _total_correlation(squared, np.kron(column, column))

    bulk = stationary_bulk(*settings)
    slopes = _slopes(lambda z: bulk_step(z, *settings), bulk)
    loads = _slopes(lambda z: bulk_step(bulk, *settings, z), np.zeros(6))
    middle = bulk[0] + step_size * bulk[1] + step_size**2 / 4
    radial = bulk[1] + step_size / 2
    kept = 1 / math.sqrt(1 + 2 * refresh_friction * step_size)
    shares = np.zeros((6, 6))
    shares[:2, :2] = [[1, radial], [radial, middle]]
    shares[3:5, 3:5] = [[1, bulk[1] / kept], [bulk[1] / kept, bulk[0]]]
    shares[2, 2] = shares[5, 5] = 2
    spread = _stationary_covariance(slopes, loads @ shares @ loads.T)
    radius = _total_correlation(slopes, spread[:, 0])
    return step_size * first, step_size * square, step_size * radius


def trajectory_variance(
    step_size: float, n_steps: int, noise_variance: float
) -> float:
    """Give the variance at the ends of trajectories with full refreshes.

    Args:
        step_size: Step h.
        n_steps: Number K of steps of a trajectory.
        noise_variance: Variance sigma^2 of the errors of the score.

    Returns:
        The radius R that K steps from (R, 0) reproduce.
    """

    def advance(radius: float) -> float:
        bulk = np.array([radius, 0.0])
        for _ in range(n_steps):
            bulk = bulk_step(bulk, step_size, noise_variance)
        return float(bulk[0])

    radius = 1.0
    for _ in range(100):
        size = 1e-5
        slope = (advance(radius + size) - advance(radius - size)) / (2 * size)
        change = (advance(radius) - radius) / (1 - slope)
        radius += change
        if abs(change) < TOLERANCE:
            return radius
    raise RuntimeError(f"no fixed point: {step_size=}, {n_steps=}")


def end_correlation(
    step_size: float, n_steps: int, noise_variance: float
) -> float:
    """Give the correlation of x_1 at the two ends of a trajectory.

    Args:
        step_size: Step h.
        n_steps: Number K of steps between two full refreshes.
        noise_variance: Variance sigma^2 of the errors of the score.

    Returns:
        The correlation in equilibrium. The one of x_1^2 is its square.
    """
    radius = trajectory_variance(step_size, n_steps, noise_variance)
    bulk = np.array([radius, 0.0])
    drift = np.array([[1.0, step_size / 2], [0.0, 1.0]])
    matrix = np.eye(2)
    for _ in range(n_steps):
        middle = bulk[0] + step_size * bulk[1] + step_size**2 / 4
        length = math.sqrt(middle + noise_variance)
        push, scale = _kick(step_size, length, -bulk[1] - step_size / 2)
        kick = np.array([[1.0, 0.0], [-push / scale, 1 / scale]])
        matrix = drift @ kick @ drift @ matrix
        bulk = bulk_step(bulk, step_size, noise_variance)
    return float(matrix[0, 0])
