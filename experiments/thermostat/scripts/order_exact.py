"""Exact stationary laws of mini-batch chains in one dimension.

All data here are trials with two outcomes. A batch of 16 then enters a step
only through the numbers of successes in its two halves. There are 81 possible
kicks, and every average over the batches is a finite sum.

For the posterior of the log odds, one step maps the density p(x, v) linearly
to a new density. `hermite_law` and `grid_law` find its fixed point with two
different discretizations, which check each other. `expansion` evaluates the
coefficients of the theorems on the bias for the same posterior. For the target
N(0, 1) with constant errors the second moments suffice, which
`normal_variance` and `share_left` use.
"""

from __future__ import annotations

import dataclasses
from typing import Any, NamedTuple

import numpy as np
import numpy.typing as npt
from scipy import linalg
from scipy import optimize
from scipy import special
from scipy import stats
from scipy.sparse import linalg as sparse_linalg

Array = npt.NDArray[Any]

BATCH = 16
HALF = BATCH // 2
CUT = 1.5
FRICTION = 0.7
# Successes in the first and in the second half of a batch, shape (81, 2).
COUNTS = np.indices((HALF + 1, HALF + 1)).reshape(2, -1).T
# A box ends where the loss exceeds its minimum by this many temperatures.
DEPTH = 28.0


@dataclasses.dataclass(frozen=True)
class Posterior:
    """Posterior of the log odds x of a success, with the prior N(0, 1).

    Attributes:
        successes: Number of successes.
        trials: Number N of data.
    """

    successes: int
    trials: int

    @property
    def rate(self) -> float:
        """Share of successes among the data."""
        return self.successes / self.trials

    @property
    def mode(self) -> float:
        """Mode of the posterior."""
        return float(optimize.brentq(self.score, -20.0, 20.0, xtol=1e-14))

    @property
    def width(self) -> float:
        """One over the root of the curvature of the loss at the mode."""
        rate = special.expit(self.mode)
        return float((1.0 + self.trials * rate * (1.0 - rate)) ** -0.5)

    def loss(self, position: Any) -> Any:
        """Negative log density up to a constant, for numbers or arrays."""
        likelihood = self.trials * np.logaddexp(0.0, position)
        return position**2 / 2 + likelihood - self.successes * position

    def score(self, position: Any) -> Any:
        """Derivative of the log density, for numbers or arrays."""
        expected = self.trials * special.expit(position)
        return self.successes - position - expected

    def box(self, temperature: float) -> tuple[float, float]:
        """Interval outside of which exp(-loss / temperature) is negligible."""
        level = self.loss(self.mode) + DEPTH * temperature

        def height(position: float) -> float:
            return float(self.loss(position) - level)

        left = optimize.brentq(height, self.mode - 200.0, self.mode)
        return left, optimize.brentq(height, self.mode, self.mode + 200.0)

    def moments(self) -> tuple[float, float, float]:
        """Mean, variance and skewness of the posterior."""
        x = np.linspace(*self.box(1.3), 20001)
        return moments(x, np.exp(self.loss(self.mode) - self.loss(x)))


class Kicks(NamedTuple):
    """All kicks v -> factor * v + h * (score + error) of independent batches.

    Attributes:
        weight: Probabilities, shape (K,).
        error: Errors of the mean score, shape (K,).
        factor: Factors of the velocity from the friction, shape (K,).
    """

    weight: Array
    error: Array
    factor: Array


class Expansion(NamedTuple):
    """Leading terms of the relative error of the posterior variance.

    Attributes:
        first: Coefficient of h for independent batches without friction.
        full: Coefficient of h^2 for full gradients.
        second: Coefficient of h^2 with the friction, the same for one
            estimate and for two halves.
    """

    first: float
    full: float
    second: float


def moments(positions: Array, density: Array) -> tuple[float, float, float]:
    """Mean, variance and skewness of a density on an even grid.

    Args:
        positions: Grid, shape (n,).
        density: Values up to a constant factor, shape (n,).

    Returns:
        The three numbers.
    """
    weight = density / density.sum()
    mean = weight @ positions
    variance = weight @ (positions - mean) ** 2
    skewness = weight @ (positions - mean) ** 3 / variance**1.5
    return float(mean), float(variance), float(skewness)


def factors(variant: str, impulse: float) -> Array:
    """Return the factor of the velocity for every row of `COUNTS`.

    Args:
        variant: "none" without friction, "one" for the friction from one
            estimate of the covariance, "halves" for the algorithm.
        impulse: Step size times the difference between the score estimates of
            a success and of a failure.

    Returns:
        The factors, shape (81,).
    """
    if variant == "none":
        return np.ones(len(COUNTS))
    if variant == "one":
        total = COUNTS.sum(1)
        scatter = impulse**2 * total * (BATCH - total) / BATCH
        return 1 - np.minimum(scatter / (BATCH * (BATCH - 1)), CUT) / 2
    scatter = impulse**2 * COUNTS * (HALF - COUNTS) / HALF
    first, second = np.minimum(2 * scatter / (BATCH * (BATCH - 2)), CUT).T
    return 1 - (first + second) / 4 - (first - second) ** 2 / 32


def kicks(variant: str, step: float, posterior: Posterior) -> Kicks:
    """List the kicks of one variant on the posterior of the log odds.

    Args:
        variant: "full" for full gradients, or a variant of `factors`.
        step: Step size h.
        posterior: The posterior.

    Returns:
        The kicks, one for full gradients and 81 for batches.
    """
    if variant == "full":
        return Kicks(np.ones(1), np.zeros(1), np.ones(1))
    rate, trials = posterior.rate, posterior.trials
    weight = stats.binom.pmf(COUNTS, HALF, rate).prod(1)
    error = trials * (COUNTS.sum(1) / BATCH - rate)
    return Kicks(weight, error, factors(variant, step * trials))


def automatic_step(posterior: Posterior) -> tuple[float, str]:
    """Apply the rule of the warm-up with exact averages at the mode.

    Args:
        posterior: The posterior.

    Returns:
        The largest allowed step, and the condition that limits it.
    """
    counts = np.arange(HALF + 1)
    weight = stats.binom.pmf(counts, HALF, posterior.rate)
    scatter = posterior.trials**2 * counts * (HALF - counts) / HALF
    estimate = 2 * scatter / (BATCH * (BATCH - 2))

    def excess(step: float) -> float:
        over = weight @ np.maximum(step**2 * estimate - CUT, 0.0)
        return float(over - 0.41 * np.tanh(FRICTION * step / 2))

    limits = {
        "curvature": 0.4 * posterior.width,
        "noise": float((0.4 / (weight @ estimate)) ** 0.5),
    }
    name = min(limits, key=lambda key: limits[key])
    if excess(limits[name]) <= 0:
        return limits[name], name
    return optimize.brentq(excess, 1e-9, limits[name], xtol=1e-14), "cut"


def _even(length: float, spacing: float) -> int:
    """Smallest even number of points with at most this spacing."""
    return 2 * int(np.ceil(length / spacing / 2))


# Hermite functions in the velocity.


def _hermite(points: Array, count: int) -> Array:
    """Orthonormal Hermite polynomials, shape (count, *points.shape)."""
    out = np.ones((count, *points.shape))
    out[1] = points
    for j in range(2, count):
        out[j] = points * out[j - 1] - (j - 1) ** 0.5 * out[j - 2]
        out[j] /= j**0.5
    return out


def hermite_law(
    posterior: Posterior,
    kick: Kicks,
    step: float,
    temperature: float,
    spacing: float = 0.3,
    modes: int = 40,
) -> tuple[Array, Array]:
    """Find the stationary law with Hermite functions in the velocity.

    The density at the midpoints is the sum over j of p_j(x) phi_j(v / tau)
    N(v; 0, tau^2) with orthonormal polynomials phi_j and tau^2 equal to the
    temperature. The p_j live on a periodic grid in x. The fixed point is the
    null vector of a dense matrix.

    Args:
        posterior: The target.
        kick: The kicks of one step.
        step: Step size h.
        temperature: Sets the box in x and the scale of v.
        spacing: Spacing in x in units of `posterior.width`.
        modes: Number of functions in v.

    Returns:
        The grid and the density of the recorded position, both of shape (n,).
    """
    low, high = posterior.box(temperature)
    n = _even(high - low, spacing * posterior.width)
    dx = (high - low) / n
    x = low + dx * np.arange(n)
    tau = temperature**0.5
    nodes, weight = np.polynomial.hermite_e.hermegauss(modes + 24)
    weight = weight / weight.sum()
    basis = _hermite(nodes, modes)

    # The kick at every x, shape (n, modes, modes).
    kicked = np.zeros((n, modes, modes))
    push = step * posterior.score(x) / tau
    for chance, error, factor in zip(*kick, strict=True):
        if chance > 1e-25:
            shift = push[:, None] + step * error / tau
            image = _hermite(factor * nodes + shift, modes)
            kicked += chance * np.einsum(
                "jxq,lq,q->xjl", image, basis, weight, optimize=True
            )

    # The refresh, shape (modes, modes).
    keep = np.exp(-FRICTION * step)
    noise = np.sqrt(1 - keep**2) / tau
    image = _hermite(keep * nodes[:, None] + noise * nodes, modes)
    refresh = np.einsum(
        "jqr,lq,q,r->jl", image, basis, weight, weight, optimize=True
    )

    # Half a drift for every wave number, shape (n, modes, modes).
    wave = 2 * np.pi * np.fft.fftfreq(n, dx)
    phase = np.exp(-0.5j * step * tau * wave[:, None] * nodes)
    phase[n // 2] = phase[n // 2].real
    drift = np.einsum(
        "jq,kq,lq,q->kjl", basis, phase, basis, weight, optimize=True
    )

    # From midpoint to midpoint: kick, drift, refresh, drift.
    lag = (np.arange(n)[:, None] - np.arange(n)) % n
    blocks = np.fft.ifft(drift @ refresh @ drift, axis=0).real[lag]
    matrix = -np.einsum("xyjl,ylm->xjym", blocks, kicked, optimize=True)
    del blocks
    matrix = matrix.reshape(n * modes, n * modes)
    matrix[np.diag_indices(n * modes)] += 1.0
    # One equation is redundant. The normalization takes its place.
    matrix[0] = 0.0
    matrix[0, ::modes] = dx
    right = np.zeros(n * modes)
    right[0] = 1.0
    law = linalg.solve(matrix, right, overwrite_a=True, check_finite=False)
    after = np.einsum("xjl,xl->xj", kicked, law.reshape(n, modes))
    to_record = np.fft.ifft(drift[:, 0], axis=0).real[lag]
    return x, np.einsum("xyl,yl->x", to_record, after)


# A grid in the velocity.


def _interpolation(points: Array, nodes: Array) -> Array:
    """Trigonometric interpolation from even nodes, zero outside of them.

    Args:
        points: Where to evaluate, shape (m,).
        nodes: Even number n of nodes with equal spacing, shape (n,).

    Returns:
        The matrix, shape (m, n).
    """
    n = len(nodes)
    period = n * (nodes[1] - nodes[0])
    angle = np.pi * (points[:, None] - nodes) / period
    near = np.abs(np.sin(angle)) < 1e-14
    safe = np.where(near, 0.5, angle)
    matrix = np.where(near, 1.0, np.sin(n * safe) / (n * np.tan(safe)))
    matrix[(points < nodes[0]) | (points > nodes[0] + period)] = 0.0
    return matrix


def grid_law(
    posterior: Posterior,
    kick: Kicks,
    step: float,
    temperature: float,
    spacing: tuple[float, float] = (0.25, 0.1),
) -> tuple[Array, Array]:
    """Find the stationary law on a grid in the position and the velocity.

    Drift, kick and refresh act on the grid values with Fourier interpolation.
    GMRES solves for the fixed point of the midpoint density.

    Args:
        posterior: The target.
        kick: The kicks of one step.
        step: Step size h.
        temperature: Sets the box in x and in v.
        spacing: Spacing in x in units of `posterior.width`, and in v.

    Returns:
        The grid and the density of the recorded position, both of shape (n,).

    Raises:
        RuntimeError: If GMRES does not converge, which happens at small steps.
    """
    low, high = posterior.box(temperature)
    n = _even(high - low, spacing[0] * posterior.width)
    x = low + (high - low) / n * np.arange(n)
    top = (2 * DEPTH * temperature) ** 0.5
    n_v = _even(2 * top, spacing[1])
    v = top * (2 * np.arange(n_v) / n_v - 1)

    # Friction and error of the batch, then the refresh, as (n_v, n_v).
    batch = np.zeros((n_v, n_v))
    for chance, error, factor in zip(*kick, strict=True):
        if chance > 1e-18:
            source = (v - step * error) / factor
            batch += chance / factor * _interpolation(source, v)
    keep = np.exp(-FRICTION * step)
    wave = 2 * np.pi * np.fft.fftfreq(n_v, v[1] - v[0])
    smooth = np.exp(-(1 - keep**2) * wave**2 / 2)
    shrunk = np.fft.fft(_interpolation(v / keep, v) / keep, axis=0)
    refresh = np.fft.ifft(smooth[:, None] * shrunk, axis=0).real

    # The score shifts v by an amount that depends on x, and v shifts x.
    wave = 2 * np.pi * np.fft.rfftfreq(n_v, v[1] - v[0])
    push = np.exp(-1j * step * posterior.score(x)[:, None] * wave)
    push[:, -1] = push[:, -1].real
    wave = 2 * np.pi * np.fft.rfftfreq(n, x[1] - x[0])
    drift = np.exp(-0.5j * step * wave[:, None] * v)
    drift[-1] = drift[-1].real

    def drifted(law: Array) -> Array:
        return np.fft.irfft(drift * np.fft.rfft(law, axis=0), n=n, axis=0)

    def recorded(law: Array) -> Array:
        after = push * np.fft.rfft(law @ batch.T, axis=1)
        return drifted(np.fft.irfft(after, n=n_v, axis=1))

    # Start from the Gibbs density at this temperature with the mass one.
    energy = posterior.loss(x) - posterior.loss(posterior.mode)
    start = np.exp(-(energy[:, None] + v**2 / 2) / temperature)
    start /= start.sum()

    def residual(flat: Array) -> Array:
        law = flat.reshape(n, n_v)
        moved = drifted(recorded(law) @ refresh.T)
        return (law - moved + law.sum() * start).ravel()

    solution, failed = sparse_linalg.gmres(
        sparse_linalg.LinearOperator((n * n_v,) * 2, matvec=residual),
        start.ravel(),
        x0=start.ravel(),
        rtol=1e-12,
        restart=200,
        maxiter=25,
    )
    if failed:
        raise RuntimeError(f"GMRES did not converge: {step=}, {temperature=}")
    return x, recorded(solution.reshape(n, n_v)).sum(1)


# The theorems.


def expansion(
    posterior: Posterior, spacing: float = 0.3, modes: int = 24
) -> Expansion:
    """Evaluate the coefficients of the theorems without a chain.

    The coefficients are averages of f = (x - mean)^2 over the solution g of
    the stationary Langevin equation with a source, which is the adjoint form
    of the formula with the Poisson equation. In Hermite modes g_j(x) and with
    the score s, row j of the equation is

        -sqrt(j) g'_{j-1} - sqrt(j+1) g'_{j+1} + sqrt(j) s g_{j-1}
            - friction j g_j = source_j.

    Args:
        posterior: The target.
        spacing: Spacing in x in units of `posterior.width`.
        modes: Number of Hermite functions in v.

    Returns:
        The coefficients, relative to the variance.
    """
    low, high = posterior.box(1.0)
    # An odd number of points, so that only constants have the derivative zero.
    n = _even(high - low, spacing * posterior.width) + 1
    x = low + (high - low) / n * np.arange(n)
    density = np.exp(posterior.loss(posterior.mode) - posterior.loss(x))
    density /= density.sum()
    mean, variance, _ = moments(x, density)
    wave = 2 * np.pi * np.fft.fftfreq(n, x[1] - x[0])
    transform = 1j * wave[:, None] * np.fft.fft(np.eye(n), axis=0)
    slope = np.fft.ifft(transform, axis=0).real

    # Rows j and columns l, each with n points of x.
    score = posterior.score(x)
    blocks = np.zeros((modes, n, modes, n))
    for j in range(modes):
        blocks[j, :, j] = -FRICTION * j * np.eye(n)
        if j > 0:
            blocks[j, :, j - 1] = j**0.5 * (np.diag(score) - slope)
        if j + 1 < modes:
            blocks[j, :, j + 1] = -((j + 1) ** 0.5) * slope
    matrix = blocks.reshape(modes * n, modes * n)
    # One equation is redundant. The solution has the mass zero instead.
    matrix[0] = 0.0
    matrix[0, :n] = 1.0

    # Derivatives of the loss, and moments of the error of a batch.
    success = special.expit(x)
    spread = posterior.trials * success * (1 - success)
    third = spread * (1 - 2 * success)
    rate = posterior.rate
    noise = posterior.trials**2 * rate * (1 - rate) / BATCH
    skew = posterior.trials**3 * rate * (1 - rate) * (1 - 2 * rate) / BATCH**2
    sources = np.zeros((3, modes, n))
    sources[0, 2] = -(2**-0.5) * noise * density
    sources[1, 1] = -((1 + spread) * score / 4 + third / 8) * density
    sources[1, 3] = -(6**0.5) * third / 24 * density
    sources[2] = sources[1]
    sources[2, 1] -= noise * score / 4 * density
    sources[2, 3] += 6**0.5 * skew / 3 * density
    right = sources.reshape(3, -1).T
    right[0] = 0.0
    solution = linalg.solve(matrix, right, check_finite=False)[:n]
    return Expansion(*((x - mean) ** 2 @ solution / variance))


# The target N(0, 1) with constant errors.


def normal_variance(
    step: float,
    variant: str,
    successes: int,
    trials: int,
    noise: float,
    shuffled: bool,
) -> float:
    """Variance of x for the target N(0, 1) and constant errors of the scores.

    The estimates of the score are -x + e_i. The errors e_i have the mean zero
    and two values, one for the successes and one for the failures. Given the
    batches, the state w = (1, x, v) moves linearly, so the matrices E[w w']
    obey a linear recursion. For shuffled epochs there is one matrix for each
    number of successes that are left in the epoch.

    Args:
        step: Step size h.
        variant: A variant of `factors`.
        successes: Number of successes among the data.
        trials: Number N of data, a multiple of the batch size.
        noise: Variance of the error of the mean of an independent batch.
        shuffled: Whether an epoch passes through the data in random order.
            Otherwise all batches are independent.

    Returns:
        The variance over all steps of an epoch.
    """
    rate = successes / trials
    scale = (BATCH * noise / (rate * (1 - rate))) ** 0.5
    keep = np.exp(-FRICTION * step)
    first, second = COUNTS.T
    drift = np.array([[1, 0, 0], [0, 1, step / 2], [0, 0, 1]])
    maps = np.zeros((len(COUNTS), 3, 3))
    maps[:, 0, 0] = maps[:, 1, 1] = 1.0
    maps[:, 2, 0] = step * scale * ((first + second) / BATCH - rate)
    maps[:, 2, 1] = -step
    maps[:, 2, 2] = factors(variant, step * scale)
    maps = np.diag([1, 1, keep]) @ drift @ maps @ drift
    refresh = np.diag([0, 0, 1 - keep**2])

    def chances(count: int, left: int) -> Array:
        """Probabilities of the batches if `count` of `left` are successes."""
        if not shuffled:
            return stats.binom.pmf(COUNTS, HALF, rate).prod(1)
        # Count the ways to place the successes in both halves and the rest.
        halves = special.comb(HALF, COUNTS).prod(1)
        rest = special.comb(left - BATCH, count - first - second)
        return halves * rest / special.comb(left, count)

    # The matrices E[w w'] for every number of successes that are left. The
    # leading axis runs over a basis of the matrices at the start of an epoch.
    state = {successes: np.eye(9).reshape(9, 3, 3)}
    used = first + second if shuffled else np.zeros_like(first)
    epoch = trials // BATCH if shuffled else 1
    total = np.zeros((9, 3, 3))
    seen = np.zeros((9, 3, 3))
    for left in range(trials, trials - epoch * BATCH, -BATCH):
        new: dict[int, Array] = {}
        for count, source in state.items():
            weight = chances(count, left)
            moved = maps @ source[:, None] @ maps.transpose(0, 2, 1)
            moved += refresh * source[:, None, :1, :1]
            for k in np.flatnonzero(weight):
                rest = count - int(used[k])
                new[rest] = new.get(rest, 0.0) + weight[k] * moved[:, k]
        state = new
        total = np.sum(list(state.values()), axis=0)
        seen += total

    # The fixed point of the epoch with E[1] = 1.
    matrix = np.eye(9) - total.reshape(9, 9).T
    matrix[0] = np.eye(9)[0]
    start = np.linalg.solve(matrix, np.eye(9)[0])
    average = np.einsum("b,bij->ij", start, seen) / epoch
    return float(average[1, 1] - average[0, 1] ** 2)


def share_left(step: float, epochs: Array) -> Array:
    """Share of the heating that remains if the batches of an epoch add up.

    Without friction for the noise and with constant errors the position is a
    linear function of the errors. Two batches of one epoch have the
    correlation -B / (N - B). The heating relative to independent batches is
    therefore

        (N - B) / (N - 1) * (1 - A),

    where A is the average autocorrelation of the position between two
    different steps of one epoch.

    Args:
        step: Step size h, for the target N(0, 1).
        epochs: Numbers N / B of steps in an epoch, at least 2, shape (n,).

    Returns:
        The shares, shape (n,).
    """
    keep = np.exp(-FRICTION * step)
    drift = np.array([[1, step / 2], [0, 1]])
    kick = np.array([[1, 0], [-step, 1]])
    move = np.diag([1, keep]) @ drift @ kick @ drift
    response = np.array([step**2 / 2, keep * step])
    state = linalg.solve_discrete_lyapunov(move, np.outer(response, response))
    correlation = np.empty(int(np.max(epochs)))
    row = np.array([1.0, 0.0])
    for lag in range(len(correlation)):
        correlation[lag] = row @ state[:, 0] / state[0, 0]
        row = row @ move
    shares = []
    for m in epochs:
        lags = np.arange(1, m)
        average = 2 * (m - lags) @ correlation[1:m] / (m * (m - 1))
        shares.append((m - 1) * BATCH / (m * BATCH - 1) * (1 - average))
    return np.array(shares)
