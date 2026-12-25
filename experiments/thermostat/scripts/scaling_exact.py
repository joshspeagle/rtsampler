"""Regressions of the scaling figure and the exact price of a draw.

Along a principal axis of the posterior let omega^2 be the precision, x the
position in posterior standard deviations and v the velocity. A step of size h
turns this direction by h omega, and the friction is gamma / omega in its units.

Samplers on shuffled epochs: a step maps z = (x, v) to (I - A) z + b e plus
thermal noise of covariance Q, where e is the error of the batch mean. In an
epoch of n batches without replacement, the errors of the batches i and j have
the covariance s2 N / (N - 1) (delta_ij - 1 / n), and epochs are independent.
All second moments follow from the vectors (I - A)^k b.

Directional thermostat: the batches are independent and the damping K is a
random matrix. The averages of the map M of a step and of its Kronecker product
M (x) M over many batches give the stationary covariance and the correlations.

The price of a draw is the number of passes over the data times the variance of
the average of a long run, divided by the posterior variance of the quantity.
Prices come in pairs, for x and for x^2. The one of x^2 uses the covariances of
a Gaussian process, Cov(x_0^2, x_t^2) = 2 Cov(x_0, x_t)^2.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import NamedTuple

import numpy as np
import numpy.typing as npt
from rtsampler import directional
from scipy import linalg
from scipy import optimize
from scipy import signal

Array = npt.NDArray[np.float64]

DIM = 10
BATCH_SIZE = 16
FRICTION = 0.7
BUDGET = 0.05
DATA_SEED = 6
# The averages for the directional thermostat use N_PARTS arrays of PART_SIZE
# batches, and its step is the median over N_WARM_UPS copies of the step rule.
N_PARTS = 25
PART_SIZE = 4000
N_WARM_UPS = 9
CUT = 1.5


class Problem(NamedTuple):
    """Linear regression with unit noise and the prior N(0, I).

    Attributes:
        features: Features, shape (N, D).
        responses: Responses, shape (N,).
        axes: Principal axes of the posterior as columns, shape (D, D).
        precisions: Eigenvalues of the posterior precision, shape (D,), the
            largest first.
        mean: Posterior mean, shape (D,).
    """

    features: Array
    responses: Array
    axes: Array
    precisions: Array
    mean: Array


def posterior_precisions(n_data: int, condition: float) -> Array:
    """Return a geometric sequence with the mean N + 1, shape (D,)."""
    shape = np.geomspace(1.0, 1.0 / condition, DIM)
    return shape * (n_data + 1) / shape.mean()


def make_problem(n_data: int, condition: float) -> Problem:
    """Draw a regression whose posterior has a given condition number.

    The features are normal draws, recombined so that the eigenvalues of the
    posterior precision form a geometric sequence with the mean N + 1. The
    rotation, the coefficients and the normal draws are the same for all
    condition numbers.
    """
    rng = np.random.default_rng(DATA_SEED)
    axes = linalg.qr(rng.standard_normal((DIM, DIM)))[0]
    coefficients = rng.standard_normal(DIM)
    draws = np.random.default_rng([DATA_SEED, 1]).standard_normal(
        (n_data, DIM + 1)
    )
    raw, errors = draws[:, :DIM], draws[:, DIM]
    precisions = posterior_precisions(n_data, condition)
    if precisions.min() <= 1.0:
        raise ValueError(f"the prior is too strong: {precisions.min()=}")
    values, vectors = np.linalg.eigh(raw.T @ raw)
    orthonormal = raw @ (vectors / np.sqrt(values)) @ vectors.T
    features = orthonormal * np.sqrt(precisions - 1.0) @ axes.T
    responses = features @ coefficients + errors
    mean = axes @ ((features @ axes).T @ responses / precisions)
    return Problem(features, responses, axes, precisions, mean)


def score_noise(problem: Problem) -> Array:
    """Average the noise of the scores of single data over the posterior.

    Returns:
        The covariance in the principal axes, shape (D, D), for a datum that is
        drawn with replacement. A batch mean has 1 / B of it.
    """
    rows = problem.features @ problem.axes
    residuals = problem.features @ problem.mean - problem.responses
    squares = residuals**2 + (rows**2 / problem.precisions).sum(1)
    mean = problem.axes.T @ problem.mean
    average = np.diag((problem.precisions - 1.0) ** 2 / problem.precisions)
    second = len(rows) * (rows.T * squares) @ rows
    return second - np.outer(mean, mean) - average


class Step(NamedTuple):
    """Map z -> (I - A) z + b e + thermal noise of one direction.

    Attributes:
        loss: The matrix A, shape (2, 2). It is tiny for small steps, so it is
            stored in place of I - A.
        kick: The vector b, shape (2,).
        thermal: Covariance Q of the thermal noise, shape (2, 2).
    """

    loss: Array
    kick: Array
    thermal: Array


def undamped(turn: float, friction: float) -> Step:
    """Half a drift, a kick, half a drift and a refresh of the velocity.

    Args:
        turn: Step size times omega.
        friction: Friction divided by omega.
    """
    lost = -np.expm1(-friction * turn)
    decay = 1.0 - lost
    loss = np.array(
        [
            [turn**2 / 2, -turn * (1 - turn**2 / 4)],
            [decay * turn, lost + decay * turn**2 / 2],
        ]
    )
    thermal = np.diag([0.0, -np.expm1(-2 * friction * turn)])
    return Step(loss, np.array([turn**2 / 2, decay * turn]), thermal)


def ubu(turn: float, friction: float) -> Step:
    """Half a step without the force, a kick and another half step.

    Args:
        turn: Step size times omega.
        friction: Friction divided by omega.
    """
    time = turn / 2
    lost = -np.expm1(-friction * time)
    lost_twice = -np.expm1(-2 * friction * time)
    decay, reach = 1.0 - lost, lost / friction
    loss = np.array(
        [
            [reach * turn, -reach * (1 + decay - reach * turn)],
            [decay * turn, lost_twice + decay * reach * turn],
        ]
    )
    spread = 2 / friction * (time - 2 * reach + lost_twice / (2 * friction))
    mixed = lost**2 / friction
    half = np.array([[spread, mixed], [mixed, lost_twice]])
    after = np.array([[1 - reach * turn, reach], [-decay * turn, decay]])
    kick = np.array([reach * turn, decay * turn])
    return Step(loss, kick, after @ half @ after.T + half)


def _stationary(loss: Array, noise: Array) -> Array:
    """Solve P = (I - A) P (I - A)' + Q for P, shape (2, 2)."""
    eye = np.eye(2)
    lifted = np.kron(loss, eye) + np.kron(eye, loss) - np.kron(loss, loss)
    solution: Array = np.linalg.solve(lifted, noise.ravel()).reshape(2, 2)
    return solution


def _path(loss: Array, start: Array, kick: Array, drive: Array) -> Array:
    """Iterate c_k = (I - A) c_(k-1) + b u_k in the eigenbasis of A.

    Args:
        loss: The matrix A, shape (2, 2).
        start: The vector c_0, shape (2,).
        kick: The vector b, shape (2,).
        drive: The numbers u_1, ..., u_K, shape (K,).

    Returns:
        The vectors c_0, ..., c_K, shape (K + 1, 2).
    """
    values, vectors = np.linalg.eig(loss.astype(complex))
    first, others = np.linalg.solve(vectors, np.stack([start, kick], 1)).T
    inputs = np.outer(np.append(0.0, drive), others)
    inputs[0] = first
    modes = [
        signal.lfilter([1.0], [1.0, value - 1.0], column)
        for value, column in zip(values, inputs.T, strict=True)
    ]
    path: Array = (np.stack(modes, 1) @ vectors.T).real
    return path


class Epochs:
    """Stationary chain of one direction with batches from shuffled epochs."""

    def __init__(
        self, step: Step, noise: float, n_data: int, reverse: bool
    ) -> None:
        """Compute the covariance at the start of an epoch.

        Args:
            step: One step of the sampler.
            noise: Variance s2 of the error of a batch mean in units of
                omega^2, for data drawn with replacement.
            n_data: Number N of data, a multiple of the batch size.
            reverse: Whether every epoch is repeated in reverse order.
        """
        self.step = step
        self.n_batches = n_data // BATCH_SIZE
        self.noise = noise * n_data / (n_data - 1)
        order = np.arange(self.n_batches)
        self.order = np.append(order, order[::-1]) if reverse else order
        rest = np.zeros(len(self.order) - 1)
        self.response = _path(step.loss, step.kick, step.kick, rest)
        position = np.array([1.0, 0.0])
        rest = np.zeros(len(self.order))
        self.powers = _path(step.loss.T, position, step.kick, rest)
        self.thermal = _stationary(step.loss, step.thermal)
        ends = np.stack(
            [self._by_batch(column[::-1]) for column in self.response.T], 1
        )
        period = np.linalg.matrix_power(np.eye(2) - step.loss, len(self.order))
        self.start = _stationary(np.eye(2) - period, self.noise * ends.T @ ends)

    def _by_batch(self, weights: Array) -> Array:
        """Add the weights of the first steps by batch, and center the sums.

        The errors of an epoch add up to zero, so centered weights have the
        same effect, and with them the errors count as independent.
        """
        used = self.order[: len(weights)]
        sums = np.bincount(used, weights, minlength=self.n_batches)
        centered: Array = sums - sums.mean()
        return centered

    def variance(self) -> float:
        """Return the variance of x, averaged over all steps."""
        r, n = self.response[:, 0], self.n_batches
        squares = np.cumsum(r**2)
        if len(self.order) > n:
            # The two visits of a batch add 2 r_i r_(2q-1-i) in the step n + q.
            squares[n:] += signal.fftconvolve(r, r)[1 : 2 * n : 2]
        fresh = self.noise * (squares - np.cumsum(r) ** 2 / n)
        rows = self.powers[1:]
        carried = np.einsum("ki,ij,kj->k", rows, self.start, rows)
        return float(self.thermal[0, 0] + (carried + fresh).mean())

    def prices(self, n_phases: int = 40) -> Array:
        """Return the steps per draw of x and of x^2, shape (2,).

        Args:
            n_phases: Number of positions in the epoch over which the price of
                x^2 is averaged.
        """
        once = np.linalg.solve(self.step.loss, self.step.thermal)
        mean = np.linalg.solve(self.step.loss, once.T)[0, 0]
        length, r = len(self.order), self.response
        n_phases = min(n_phases, length)
        middles = (np.arange(n_phases) + 0.5) / n_phases * length
        square = 0.0
        for phase in middles.astype(int) + 1:
            seen = self.noise * self._by_batch(r[:phase, 0][::-1])
            now = (
                self.thermal[:, 0]
                + r[:phase][::-1].T @ seen[self.order[:phase]]
            )
            power = np.linalg.matrix_power(np.eye(2) - self.step.loss, phase)
            now = now + power @ self.start @ self.powers[phase]
            path = _path(
                self.step.loss, now, self.step.kick, seen[self.order[phase:]]
            )
            tail = _stationary(self.step.loss, np.outer(path[-1], path[-1]))
            within = path[:-1, 0] @ path[:-1, 0]
            square += 2 * (within + tail[0, 0]) - now[0] ** 2
        return np.array([mean, square / n_phases])


class Prediction(NamedTuple):
    """Exact properties of a sampler on a problem.

    Attributes:
        step_size: Step size h.
        friction: Friction gamma.
        variances: Variances along the principal axes relative to those of the
            posterior, shape (D,).
        prices: Passes per draw of x and of x^2, shape (D, 2).
    """

    step_size: float
    friction: float
    variances: Array
    prices: Array


def best_shuffled(
    problem: Problem, kind: Callable[[float, float], Step], reverse: bool
) -> Prediction:
    """Minimize the largest price over the step size and the friction.

    For every friction the step is the largest one at which all variances are
    within 5% of the truth. The largest error grows with the step.
    """
    n_data = len(problem.responses)
    omegas = np.sqrt(problem.precisions)
    noises = np.diag(score_noise(problem)) / BATCH_SIZE / problem.precisions
    per_pass = n_data / BATCH_SIZE

    def direction(index: int, h: float, gamma: float) -> Epochs:
        omega = omegas[index]
        step = kind(h * omega, gamma / omega)
        return Epochs(step, noises[index], n_data, reverse)

    def chains(h: float, gamma: float) -> list[Epochs]:
        return [direction(index, h, gamma) for index in range(DIM)]

    def variances(h: float, gamma: float) -> Array:
        return np.array([chain.variance() for chain in chains(h, gamma)])

    def predict(gamma: float) -> Prediction:
        low = np.log(0.1 / per_pass / omegas[0])
        root = optimize.brentq(
            lambda x: np.abs(variances(np.exp(x), gamma) - 1).max() - BUDGET,
            low,
            low + np.log(30.0),
            xtol=1e-7,
        )
        h = float(np.exp(root))
        prices = np.stack([chain.prices() for chain in chains(h, gamma)])
        return Prediction(h, gamma, variances(h, gamma), prices / per_pass)

    slowest = np.log(omegas[-1])
    best = optimize.minimize_scalar(
        lambda log_gamma: predict(np.exp(log_gamma)).prices.max(),
        bounds=(slowest - 0.5, slowest + 0.5),
        method="bounded",
        options={"xatol": 1e-3},
    )
    return predict(float(np.exp(best.x)))


def draw_halves(problem: Problem, rng: np.random.Generator) -> Array:
    """Estimate the noise from the halves of batches at posterior draws.

    Returns:
        The estimates Z_1 and Z_2 of `kicks.damping_weights` for the step size
        one in the principal axes, shape (PART_SIZE, 2, D, D).
    """
    n_data, half = len(problem.responses), BATCH_SIZE // 2
    indices = rng.integers(0, n_data, (PART_SIZE, 2, half))
    spread = rng.standard_normal((PART_SIZE, DIM)) / np.sqrt(problem.precisions)
    rows = problem.features[indices] @ problem.axes
    residuals = (problem.features @ problem.mean - problem.responses)[indices]
    residuals = residuals + np.einsum("bajd,bd->baj", rows, spread)
    scores = -n_data * rows * residuals[..., None]
    scores = scores - scores.mean(2, keepdims=True)
    scale = 2 / (BATCH_SIZE * (BATCH_SIZE - 2))
    return scale * np.swapaxes(scores, 2, 3) @ scores


def automatic_steps(
    problem: Problem, seed: int = 1, friction: float = FRICTION
) -> Array:
    """Apply the step rule of the package to independent batches.

    The last phase of the default warm-up has four chains with
    max(1000, N / (2 B)) steps, and the rule gets as many batches here.

    Returns:
        One step size for each copy of the rule, shape (N_WARM_UPS,).
    """
    rng = np.random.default_rng(seed)
    half = -(-len(problem.responses) // (2 * BATCH_SIZE))
    n_batches = 4 * max(1000, half)
    found = []
    for _ in range(N_WARM_UPS):
        parts = []
        for _ in range(-(-n_batches // PART_SIZE)):
            halves = draw_halves(problem, rng)
            both = halves.mean(1, keepdims=True)
            values = np.linalg.eigvalsh(np.concatenate([halves, both], 1))
            parts.append(values[..., -1])
        tops = np.concatenate(parts)[:n_batches]
        rule = directional.largest_step(problem.precisions[0], tops, friction)
        found.append(rule[0])
    return np.array(found)


def thermostat(
    problem: Problem,
    step_size: float,
    seed: int = 1,
    friction: float = FRICTION,
) -> Prediction:
    """Solve the equations for the second moments of our sampler.

    Args:
        problem: The regression.
        step_size: Step size h.
        seed: Seed of the batches in the averages.
        friction: Refresh friction gamma.
    """
    omegas, eye = np.sqrt(problem.precisions), np.eye(DIM)
    decay = np.exp(-friction * step_size)
    turn = step_size * np.diag(omegas)
    # A step is `after` times the map of the kick, which contains K.
    kick = np.block([[eye, turn / 2], [-turn, -(turn**2) / 2]])
    after = np.block([[eye, turn / 2], [0 * eye, decay * eye]])
    size = 2 * DIM
    mean = np.zeros((size, size))
    gram = np.zeros((size**2, size**2))
    rng = np.random.default_rng(seed)
    for _ in range(N_PARTS):
        values, vectors = np.linalg.eigh(
            step_size**2 * draw_halves(problem, rng)
        )
        limited = vectors * np.minimum(values, CUT)[..., None, :]
        limited = limited @ np.swapaxes(vectors, -1, -2)
        gap = limited[:, 0] - limited[:, 1]
        maps = np.broadcast_to(kick, (PART_SIZE, size, size)).copy()
        maps[:, DIM:, DIM:] += eye - limited.sum(1) / 4 - gap @ gap / 32
        maps = after @ maps
        flat = maps.reshape(PART_SIZE, -1)
        mean += maps.mean(0) / N_PARTS
        gram += flat.T @ flat / (PART_SIZE * N_PARTS)
    # The average of M (x) M, which moves a covariance by one step.
    lifted = gram.reshape((size,) * 4).transpose(0, 2, 1, 3)
    solver = linalg.lu_factor(np.eye(size**2) - lifted.reshape(size**2, -1))
    noise = np.zeros((size, size))
    noise[DIM:, DIM:] = step_size**2 * score_noise(problem) / BATCH_SIZE
    noise = after @ noise @ after.T
    noise[DIM:, DIM:] += -np.expm1(-2 * friction * step_size) * eye
    covariance = linalg.lu_solve(solver, noise.ravel()).reshape(size, size)
    sums = np.linalg.solve(np.eye(size) - mean, covariance)
    prices = np.zeros((DIM, 2))
    for index in range(DIM):
        now = np.outer(covariance[index], covariance[index])
        squares = linalg.lu_solve(solver, now.ravel()).reshape(size, size)
        prices[index] = (
            2 * sums[index, index] - covariance[index, index],
            2 * squares[index, index] - now[index, index],
        )
    prices *= BATCH_SIZE / len(problem.responses)
    return Prediction(
        step_size, friction, np.diag(covariance)[:DIM].copy(), prices
    )
