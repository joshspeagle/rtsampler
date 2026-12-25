"""Four targets of the weak-noise theorem, with the predicted shifts.

All targets have a bounded and smooth second derivative and grow at least like
|x|^2, as the theorem "Weak-noise tempering" asks. Three of them have 20
coordinates. Their expectations follow from closed forms or from quadrature over
the one or two coordinates that are not normal. The fourth is a logistic
regression on real data, with a long exact run as reference.

The same five functions are used for every target: the loss L, the bounded
function exp(-|x|^2 / D), x_1, x_1^2 and cos(x_1).
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt
import problems

Array = npt.NDArray[np.float64]

DIM = 20
SCALES = np.geomspace(1.5, 0.6, DIM)
MODE = 2.0
HEAVY = 0.7
RING_RADIUS = 3.0
RING_WIDTH = 0.5
TILT = 1.0


class Target(NamedTuple):
    """A target density proportional to exp(-L).

    Attributes:
        name: Name for the figure.
        dim: Number D of coordinates.
        loss: Maps x with the shape (D,) to L(x).
        start: Draws n starting positions, shape (n, D), from a random key.
        moments: Expectations E f, E f^2 and Cov(f, L) of the five functions,
            shape (3, 5). None if they need a reference run.
    """

    name: str
    dim: int
    loss: Callable[[jax.Array], jax.Array]
    start: Callable[[jax.Array, int], jax.Array]
    moments: Array | None


def functions(target: Target) -> Callable[[jax.Array], jax.Array]:
    """Build the function that maps x to the five values, shape (5,)."""

    def values(x: jax.Array) -> jax.Array:
        bounded = jnp.exp(-x @ x / target.dim)
        return jnp.stack(
            [target.loss(x), bounded, x[0], x[0] ** 2, jnp.cos(x[0])]
        )

    return values


def _moments(core: Array, first: Array, square: Array, n_rest: int) -> Array:
    """Integrate over the core and over the other coordinates.

    Args:
        core: Loss of the core at the nodes of a uniform grid, shape (n,).
        first: Coordinate x_1 at the nodes, shape (n,).
        square: Squared length of the core at the nodes, shape (n,).
        n_rest: Number m of the other coordinates, which are standard normal.

    Returns:
        E f, E f^2 and Cov(f, L) of the five functions, shape (3, 5).
    """
    weights = np.exp(core.min() - core)
    weights /= weights.sum()
    values = np.stack([core, first, first**2, np.cos(first)])
    mean = values @ weights
    second = values**2 @ weights
    covariance = (values * (core - mean[0])) @ weights
    # The other coordinates add chi^2 / 2 to the loss.
    second[0] += mean[0] * n_rest + n_rest**2 / 4 + n_rest / 2
    covariance[0] += n_rest / 2
    mean[0] += n_rest / 2
    # exp(-|x|^2 / D) is a product, and E exp(-t chi^2) = (1 + 2 t)^(-m / 2).
    decay = np.exp(-square / DIM)
    growth = 1 + 2 / DIM
    rest = growth ** (-n_rest / 2)
    inner = decay @ weights
    joint = (decay * core) @ weights * rest
    joint += inner * n_rest / 2 * growth ** (-n_rest / 2 - 1)
    bounded = [
        inner * rest,
        (decay**2 @ weights) * (1 + 4 / DIM) ** (-n_rest / 2),
        joint - inner * rest * mean[0],
    ]
    return np.insert(np.stack([mean, second, covariance]), 1, bounded, axis=1)


def normal() -> Target:
    """Build a normal target with unequal standard deviations."""
    scales = jnp.asarray(SCALES)
    ratios = SCALES**2 / DIM
    widest = SCALES[0] ** 2
    wave = np.exp(-widest / 2)
    decay = np.prod(1 + 2 * ratios) ** -0.5
    mean = [DIM / 2, decay, 0.0, widest, wave]
    second = [
        DIM / 2 + DIM**2 / 4,
        np.prod(1 + 4 * ratios) ** -0.5,
        widest,
        3 * widest**2,
        (1 + np.exp(-2 * widest)) / 2,
    ]
    covariance = [
        DIM / 2,
        -decay * (ratios / (1 + 2 * ratios)).sum(),
        0.0,
        widest,
        -widest * wave / 2,
    ]
    return Target(
        "normal",
        DIM,
        lambda x: (x / scales) @ (x / scales) / 2,
        lambda key, n: scales * jax.random.normal(key, (n, DIM)),
        np.array([mean, second, covariance]),
    )


def two_modes() -> Target:
    """Build a mixture of two normal laws with the weights 0.7 and 0.3."""
    offset = np.log(HEAVY / (1 - HEAVY)) / 2

    def loss(x: jax.Array) -> jax.Array:
        tilted = MODE * x[0] + offset
        return x @ x / 2 - jnp.logaddexp(tilted, -tilted)

    def start(key: jax.Array, n: int) -> jax.Array:
        side, noise = jax.random.split(key)
        sign = jnp.where(jax.random.uniform(side, (n,)) < HEAVY, 1.0, -1.0)
        return jax.random.normal(noise, (n, DIM)).at[:, 0].add(MODE * sign)

    grid = np.linspace(-12, 12, 4801)
    tilted = MODE * grid + offset
    core = grid**2 / 2 - np.logaddexp(tilted, -tilted)
    return Target(
        "two modes", DIM, loss, start, _moments(core, grid, grid**2, DIM - 1)
    )


def crescent() -> Target:
    """Build a tilted ring in the plane of the first two coordinates."""

    def ring(first: Any, second: Any, sqrt: Callable[[Any], Any]) -> Any:
        radius = sqrt(1 + first**2 + second**2)
        return ((radius - RING_RADIUS) / RING_WIDTH) ** 2 / 2 - TILT * first

    axis = np.linspace(-7, 7, 1401)
    first, second = (
        grid.ravel() for grid in np.meshgrid(axis, axis, indexing="ij")
    )
    core = ring(first, second, np.sqrt)
    cumulative = jnp.asarray(np.cumsum(np.exp(core.min() - core)))
    nodes = jnp.asarray(np.stack([first, second], axis=1))

    def loss(x: jax.Array) -> jax.Array:
        return ring(x[0], x[1], jnp.sqrt) + x[2:] @ x[2:] / 2

    def start(key: jax.Array, n: int) -> jax.Array:
        cell, noise = jax.random.split(key)
        level = cumulative[-1] * jax.random.uniform(cell, (n,))
        plane = nodes[jnp.searchsorted(cumulative, level)]
        rest = jax.random.normal(noise, (n, DIM - 2))
        return jnp.concatenate([plane, rest], axis=1)

    moments = _moments(core, first, first**2 + second**2, DIM - 2)
    return Target("crescent", DIM, loss, start, moments)


def logistic() -> Target:
    """Build the logistic regression on the breast cancer data.

    The coordinates are whitened with the reference moments of the posterior, so
    that its covariance is the identity. The first coordinate is the principal
    axis with the largest posterior variance.
    """
    problem = problems.breast_cancer()
    values, axes = np.linalg.eigh(problem.covariance)
    root = jnp.asarray((axes * np.sqrt(values))[:, ::-1])
    center = jnp.asarray(problem.mean)
    at_center = problem.model.loss(center)
    dim = len(values)
    return Target(
        "logistic regression",
        dim,
        lambda z: problem.model.loss(center + root @ z) - at_center,
        lambda key, n: jax.random.normal(key, (n, dim)),
        None,
    )


TARGETS = {
    "normal": normal,
    "modes": two_modes,
    "crescent": crescent,
    "logistic": logistic,
}
