# SPDX-License-Identifier: MIT
"""Kicks: how the score of one batch changes the velocity.

Two kinds of samplers need a kick. A ray moves at constant speed, so a kick
only turns its direction, and `kick` applies the exact solution. Samplers with
a Gaussian velocity add the score to it. They then correct for the noise of the
batch by a function of the noise covariance, which is estimated from the same
batch. That covariance has at most B - 1 nonzero eigenvalues, so every function
of it follows from the (B, B) Gram matrix of the scores, and no (D, D) matrix is
formed.

Notation: g_1, ..., g_B are the score estimates of a batch, the rows of the
(B, D) matrix G, and h is the step size per coordinate.
"""

from collections.abc import Callable

import jax
import jax.numpy as jnp

from rtsampler import core

CUT = 1.5
"""The cap: the damping lowers larger eigenvalues of the noise to this value."""


def unit(vector: jax.Array) -> jax.Array:
    """Scale a vector to unit length.

    Args:
        vector: Any vector, shape (D,).

    Returns:
        The vector divided by its length, shape (D,). NaN for the zero vector.
    """
    return vector / jnp.linalg.norm(vector)


def kick(
    direction: jax.Array, impulse: jax.Array
) -> tuple[jax.Array, jax.Array]:
    """Turn a direction toward the score, exactly.

    This is the solution of the motion on the unit sphere under a constant
    score. The lemma "The turn" (Online Appendix 1 of the ray tracer paper)
    states it with cosh and sinh of the rapidity r = |impulse|. The code uses
    the half-angle form with exp(-r), which neither overflows for large r nor
    cancels for a direction that is almost opposite to the score.

    Args:
        direction: Unit vector u, shape (D,).
        impulse: Score times arc length divided by D - 1, shape (D,).

    Returns:
        The new unit vector, shape (D,), and log Z, a scalar. The kick changes
        volumes on the sphere by the factor Z^-(D - 1).
    """
    impulse = impulse.astype(direction.dtype)
    rapidity = jnp.linalg.norm(impulse)
    at_rest = rapidity == 0
    target = impulse / jnp.where(at_rest, 1.0, rapidity)

    # 1 + cos and 1 - cos of the angle between the direction and the score.
    toward = jnp.sum((direction + target) ** 2) / 2
    away = jnp.sum((direction - target) ** 2) / 2
    across = direction - (direction @ target) * target
    along = (toward - away * jnp.exp(-2 * rapidity)) / 2
    turned = unit(jnp.exp(-rapidity) * across + along * target)
    log_z = jnp.logaddexp(
        jnp.log(toward / 2) + rapidity, jnp.log(away / 2) - rapidity
    )

    # A direction exactly opposite to the score is an equilibrium. A score with
    # NaN fails both comparisons and therefore reaches the state.
    fixed = at_rest | (toward == 0)
    return (
        jnp.where(fixed, direction, turned),
        jnp.where(at_rest, 0.0, log_z),
    )


def partial_refresh(
    key: jax.Array, direction: jax.Array, strength: jax.Array | float
) -> jax.Array:
    """Turn a direction by a small random angle.

    Args:
        key: Random key.
        direction: Unit vector u, shape (D,).
        strength: Size nu of the Gaussian disturbance per coordinate. The mean
            cosine of the angle is about 1 - nu^2 (D - 1) / 2 for a small
            nu^2 D, and nu = 0 leaves the direction unchanged.

    Returns:
        The unit vector along u + nu xi with a standard normal xi, shape (D,).
    """
    noise = jax.random.normal(key, direction.shape, direction.dtype)
    return unit(direction + jnp.asarray(strength, direction.dtype) * noise)


def mean_score(batch: core.Batch) -> jax.Array:
    """Average the score estimates of a batch.

    Args:
        batch: Score estimates of the batch.

    Returns:
        The mean of the rows, an unbiased estimate of the score, shape (D,).
    """
    batch_size = batch.gram.shape[0]
    return batch.rmv(jnp.full(batch_size, 1 / batch_size, batch.gram.dtype))


def thermometer(batch: core.Batch, velocity: jax.Array) -> jax.Array:
    """Square the velocity along the difference of the two half batches.

    The difference of the two mean scores contains only noise, and the velocity
    before the kick does not depend on this noise. The mean of the readings is
    therefore 1 at the correct temperature.

    With the signs c, 1 for the first half of the rows and -1 for the second
    half, the difference has the direction of d = G'c. This function forms d.
    `thermometer_from_products` gives the same reading without d.

    Args:
        batch: Score estimates of the batch. The last row of an odd batch is
            left out.
        velocity: Velocity v before the kick, shape (D,). Rays have the
            velocity sqrt(D) u.

    Returns:
        The reading (v . n)^2 with the unit vector n along d. NaN if d is zero.
    """
    return (velocity @ unit(batch.rmv(_half_signs(batch)))) ** 2


def thermometer_from_products(
    batch: core.Batch, projections: jax.Array
) -> jax.Array:
    """Read the `thermometer` from products that the damping needs anyway.

    For d = G'c the products are v . d = c . (G v) and |d|^2 = c . (G G' c).
    Terms that are the same for all data cancel, because the signs c add up to
    zero.

    Args:
        batch: Score estimates of the batch.
        projections: Products G v with the velocity v before the kick,
            `batch.mv(velocity)`, shape (B,).

    Returns:
        The reading (v . d)^2 / |d|^2. NaN if both halves agree up to rounding.
    """
    signs = _half_signs(batch)
    # No matrix products, because some GPUs round their factors, and large
    # common terms cancel in these sums.
    along = (signs * projections).sum()
    size = (signs[:, None] * batch.gram * signs).sum()
    # For equal halves the size is a sum of rounding errors below this limit.
    limit = signs.size * jnp.finfo(size.dtype).eps * jnp.trace(batch.gram)
    return jnp.where(size > limit, along**2 / size, jnp.nan)


def _half_signs(batch: core.Batch) -> jax.Array:
    """Return 1 for the first half of the rows and -1 for the second half.

    The last row of an odd batch has the sign 0. The shape is (B,).
    """
    half, rest = divmod(batch.gram.shape[0], 2)
    ones = jnp.ones(half, batch.gram.dtype)
    return jnp.concatenate([ones, -ones, jnp.zeros(rest, ones.dtype)])


def covariance_weights(
    batch: core.Batch,
    vector: jax.Array,
    scale: jax.Array | float,
    function: Callable[[jax.Array], jax.Array],
) -> jax.Array:
    """Apply a function of the noise covariance to a vector.

    With the mean g of the rows and Z = scale * sum_j (g_j - g)(g_j - g)', the
    product is f(Z) v = f(0) v + G'c. The function returns c, so that a caller
    can add other multiples of the scores before it uses `Batch.rmv` once.

    Args:
        batch: Score estimates of the batch.
        vector: The vector v, shape (D,).
        scale: Factor in front of the sum. It is h^2 / (B (B - 1)) if Z is the
            covariance of the noise that a kick h g adds to the velocity.
        function: The function f of a real number, applied to an array of
            eigenvalues.

    Returns:
        The weights c, shape (B,). Their sum is zero.
    """
    gram = batch.gram - batch.gram.mean(0) - batch.gram.mean(1, keepdims=True)
    gram = gram + batch.gram.mean()
    projections = batch.mv(vector)
    matrix, _ = _spectral_matrix(gram, scale, function)
    weights = matrix @ (projections - projections.mean())
    return weights - weights.mean()


def centered_gram(batch: core.Batch) -> jax.Array:
    """Center each half of a batch and form the Gram matrix.

    Args:
        batch: Score estimates of a batch of even size B >= 4.

    Returns:
        The products (g_i - g_a(i)) . (g_j - g_a(j)), where g_a(j) is the mean
        of the half that contains j, shape (B, B).

    Raises:
        ValueError: If the batch size is odd or below 4.
    """
    batch_size = batch.gram.shape[0]
    if batch_size % 2 or batch_size < 4:
        raise ValueError(f"need an even batch size >= 4: {batch_size=}")
    blocks = batch.gram.reshape(2, batch_size // 2, 2, batch_size // 2)
    blocks = blocks - blocks.mean(1, keepdims=True)
    blocks = blocks - blocks.mean(3, keepdims=True)
    return blocks.reshape(batch_size, batch_size)


def damping_weights(
    batch: core.Batch,
    projections: jax.Array,
    step_size: jax.Array | float,
    variance_factor: float = 1.0,
    cut: float = CUT,
) -> tuple[jax.Array, jax.Array]:
    """Remove the heat that the noise of a batch adds to the velocity.

    The noise of the kick h g has a covariance Z. Each half a of the batch gives
    an independent estimate of it,

        Z_a = 2 h^2 / (B (B - 2)) * sum_{j in a} (g_j - g_a)(g_j - g_a)',

    and X_a is Z_a with the eigenvalues above the cap replaced by the cap. The
    damping multiplies the velocity by

        I - (X_1 + X_2) / 4 - (X_1 - X_2)^2 / 32.

    The last term removes the error of second order that a single estimate
    would leave. See the proposition "Two halves measure the error" and the
    algorithm "One step of the directional thermostat" of the thermostat paper.

    Args:
        batch: Score estimates of a batch of even size B >= 4.
        projections: Products G v with the velocity v before the kick,
            `batch.mv(velocity)`, shape (B,).
        step_size: Step size h.
        variance_factor: Variance of the noise relative to independent draws,
            1 - B / (2 N) for halves without repeated data.
        cut: The cap, the largest eigenvalue that the damping uses.

    Returns:
        The weights c with -[(X_1 + X_2) / 4 + (X_1 - X_2)^2 / 32] v = G'c,
        shape (B,), and the largest eigenvalues of Z_1 and Z_2 without the cap,
        shape (2,).

    Raises:
        ValueError: If the batch size is odd or below 4.
    """
    gram = centered_gram(batch)
    batch_size = gram.shape[0]
    half = batch_size // 2
    scale = variance_factor * 2 * step_size**2 / (batch_size * (batch_size - 2))
    own = jnp.stack([gram[:half, :half], gram[half:, half:]])
    limited, tops = _spectral_matrix(own, scale, lambda z: jnp.minimum(z, cut))

    projections = projections.reshape(2, half)
    projections = projections - projections.mean(1, keepdims=True)
    sign = jnp.array([[1.0], [-1.0]], gram.dtype)
    once = jnp.einsum("aij,aj->ai", limited, projections)
    difference = (gram @ (sign * once).ravel()).reshape(2, half)
    twice = jnp.einsum("aij,aj->ai", limited, difference)
    weights = -once / 4 - sign * twice / 32
    return (weights - weights.mean(1, keepdims=True)).ravel(), tops


def _spectral_matrix(
    gram: jax.Array,
    scale: jax.Array | float,
    function: Callable[[jax.Array], jax.Array],
) -> tuple[jax.Array, jax.Array]:
    """Move a function of A'A to the smaller matrix AA'.

    For Z = scale * A'A with the rows of A as data, f(Z) = f(0) I + A'MA. The
    quotient (f(z) - f(0)) / z in M is bounded near z = 0, so tiny eigenvalues
    need no tolerance.

    Args:
        gram: The matrices AA', shape (..., B, B).
        scale: Factor in Z.
        function: The function f, applied to an array of eigenvalues.

    Returns:
        The matrices M, shape (..., B, B), and the largest eigenvalues of Z,
        shape (...).
    """
    scale = jnp.asarray(scale, gram.dtype)
    values, vectors = jnp.linalg.eigh(gram)
    positive = values > 0
    change = function(scale * values) - function(jnp.zeros_like(values))
    factors = jnp.where(
        positive, change / jnp.where(positive, values, 1.0), 0.0
    )
    matrix = jnp.einsum("...ij,...j,...kj->...ik", vectors, factors, vectors)
    return matrix, scale * values[..., -1]
