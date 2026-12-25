# SPDX-License-Identifier: MIT
"""Linear changes of coordinates, and those that make the noise isotropic.

A sampler is efficient if the posterior standard deviations are similar, and
the ray tracer also needs noise that is the same in all directions. `whiten`
finds coordinates in which the noise at the mode is exactly isotropic. If the
model fits the data and the prior is weak, the posterior covariance is then
close to the identity too. `largest_curvature` tells whether some direction is
much narrower. `transformed` writes a posterior in these or in any other linear
coordinates.
"""

from collections.abc import Callable
import math
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt
from scipy import linalg
from scipy import optimize

from rtsampler import core

FloatArray = npt.NDArray[np.float64]

# Largest component of the score at the mode in the whitened coordinates. The
# posterior standard deviations are about 1 there, so the mode is then right up
# to about a tenth of them. This is enough for the origin of the coordinates and
# for the point at which J is computed, and 32-bit numbers can reach it for
# larger data sets than a smaller limit.
_MAX_SCORE = 0.1
# A scatter matrix counts as singular if the smallest eigenvalue of its
# correlation matrix is less than this multiple of the largest one.
_MIN_EIGENVALUE = 1e-12
_ROWS_AT_ONCE = 256
# The search for the largest curvature stops at this relative residual, or after
# this many products with the Hessian.
_MAX_RESIDUAL = 1e-3
_MAX_PRODUCTS = 20

_multiply = core.full_precision(jnp.matmul)


class Coordinates(NamedTuple):
    """The map theta = center + W x from new to original coordinates.

    Attributes:
        center: Point theta with x = 0, shape (D,).
        factor: Matrix W, shape (D, D), or the diagonal of a diagonal matrix,
            shape (D,).
    """

    center: jax.Array
    factor: jax.Array

    def to_original(self, position: jax.Array) -> jax.Array:
        """Map x to theta, both with the shape (D,)."""
        return self.center + self.stretch(position)

    def stretch(self, vector: jax.Array) -> jax.Array:
        """Map a difference v of positions x to W v, shape (D,)."""
        if self.factor.ndim == 1:
            return self.factor * vector
        return _multiply(self.factor, vector)

    def pull_back(self, scores: jax.Array) -> jax.Array:
        """Map scores s of theta, shape (..., D), to those of x, W's."""
        if self.factor.ndim == 1:
            return scores * self.factor
        return _multiply(scores, self.factor)


def transformed(model: core.Model, new: Coordinates) -> core.Model:
    """Write a posterior in other coordinates.

    Args:
        model: The posterior of theta.
        new: The coordinates x.

    Returns:
        The posterior of x. Its loss has the same values, without the constant
        log |det W|.

    Raises:
        ValueError: If the coordinates have another number of dimensions.
    """
    dim = model.dim
    if new.center.shape != (dim,) or new.factor.shape not in {
        (dim,),
        (dim, dim),
    }:
        raise ValueError(
            f"the coordinates do not fit to a model with {dim} parameters: "
            f"{new.center.shape=}, {new.factor.shape=}"
        )

    def loss(position: jax.Array) -> jax.Array:
        return model.loss(new.to_original(position))

    def batch(position: jax.Array, indices: jax.Array) -> core.Batch:
        original = model.batch(new.to_original(position), indices)
        rows = jax.vmap(original.rmv)(jnp.eye(indices.shape[0]))
        rows = new.pull_back(rows)
        return core.Batch(
            gram=_multiply(rows, rows.T),
            mv=lambda vector: original.mv(new.stretch(vector)),
            rmv=lambda weights: new.pull_back(original.rmv(weights)),
        )

    return core.Model(dim, model.n_data, loss, batch)


def whiten(
    model: core.Model, mode: npt.ArrayLike | None = None
) -> tuple[Coordinates | None, int]:
    """Find coordinates in which the noise at the mode is isotropic.

    With the losses L_1, ..., L_N of the data, their gradients at the mode have
    the scatter matrix J = sum_j grad L_j grad L_j' = L L'. In the coordinates
    x = L' (theta - mode) the score estimate from one random datum then has the
    covariance N I at the mode. If the model fits the data and the prior is
    weak, J is close to the precision matrix of the posterior.

    Args:
        model: The posterior.
        mode: Mode of the posterior, shape (D,). The default is a search with
            the L-BFGS method that begins at the origin. It can fail if the
            units of the parameters differ by more than a factor of about 100.

    Returns:
        The coordinates, or None if J is singular. This is always so if there
        are not more data than parameters, because the gradients add up to zero.
        The second value is the number of datum-gradients, N for J and for each
        step of the search.

    Raises:
        ValueError: If `mode` has a wrong shape or is not a mode.
        RuntimeError: If the search fails.
    """
    if model.n_data <= model.dim:
        return None, 0
    if mode is None:
        center, n_passes = _find_mode(model)
    else:
        center, n_passes = np.asarray(mode, dtype=np.float64), 0
        if center.shape != (model.dim,):
            raise ValueError(
                f"mode must have the shape ({model.dim},): {center.shape=}"
            )
    score, second = score_moments(model)(jnp.asarray(center))
    cost = (n_passes + 1) * model.n_data
    size = np.nan
    if np.isfinite(second).all():
        factor = _inverse_root(second / model.n_data)
        if factor is None:
            return None, cost
        size = float(np.abs(score @ factor).max())
    if not size <= _MAX_SCORE:
        text = (
            f"a component of the score is {size:.3g} in units of the inverse "
            f"posterior standard deviation, allowed {_MAX_SCORE}"
        )
        if jnp.result_type(float) != jnp.float64:
            text += (
                ". The 32-bit numbers of JAX can be the reason if there are "
                "many data. Switch to 64 bits with "
                "jax.config.update('jax_enable_x64', True) at the start of the "
                "program"
            )
        if mode is not None:
            raise ValueError(f"mode is not a mode of the posterior: {text}")
        raise RuntimeError(
            f"the search for the mode failed: {text}. Similar units for all "
            "parameters make the search easier. A mode that is known can be "
            "passed as the argument mode"
        )
    return Coordinates(jnp.asarray(center), jnp.asarray(factor)), cost


def largest_curvature(
    model: core.Model, position: jax.Array, key: jax.Array
) -> tuple[float, int]:
    """Find the largest eigenvalue of the Hessian of the loss at a point.

    The method of Lanczos starts with a random vector and multiplies it
    repeatedly with the Hessian H. On the span of all these vectors the largest
    eigenvalue m of H is that of a small matrix. With its unit eigenvector v the
    search stops when |H v - m v| <= 0.001 m, or after 20 products. The number m
    is never larger than the largest eigenvalue on the whole space.

    Args:
        model: The posterior.
        position: The point, shape (D,).
        key: Random key for the first vector.

    Returns:
        The eigenvalue, and the number of datum-gradients. A product with H
        counts as two gradients of all data.
    """
    gradient = jax.grad(model.loss)

    @core.compiled
    def multiply(vector: jax.Array) -> jax.Array:
        return jax.jvp(gradient, (position,), (vector,))[1]

    vector = np.asarray(jax.random.normal(key, position.shape), np.float64)
    basis = images = np.zeros((0, model.dim))
    value, n_products = math.nan, 0
    for n_products in range(1, min(model.dim, _MAX_PRODUCTS) + 1):
        vector = vector / np.linalg.norm(vector)
        image = multiply(jnp.asarray(vector, position.dtype))
        basis = np.vstack([basis, vector])
        images = np.vstack([images, np.asarray(image, np.float64)])
        values, axes = np.linalg.eigh(basis @ images.T)
        value, axis = float(values[-1]), axes[:, -1]
        residual = np.linalg.norm(axis @ images - value * axis @ basis)
        if not residual > _MAX_RESIDUAL * value:
            break
        vector = images[-1]
        for _ in range(2):  # The second pass removes the rounding errors.
            vector = vector - basis.T @ (basis @ vector)
    return value, 2 * n_products * model.n_data


def score_moments(
    model: core.Model,
) -> Callable[[jax.Array], tuple[FloatArray, FloatArray]]:
    """Build the function that averages the score estimates of all data.

    Args:
        model: The posterior.

    Returns:
        A function that maps a position to the mean of the N score estimates g_j
        from single data, shape (D,), which is the exact score, and to the mean
        of g_j g_j', shape (D, D). A call costs N datum-gradients.
    """
    n_data, dim = model.n_data, model.dim
    n_full = n_data - n_data % _ROWS_AT_ONCE

    def add(sums: Any, position: jax.Array, indices: jax.Array) -> Any:
        rows = single_scores(model, position, indices)
        return sums[0] + rows.sum(0), sums[1] + _multiply(rows.T, rows)

    @core.compiled
    def moments(position: jax.Array) -> Any:
        sums = jnp.zeros(dim), jnp.zeros((dim, dim))
        sums, _ = jax.lax.scan(
            lambda sums, indices: (add(sums, position, indices), None),
            sums,
            jnp.arange(n_full).reshape(-1, _ROWS_AT_ONCE),
        )
        if n_full < n_data:
            sums = add(sums, position, jnp.arange(n_full, n_data))
        return sums[0] / n_data, sums[1] / n_data

    def call(position: jax.Array) -> tuple[FloatArray, FloatArray]:
        mean, second = moments(position)
        return np.asarray(mean, np.float64), np.asarray(second, np.float64)

    return call


def single_scores(
    model: core.Model, position: jax.Array, indices: jax.Array
) -> jax.Array:
    """Evaluate the score estimates from single data.

    Args:
        model: The posterior.
        position: Parameters, shape (D,).
        indices: Indices of n data, shape (n,).

    Returns:
        The estimates -N grad L_i, shape (n, D).
    """
    one = jnp.ones(1)
    return jax.vmap(lambda index: model.batch(position, index[None]).rmv(one))(
        indices
    )


def _find_mode(model: core.Model) -> tuple[FloatArray, int]:
    """Minimize the loss from the origin.

    Returns:
        The last point, shape (D,), and the number of gradients of all data. The
        caller has to check the score at this point.
    """
    evaluate = core.compiled(jax.value_and_grad(model.loss))

    def loss(position: FloatArray) -> tuple[float, FloatArray]:
        value, gradient = evaluate(jnp.asarray(position))
        return float(value), np.asarray(gradient, dtype=np.float64)

    found = optimize.minimize(
        loss,
        np.zeros(model.dim),
        jac=True,
        method="L-BFGS-B",
        options={"ftol": 1e-14, "gtol": 0.0},
    )
    return found.x, int(found.nfev)


def _inverse_root(matrix: FloatArray) -> FloatArray | None:
    """Find W with W'JW = I for a positive semidefinite matrix J = LL'.

    Returns:
        The inverse of L', or None if J is singular up to rounding. The test
        does not depend on the units of the parameters.
    """
    scales = np.sqrt(np.diag(matrix))
    if not scales.all():
        return None
    eigenvalues = np.linalg.eigvalsh(matrix / np.outer(scales, scales))
    if eigenvalues[0] < _MIN_EIGENVALUE * eigenvalues[-1]:
        return None
    lower = np.linalg.cholesky(matrix)
    return linalg.solve_triangular(lower, np.eye(scales.size), lower=True).T
