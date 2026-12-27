# SPDX-License-Identifier: MIT
"""Normal targets whose score errors do not depend on the position.

This is the setting of the theorem "Step rule" of the thermostat paper: the law
of the target is known, and so are the errors of the score estimates. A target
with exact gradients only has a single datum with the error zero.

Typical usage example:

```python
errors = gaussian.score_errors(key, 1000, covariance)
model = gaussian.gaussian(precision, errors)
```
"""

from typing import Any

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt

from rtsampler import core
from rtsampler.models import _parts


def gaussian(precision: Any, errors: Any) -> core.Model:
    """Build the target N(0, H^-1) with a given set of score errors.

    The loss of datum i is L_i(x) = (x'Hx / 2 - e_i.x) / N, with errors e_i that
    add up to zero. The estimate of the score -Hx from datum i is -Hx + e_i, so
    the noise of a batch is the same at every position.

    Args:
        precision: Symmetric positive definite matrix H, shape (D, D), or the
            diagonal of a diagonal matrix H, shape (D,).
        errors: Score errors e_i with mean zero, shape (N, D).

    Returns:
        The model. The coordinates are the parameters, without a prior.

    Raises:
        ValueError: If H is not symmetric and positive definite, or if the
            errors have a mean that is not zero or another dimension.
    """
    n_axes = 1 if np.ndim(precision) == 1 else 2
    precision = _parts.float_array("precision", precision, n_axes)
    errors = _parts.float_array("errors", errors, 2)
    n_data, dim = errors.shape
    _check_precision(precision, dim)
    if jnp.abs(errors.mean(0)).max() > _rounding(errors):
        raise ValueError("errors must have mean zero: subtract errors.mean(0)")

    def minus_score(x: jax.Array) -> jax.Array:
        _parts.check_position(x, dim)
        matrix = precision.astype(x.dtype)
        return matrix * x if n_axes == 1 else matrix @ x

    def loss(x: jax.Array) -> jax.Array:
        return (x * minus_score(x)).sum(dtype=float) / 2

    def batch(x: jax.Array, indices: jax.Array) -> core.Batch:
        return _parts.factored_batch(
            -minus_score(x),
            errors[indices].astype(x.dtype),
            gram=lambda rows: rows @ rows.T,
            push=lambda rows, vector: rows @ vector,
            pull=lambda rows, weights: weights @ rows,
        )

    return _parts.model(dim, n_data, loss, batch)


def score_errors(
    key: jax.Array, n_data: int, covariance: Any
) -> npt.NDArray[np.float64]:
    """Draw score errors with mean zero and an exactly known covariance.

    Normal vectors are centered and transformed linearly, so that the errors
    satisfy e_1 + ... + e_N = 0 and (e_1 e_1' + ... + e_N e_N') / N = C. The
    estimate from one datum, drawn at random, then has the covariance C.

    Args:
        key: Random key.
        n_data: Number N of errors, larger than D.
        covariance: Symmetric positive semidefinite matrix C, shape (D, D), or
            the diagonal of a diagonal matrix C, shape (D,). Directions without
            noise are allowed.

    Returns:
        The errors in double precision, shape (N, D).

    Raises:
        ValueError: If N is not larger than D, or if C is not symmetric and
            positive semidefinite.
    """
    matrix = np.asarray(covariance, dtype=np.float64)
    if matrix.ndim == 1:
        matrix = np.diag(matrix)
    dim = matrix.shape[0]
    if matrix.shape != (dim, dim) or not _is_symmetric(matrix):
        raise ValueError("covariance must be a symmetric matrix or a diagonal")
    if n_data <= dim:
        raise ValueError(f"n_data must be larger than D = {dim}: {n_data=}")
    variances, axes = np.linalg.eigh(matrix)
    if variances[0] < -_rounding(matrix):
        raise ValueError(
            f"covariance must not have negative eigenvalues: {variances[0]:.3g}"
        )
    draws = np.asarray(jax.random.normal(key, (n_data, dim)), dtype=np.float64)
    # The left singular vectors of the centered draws are orthonormal, and each
    # of them has the sum zero.
    columns = np.linalg.svd(draws - draws.mean(0), full_matrices=False)[0]
    return (columns * np.sqrt(n_data * np.maximum(variances, 0.0))) @ axes.T


def _rounding(array: Any) -> float:
    """Return a bound for rounding errors in sums of the entries."""
    unit = float(np.finfo(array.dtype).eps) ** 0.5
    return unit * float(np.abs(array).max())


def _is_symmetric(matrix: Any) -> bool:
    """Tell whether a square matrix is symmetric up to rounding."""
    return bool(np.abs(matrix - matrix.T).max() <= _rounding(matrix))


def _check_precision(precision: jax.Array, dim: int) -> None:
    """Raise an error unless H is a positive definite matrix of size D."""
    if precision.shape not in {(dim,), (dim, dim)}:
        raise ValueError(
            f"precision must have the shape ({dim},) or ({dim}, {dim}) to match"
            f" the errors: {precision.shape=}"
        )
    if precision.ndim == 1:
        _parts.check_positive("precision", precision)
    elif not _is_symmetric(precision):
        raise ValueError("precision must be symmetric")
    elif not jnp.isfinite(jnp.linalg.cholesky(precision)).all():
        raise ValueError("precision must be positive definite")
