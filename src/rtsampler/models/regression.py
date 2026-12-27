# SPDX-License-Identifier: MIT
"""Regressions with a linear predictor and normal priors.

Datum i has features a_i and a response y_i, whose law depends on the predictor
eta_i = a_i.b. The coefficients are b = s x with prior scales s, so the
coordinates x have standard normal priors. The draws of a sampler are values of
x, and `parameters` turns them into coefficients. These are generalized linear
models as in the proposition "Models with a descent field" (Online Appendix 1 of
the thermostat paper). The batches use closed forms of the scores, and `linear`
has exact moments.

A model keeps the features as they are given and scales only the rows of a
batch, so that a large data set is in memory once.

Typical usage example:

```python
model = regression.logistic(features, labels, prior_scale=2.0)
start = jax.random.normal(key, (model.dim,))  # A draw from the prior.
coefficients = regression.parameters(start, prior_scale=2.0)["coefficients"]
```
"""

from collections.abc import Callable
from typing import Any, NamedTuple, TypeAlias

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt
from scipy import linalg

from rtsampler import core
from rtsampler.models import _parts

_Pointwise: TypeAlias = Callable[[jax.Array, jax.Array], jax.Array]
_Factors: TypeAlias = tuple[jax.Array, jax.Array]


class _Data(NamedTuple):
    """Checked arguments that all regressions share.

    Attributes:
        features: Features a_i, shape (N, D).
        responses: Responses y_i, shape (N,).
        prior_scale: Prior standard deviations s, shape (D,) or ().
    """

    features: jax.Array
    responses: jax.Array
    prior_scale: jax.Array


def linear(
    features: Any,
    responses: Any,
    prior_scale: Any = 1.0,
    noise_scale: float = 1.0,
) -> core.Model:
    """Build a linear regression, y_i ~ N(a_i.b, noise_scale^2).

    The posterior is normal, and `linear_posterior` returns its moments.

    Args:
        features: Features a_i, shape (N, D).
        responses: Responses y_i, shape (N,).
        prior_scale: Prior standard deviation of the coefficients, a number or
            shape (D,), in units of the response per unit of the feature.
        noise_scale: Standard deviation of the errors, in units of the response.

    Returns:
        The model. Its loss leaves out the terms that do not depend on x. The
        draws of a sampler are in units of the prior. For the coefficients use
        `observe=lambda x: parameters(x, prior_scale)["coefficients"]`.
    """
    data = _check_data(features, responses, prior_scale)
    noise_scale = _parts.positive("noise_scale", noise_scale)
    return _model(
        data,
        loss=lambda eta, y: ((eta - y) / noise_scale) ** 2 / 2,
        slope=lambda eta, y: (eta - y) / noise_scale**2,
    )


def student(
    features: Any,
    responses: Any,
    prior_scale: Any = 1.0,
    noise_scale: float = 1.0,
    degrees_of_freedom: float = 4.0,
) -> core.Model:
    """Build a regression with Student-t errors, which is robust to outliers.

    The error r_i = (y_i - a_i.b) / noise_scale has a Student-t law with k
    degrees of freedom, so its negative log density is
    (k + 1) / 2 log(1 + r_i^2 / k) up to a constant.

    Args:
        features: Features a_i, shape (N, D).
        responses: Responses y_i, shape (N,).
        prior_scale: Prior standard deviation of the coefficients, a number or
            shape (D,), in units of the response per unit of the feature.
        noise_scale: Scale of the errors, in units of the response.
        degrees_of_freedom: Number k > 0. The tails are lighter for larger k.

    Returns:
        The model. Its loss leaves out the terms that do not depend on x. The
        draws of a sampler are in units of the prior. For the coefficients use
        `observe=lambda x: parameters(x, prior_scale)["coefficients"]`.
    """
    data = _check_data(features, responses, prior_scale)
    noise_scale = _parts.positive("noise_scale", noise_scale)
    dof = _parts.positive("degrees_of_freedom", degrees_of_freedom)

    def loss(eta: jax.Array, y: jax.Array) -> jax.Array:
        return (dof + 1) / 2 * jnp.log1p(((eta - y) / noise_scale) ** 2 / dof)

    def slope(eta: jax.Array, y: jax.Array) -> jax.Array:
        errors = (eta - y) / noise_scale
        return (dof + 1) / noise_scale * errors / (dof + errors**2)

    return _model(data, loss, slope)


def logistic(
    features: Any, responses: Any, prior_scale: Any = 1.0
) -> core.Model:
    """Build a logistic regression, P(y_i = 1) = 1 / (1 + exp(-a_i.b)).

    Args:
        features: Features a_i, shape (N, D).
        responses: Labels y_i, 0 or 1, shape (N,).
        prior_scale: Prior standard deviation of the coefficients, a number or
            shape (D,).

    Returns:
        The model. The draws of a sampler are in units of the prior. For the
        coefficients use
        `observe=lambda x: parameters(x, prior_scale)["coefficients"]`.

    Raises:
        ValueError: If a label is neither 0 nor 1.
    """
    data = _check_data(features, responses, prior_scale)
    _parts.check_labels("responses", data.responses, 2)
    return _model(
        data,
        loss=lambda eta, y: jax.nn.softplus(eta) - y * eta,
        slope=lambda eta, y: jax.nn.sigmoid(eta) - y,
    )


def poisson(
    features: Any, responses: Any, prior_scale: Any = 1.0
) -> core.Model:
    """Build a Poisson regression, where y_i has the mean exp(a_i.b).

    Args:
        features: Features a_i, shape (N, D).
        responses: Counts y_i, integers from 0, shape (N,).
        prior_scale: Prior standard deviation of the coefficients, a number or
            shape (D,).

    Returns:
        The model. Its loss leaves out log(y_i!). The draws of a sampler are in
        units of the prior. For the coefficients use
        `observe=lambda x: parameters(x, prior_scale)["coefficients"]`.

    Raises:
        ValueError: If a count is negative or not an integer.
    """
    data = _check_data(features, responses, prior_scale)
    counts = data.responses
    if not ((counts >= 0) & (counts == jnp.floor(counts))).all():
        raise ValueError("responses must be counts, that is integers from 0")
    return _model(
        data,
        loss=lambda eta, y: jnp.exp(eta) - y * eta,
        slope=lambda eta, y: jnp.exp(eta) - y,
    )


def parameters(
    position: jax.Array, prior_scale: Any = 1.0
) -> dict[str, jax.Array]:
    """Turn coordinates into the coefficients of the regression.

    Args:
        position: Coordinates x, shape (D,).
        prior_scale: The prior scales of the model, a number or shape (D,).

    Returns:
        A dictionary with the entry "coefficients", shape (D,).
    """
    _check_scale(prior_scale, position.shape)
    scale = jnp.asarray(prior_scale, position.dtype)
    return {"coefficients": scale * position}


def linear_posterior(
    features: Any,
    responses: Any,
    prior_scale: Any = 1.0,
    noise_scale: float = 1.0,
) -> tuple[npt.NDArray[np.float64], npt.NDArray[np.float64]]:
    """Return the exact posterior mean and covariance of `linear`.

    With the features A in units of the prior and of the noise and the responses
    y in units of the noise, the posterior of the coordinates is N(H^-1 A'y,
    H^-1) with H = I + A'A.

    Args:
        features: Features a_i, shape (N, D).
        responses: Responses y_i, shape (N,).
        prior_scale: The prior scales of the model, a number or shape (D,).
        noise_scale: The standard deviation of the errors of the model.

    Returns:
        A tuple (mean, covariance) for the coordinates x in double precision,
        with the shapes (D,) and (D, D).
    """
    data = _check_data(features, responses, prior_scale)
    noise_scale = _parts.positive("noise_scale", noise_scale)
    rows = np.asarray(data.features, np.float64) / noise_scale
    rows = rows * np.asarray(prior_scale, np.float64)
    targets = np.asarray(data.responses, np.float64) / noise_scale
    identity = np.eye(rows.shape[1])
    factor = linalg.cho_factor(identity + rows.T @ rows, lower=True)
    mean = linalg.cho_solve(factor, rows.T @ targets)
    return mean, linalg.cho_solve(factor, identity)


def _check_data(features: Any, responses: Any, prior_scale: Any) -> _Data:
    """Check the arguments that all regressions share.

    Args:
        features: Features, shape (N, D).
        responses: Responses, shape (N,).
        prior_scale: Prior scales, a number or shape (D,).

    Returns:
        The arguments as float arrays.

    Raises:
        ValueError: If a shape does not fit, or if a number is not finite or a
            scale not positive.
    """
    features = _parts.float_array("features", features, 2)
    responses = _parts.float_array("responses", responses, 1)
    _parts.check_length("responses", responses, features.shape[0])
    _check_scale(prior_scale, features.shape[1:])
    scale = jnp.asarray(prior_scale, features.dtype)
    return _Data(features, responses, scale)


def _check_scale(prior_scale: Any, shape: tuple[int, ...]) -> None:
    """Raise an error unless this is a positive number or has the shape (D,)."""
    _parts.check_positive("prior_scale", prior_scale)
    if np.shape(prior_scale) not in {(), shape}:
        raise ValueError(
            f"prior_scale must be a number or have the shape {shape}, and its"
            f" shape is {np.shape(prior_scale)}"
        )


def _model(data: _Data, loss: _Pointwise, slope: _Pointwise) -> core.Model:
    """Build the posterior of a regression from the loss of its predictors.

    Args:
        data: The checked arguments.
        loss: Maps predictors and responses, both with the shape (n,), to the
            negative log likelihoods.
        slope: The derivative of `loss` in the predictor.

    Returns:
        The model with the prior N(0, I). Row i of its score estimates is
        -x - N slope_i s a_i.
    """
    features, responses, prior_scale = data
    n_data, dim = features.shape

    def full_loss(x: jax.Array) -> jax.Array:
        _parts.check_position(x, dim)
        eta = features @ (prior_scale * x)
        misfit = loss(eta, responses).sum(dtype=float)
        return misfit + _parts.standard_normal_loss(x)

    def batch(x: jax.Array, indices: jax.Array) -> core.Batch:
        _parts.check_position(x, dim)
        rows = (prior_scale * features[indices]).astype(x.dtype)
        slopes = slope(rows @ x, responses[indices].astype(x.dtype))
        return _parts.factored_batch(
            -x, (rows, -n_data * slopes), _gram, _push, _pull
        )

    return _parts.model(dim, n_data, full_loss, batch)


def _gram(factors: _Factors) -> jax.Array:
    """Return F F' for the rows F_j = slope_j a_j."""
    rows, slopes = factors
    return (rows @ rows.T) * jnp.outer(slopes, slopes)


def _push(factors: _Factors, vector: jax.Array) -> jax.Array:
    """Return F v for the rows F_j = slope_j a_j."""
    rows, slopes = factors
    return slopes * (rows @ vector)


def _pull(factors: _Factors, weights: jax.Array) -> jax.Array:
    """Return F'c for the rows F_j = slope_j a_j."""
    rows, slopes = factors
    return (weights * slopes) @ rows
