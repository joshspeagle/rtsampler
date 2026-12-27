# SPDX-License-Identifier: MIT
"""Hierarchical regressions in non-centered form.

Datum i has the features a_i, and its predictor is a_i.mu plus random effects.
The argument `groups` selects one of two forms.

* One grouping, shape (N,). The datum belongs to the group j = g(i), and all
  coefficients vary between the groups:

      eta_i = sum_k a_ik (mu_k + s_k z_jk).

* F crossed factors, shape (N, F), for example the school and the examiner of an
  exam. The datum has the level j(f) = g_f(i) of factor f, and each factor
  shifts the predictor:

      eta_i = sum_k a_ik mu_k + sum_f s_f z_fj(f).

The scales s = exp(c + w tau) say how much the groups or levels differ, and the
data determine them. The coordinates mu, tau and z have standard normal priors.
These are hierarchical models in non-centered form as in the proposition "Models
with a descent field" (Online Appendix 1 of the thermostat paper).

A datum depends on few effects, one for each scale. The cost of the products in
a batch therefore hardly depends on the number of groups or levels.

Typical usage example:

```python
model = hierarchical.logistic(features, groups, labels)
start = jax.random.normal(key, (model.dim,))  # A draw from the prior.
named = hierarchical.parameters(start, n_features=4, n_groups=100)
```
"""

from collections.abc import Callable, Sequence
from typing import Any, NamedTuple, TypeAlias

import jax
import jax.numpy as jnp
import numpy as np

from rtsampler import core
from rtsampler.models import _parts

# Maps the predictors, shape (n,), the coordinate nu of the noise level, shape
# (1,), or (0,) in a model without it, and the responses, shape (n,), to numbers
# for each datum.
_Pointwise: TypeAlias = Callable[[jax.Array, jax.Array, jax.Array], jax.Array]


class _Rows(NamedTuple):
    """Scores of a batch without the prior, one row per datum.

    With Q scales, a datum depends on Q entries of z. Its derivatives in all
    other entries are zero.

    Attributes:
        shared: Derivatives in mu, tau and nu, shape (B, P + Q) or
            (B, P + Q + 1).
        own: Derivatives in the entries of z on which the datum depends, shape
            (B, Q).
        places: Indices of these entries in z, shape (B, Q).
    """

    shared: jax.Array
    own: jax.Array
    places: jax.Array


def logistic(
    features: Any,
    groups: Any,
    responses: Any,
    log_scale_prior: tuple[float, float] = (-1.0, 0.5),
) -> core.Model:
    """Build a logistic regression with random effects.

    The label of datum i is 1 with the probability 1 / (1 + exp(-eta_i)).

    Args:
        features: Features a_i, shape (N, P). A column of ones is an intercept.
        groups: Group of each datum, shape (N,), if all coefficients vary
            between the groups, or its levels of F crossed factors, shape
            (N, F). Integers from 0 without gaps.
        responses: Labels y_i, 0 or 1, shape (N,).
        log_scale_prior: Mean c and standard deviation w of the normal prior of
            the logarithms of the scales s.

    Returns:
        The model with the coordinates (mu, tau, z). The draws of a sampler are
        these coordinates. For the coefficients and the scales use
        `observe=lambda x: parameters(x, n_features, n_groups)`, with the same
        prior as here if it is not the default.

    Raises:
        ValueError: If a label is neither 0 nor 1, or if the groups have gaps.
    """
    labels = _parts.float_array("responses", responses, 1)
    _parts.check_labels("responses", labels, 2)
    return _model(
        features,
        groups,
        labels,
        log_scale_prior,
        loss=_logistic_loss,
        slopes=_logistic_slopes,
        n_noise=0,
    )


def linear(
    features: Any,
    groups: Any,
    responses: Any,
    log_scale_prior: tuple[float, float] = (-1.0, 0.5),
    log_noise_prior: tuple[float, float] = (0.0, 1.0),
) -> core.Model:
    """Build a linear regression with random effects and unknown noise level.

    The responses are normal with the means eta_i and the common standard
    deviation exp(d + v nu). The coordinate nu has a standard normal prior.

    Args:
        features: Features a_i, shape (N, P). A column of ones is an intercept.
        groups: Group of each datum, shape (N,), if all coefficients vary
            between the groups, or its levels of F crossed factors, shape
            (N, F). Integers from 0 without gaps.
        responses: Responses y_i, shape (N,).
        log_scale_prior: Mean c and standard deviation w of the normal prior of
            the logarithms of the scales s, for scales in units of the
            responses.
        log_noise_prior: Mean d and standard deviation v of the normal prior of
            the logarithm of the noise level, in the same units.

    Returns:
        The model with the coordinates (mu, tau, nu, z). The draws of a sampler
        are these coordinates. For the coefficients, the scales and the noise
        level use `parameters` in the argument `observe`, with both priors.

    Raises:
        ValueError: If the groups have gaps.
    """
    center, spread = _check_prior("log_noise_prior", log_noise_prior)

    def loss(eta: jax.Array, nu: jax.Array, y: jax.Array) -> jax.Array:
        log_level = center + spread * nu
        return (jnp.exp(-log_level) * (eta - y)) ** 2 / 2 + log_level

    def slopes(eta: jax.Array, nu: jax.Array, y: jax.Array) -> jax.Array:
        errors = jnp.exp(-center - spread * nu) * (eta - y)
        in_eta = jnp.exp(-center - spread * nu) * errors
        return jnp.stack([in_eta, spread * (1 - errors**2)], axis=1)

    targets = _parts.float_array("responses", responses, 1)
    return _model(
        features, groups, targets, log_scale_prior, loss, slopes, n_noise=1
    )


def parameters(
    position: jax.Array,
    n_features: int,
    n_groups: int | Sequence[int],
    log_scale_prior: tuple[float, float] = (-1.0, 0.5),
    log_noise_prior: tuple[float, float] | None = None,
) -> dict[str, Any]:
    """Turn coordinates into the parameters of the model.

    Args:
        position: Coordinates x, shape (D,).
        n_features: Number P of features.
        n_groups: Number J of groups, or for crossed factors a sequence with the
            number of levels of each of the F factors.
        log_scale_prior: The prior of the logarithms of the scales, as in the
            model.
        log_noise_prior: The prior of the logarithm of the noise level, as in
            the model, or None for a logistic model.

    Returns:
        A dictionary. The entry "mean" holds the mean coefficients mu, shape
        (P,). With one grouping "scales" holds the standard deviations of the
        coefficients between groups, shape (P,), and "effects" the deviations of
        the groups from the mean, shape (J, P). With crossed factors "scales"
        has the shape (F,), and "effects" is a list with the shifts of the
        predictor by the levels of each factor. In a linear model "noise_scale"
        is the standard deviation of the noise.
    """
    crossed = np.ndim(n_groups) == 1
    levels = np.atleast_1d(n_groups)
    n_scales = levels.size if crossed else n_features
    n_effects = int(levels.sum()) * (1 if crossed else n_features)
    n_noise = 0 if log_noise_prior is None else 1
    ends = np.cumsum([n_features, n_scales, n_noise, n_effects])
    _parts.check_position(position, int(ends[-1]))
    mean, log_scales, nu, deviations = jnp.split(position, ends[:-1])
    center, spread = log_scale_prior
    scales = jnp.exp(center + spread * log_scales)
    named: dict[str, Any] = {"mean": mean, "scales": scales}
    if crossed:
        parts = jnp.split(deviations, np.cumsum(levels)[:-1])
        named["effects"] = [
            scale * part for scale, part in zip(scales, parts, strict=True)
        ]
    else:
        named["effects"] = scales * deviations.reshape(-1, n_features)
    if log_noise_prior is not None:
        center, spread = log_noise_prior
        named["noise_scale"] = jnp.exp(center + spread * nu[0])
    return named


def _logistic_loss(eta: jax.Array, nu: jax.Array, y: jax.Array) -> jax.Array:
    """Return log(1 + exp(eta)) - y eta, shape (n,)."""
    del nu  # Empty, a logistic model has no noise level.
    return jax.nn.softplus(eta) - y * eta


def _logistic_slopes(eta: jax.Array, nu: jax.Array, y: jax.Array) -> jax.Array:
    """Return the derivative of the logistic loss in eta, shape (n, 1)."""
    del nu  # Empty, a logistic model has no noise level.
    return (jax.nn.sigmoid(eta) - y)[:, None]


def _model(
    features: Any,
    groups: Any,
    responses: jax.Array,
    log_scale_prior: tuple[float, float],
    loss: _Pointwise,
    slopes: _Pointwise,
    n_noise: int,
) -> core.Model:
    """Build the posterior from the loss of the predictors.

    Both forms of the predictor are a_i.mu + sum_q b_iq s_q z_r(i,q). The factor
    b_iq is a_iq for one grouping and 1 for crossed factors.

    Args:
        features: Features, shape (N, P).
        groups: Groups, shape (N,), or levels of the factors, shape (N, F).
        responses: Responses, shape (N,).
        log_scale_prior: Mean and standard deviation of the log scales.
        loss: Negative log likelihood of each datum, shape (n,).
        slopes: The derivatives of `loss` in the predictor and in the coordinate
            of the noise level, shape (n, 1 + n_noise).
        n_noise: Number of coordinates of the noise level, 0 or 1.

    Returns:
        The model with the prior N(0, I).
    """
    features = _parts.float_array("features", features, 2)
    n_data, n_features = features.shape
    _parts.check_length("responses", responses, n_data)
    center, spread = _check_prior("log_scale_prior", log_scale_prior)
    places, n_effects = _places(groups, n_data, n_features)
    weights = features if np.ndim(groups) == 1 else jnp.ones(places.shape)
    ends = np.cumsum([n_features, places.shape[1], n_noise])
    dim = int(ends[-1]) + n_effects

    def expand(x: jax.Array, indices: Any) -> tuple[jax.Array, ...]:
        """Return eta_i, nu, a_i, b_iq s_q and b_iq s_q z_r(i,q)."""
        _parts.check_position(x, dim)
        mean, log_scales, nu, deviations = jnp.split(x, ends)
        a = features[indices].astype(x.dtype)
        scales = jnp.exp(center + spread * log_scales)
        scaled = weights[indices].astype(x.dtype) * scales
        effects = scaled * deviations[places[indices]]
        return a @ mean + effects.sum(1), nu, a, scaled, effects

    def full_loss(x: jax.Array) -> jax.Array:
        eta, nu, *_ = expand(x, slice(None))
        misfit = loss(eta, nu, responses).sum(dtype=float)
        return misfit + _parts.standard_normal_loss(x)

    def batch(x: jax.Array, indices: jax.Array) -> core.Batch:
        eta, nu, a, scaled, effects = expand(x, indices)
        slope = -n_data * slopes(eta, nu, responses[indices].astype(x.dtype))
        in_eta, in_nu = slope[:, :1], slope[:, 1:]
        rows = _Rows(
            shared=jnp.hstack([in_eta * a, spread * in_eta * effects, in_nu]),
            own=in_eta * scaled,
            places=places[indices],
        )
        return _parts.factored_batch(
            -x,
            rows,
            _gram,
            _push,
            lambda rows, weights: _pull(rows, weights, n_effects),
        )

    return _parts.model(dim, n_data, full_loss, batch)


def _gram(rows: _Rows) -> jax.Array:
    """Return the products of the rows of a batch with each other, (B, B).

    Two data share an entry of z if they belong to the same group or level.
    Otherwise their derivatives in z do not meet.
    """
    same = rows.places[:, None, :] == rows.places[None, :, :]
    products = rows.own[:, None, :] * rows.own[None, :, :]
    return rows.shared @ rows.shared.T + (same * products).sum(2)


def _push(rows: _Rows, vector: jax.Array) -> jax.Array:
    """Return the products of the rows of a batch with v, shape (B,)."""
    shared, deviations = jnp.split(vector, [rows.shared.shape[1]])
    return rows.shared @ shared + (rows.own * deviations[rows.places]).sum(1)


def _pull(rows: _Rows, weights: jax.Array, n_effects: int) -> jax.Array:
    """Return the sum of the rows of a batch with weights c, shape (D,)."""
    deviations = jnp.zeros(n_effects, rows.own.dtype)
    deviations = deviations.at[rows.places].add(weights[:, None] * rows.own)
    return jnp.concatenate([weights @ rows.shared, deviations])


def _places(groups: Any, n_data: int, n_features: int) -> tuple[jax.Array, int]:
    """Find the entries of z on which each datum depends.

    For one grouping z lists the groups one after the other, each with one entry
    per feature. For crossed factors it lists the factors one after the other,
    each with one entry per level.

    Args:
        groups: Groups, shape (N,), or levels of the factors, shape (N, F).
        n_data: Number N of data.
        n_features: Number P of features.

    Returns:
        A tuple (places, length): indices into z, shape (N, P) for one grouping
        and (N, F) for crossed factors, and the length of z.

    Raises:
        ValueError: If the shape is wrong or the labels have gaps.
    """
    labels = np.asarray(groups)
    if labels.ndim not in {1, 2} or labels.shape[0] != n_data:
        raise ValueError(
            f"groups must have the shape ({n_data},) or ({n_data}, F), and its"
            f" shape is {labels.shape}"
        )
    levels = [_count_levels(column) for column in labels.reshape(n_data, -1).T]
    if labels.ndim == 1:
        starts = labels[:, None].astype(int) * n_features
        return jnp.asarray(starts + np.arange(n_features)), (
            levels[0] * n_features
        )
    starts = np.cumsum([0, *levels[:-1]])
    return jnp.asarray(starts + labels.astype(int)), sum(levels)


def _count_levels(labels: Any) -> int:
    """Return the number J of groups if the labels are 0, ..., J - 1."""
    present = np.unique(labels)
    if not np.array_equal(present, np.arange(present.size)):
        raise ValueError(
            "groups must be integers from 0 without gaps, separately for each"
            " factor"
        )
    return present.size


def _check_prior(name: str, prior: tuple[float, float]) -> tuple[float, float]:
    """Return the mean and standard deviation of a prior as plain numbers."""
    center, spread = prior
    return float(center), _parts.positive(f"the second entry of {name}", spread)
