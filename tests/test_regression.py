# SPDX-License-Identifier: MIT
"""Tests of the regressions: exact moments, named parameters and data."""

import jax
import jax.numpy as jnp
import numpy as np
import pytest

from rtsampler.models import regression

SCALE = np.array([0.5, 1.0, 3.0, 0.1])
NOISE = 0.7


def _data(n_data):
    rng = np.random.default_rng(n_data)
    return rng.normal(size=(n_data, 4)), rng.normal(size=n_data)


@pytest.mark.parametrize("n_data", [30, 2])
def test_exact_moments_equal_a_least_squares_solution(n_data):
    """The posterior mean minimizes |A s x - y|^2 / noise^2 + |x|^2.

    The pseudoinverse P of the stacked matrix (A s / noise, I) gives the mean
    P (y / noise, 0) and the covariance P P'. This holds also for N < D.
    """
    features, responses = _data(n_data)
    mean, covariance = regression.linear_posterior(
        features, responses, SCALE, NOISE
    )
    stacked = np.vstack([features * SCALE / NOISE, np.eye(4)])
    inverse = np.linalg.pinv(stacked)
    target = np.concatenate([responses / NOISE, np.zeros(4)])
    np.testing.assert_allclose(mean, inverse @ target, rtol=1e-11)
    np.testing.assert_allclose(covariance, inverse @ inverse.T, atol=1e-13)


def test_loss_of_the_linear_model_is_that_of_its_exact_posterior():
    data = (*_data(30), SCALE, NOISE)
    model = regression.linear(*data)
    mean, covariance = regression.linear_posterior(*data)
    for seed in range(3):
        position = jax.random.normal(jax.random.key(seed), (4,))
        gap = position - mean
        expected = gap @ np.linalg.solve(covariance, gap) / 2
        change = model.loss(position) - model.loss(jnp.asarray(mean))
        np.testing.assert_allclose(change, expected, rtol=1e-11)


@pytest.mark.parametrize("prior_scale", [SCALE, 2.0])
def test_named_coefficients_give_the_predictors_of_the_model(prior_scale):
    features, responses = _data(30)
    model = regression.linear(features, responses, prior_scale, NOISE)
    position = jax.random.normal(jax.random.key(0), (4,))
    named = regression.parameters(position, prior_scale)
    errors = (responses - features @ named["coefficients"]) / NOISE
    expected = (errors @ errors + position @ position) / 2
    np.testing.assert_allclose(model.loss(position), expected, rtol=1e-13)


def test_logistic_loss_and_scores_are_exact_for_extreme_predictors():
    """A wrong label costs |eta|, and a correct one nothing."""
    model = regression.logistic([[1e3], [-1e3]], [0, 1])
    position = jnp.ones(1)
    np.testing.assert_allclose(model.loss(position), 2000.5, rtol=1e-15)
    batch = model.batch(position, jnp.arange(2))
    scores = jax.vmap(batch.rmv)(jnp.eye(2))
    np.testing.assert_allclose(scores, [[-2001.0], [-2001.0]])
    np.testing.assert_allclose(model.loss(-position), 0.5, rtol=1e-15)


def test_model_holds_a_jax_array_without_a_copy():
    features, responses = (jnp.asarray(part) for part in _data(30))
    model = regression.logistic(features, responses > 0, SCALE)
    constants = jax.make_jaxpr(model.loss)(jnp.zeros(4)).consts
    assert any(constant is features for constant in constants)


def test_later_changes_of_the_callers_arrays_do_not_reach_the_model():
    features, responses = _data(30)
    model = regression.linear(features, responses)
    before = model.loss(jnp.ones(4))
    features[:] = 0.0
    responses[:] = 0.0
    assert model.loss(jnp.ones(4)) == before


FEATURES, NUMBERS = _data(3)


@pytest.mark.parametrize(
    ("build", "arguments", "message"),
    [
        ("logistic", (FEATURES, [0, 1, 2]), "integers 0 to 1"),
        ("logistic", (FEATURES, [-1, 1, 1]), "integers 0 to 1"),
        ("poisson", (FEATURES, [0, 1, -1]), "counts"),
        ("poisson", (FEATURES, [0, 1, 0.5]), "counts"),
        ("linear", (FEATURES, NUMBERS[:2]), "responses needs one row"),
        ("linear", (FEATURES[0], NUMBERS), "features must be a nonempty"),
        ("linear", (FEATURES * np.inf, NUMBERS), "features must be finite"),
        ("linear", (FEATURES, NUMBERS, [1.0, 1.0]), "prior_scale must be a"),
        ("linear", (FEATURES, NUMBERS, 0.0), "prior_scale must be positive"),
        ("linear", (FEATURES, NUMBERS, 1.0, -1.0), "noise_scale must be pos"),
        ("student", (FEATURES, NUMBERS, 1.0, 1.0, 0.0), "degrees_of_freedom"),
        ("linear_posterior", (FEATURES, NUMBERS, 1.0, 0.0), "noise_scale"),
    ],
)
def test_invalid_arguments_raise_an_error(build, arguments, message):
    with pytest.raises(ValueError, match=message):
        getattr(regression, build)(*arguments)
