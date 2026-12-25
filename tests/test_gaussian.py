# SPDX-License-Identifier: MIT
"""Tests of the normal targets with a given set of score errors."""

import jax
import jax.numpy as jnp
import numpy as np
import pytest

from rtsampler.models import gaussian

ROOT = np.random.default_rng(1).normal(size=(3, 3))
COVARIANCES = {
    "dense": ROOT @ ROOT.T,
    "diagonal": np.array([4.0, 0.01, 1.0]),
    "one direction without noise": np.outer(ROOT[0], ROOT[0])
    + np.outer(ROOT[1], ROOT[1]),
}
ERRORS = np.array([[1.0, -2.0], [0.5, 1.0], [-1.5, 1.0]])


@pytest.mark.parametrize("name", COVARIANCES)
def test_score_errors_have_mean_zero_and_the_given_covariance(name):
    covariance = COVARIANCES[name]
    errors = gaussian.score_errors(jax.random.key(0), 50, covariance)
    matrix = np.diag(covariance) if covariance.ndim == 1 else covariance
    assert errors.shape == (50, 3)
    np.testing.assert_allclose(errors.mean(0), 0, atol=1e-14)
    np.testing.assert_allclose(errors.T @ errors / 50, matrix, atol=1e-13)


@pytest.mark.parametrize("position", [[0.0, 0.0], [30.0, -7.0]])
def test_error_of_an_estimate_does_not_depend_on_the_position(position):
    precision = np.array([[2.0, 0.5], [0.5, 1.0]])
    model = gaussian.gaussian(precision, ERRORS)
    for index, error in enumerate(ERRORS):
        batch = model.batch(jnp.array(position), jnp.array([index]))
        estimate = batch.rmv(jnp.ones(1))
        expected = error - precision @ position
        np.testing.assert_allclose(estimate, expected, atol=1e-13)


@pytest.mark.parametrize(
    ("precision", "errors", "message"),
    [
        ([[1.0, 0.5], [0.0, 1.0]], ERRORS, "symmetric"),
        ([[1.0, 2.0], [2.0, 1.0]], ERRORS, "positive definite"),
        ([1.0, 0.0], ERRORS, "precision must be positive"),
        ([1.0, 1.0, 1.0], ERRORS, "precision must have the shape"),
        ([1.0, 1.0], ERRORS + 0.1, "errors must have mean zero"),
        ([1.0, 1.0], ERRORS * np.nan, "errors must be finite"),
        ([1.0, 1.0], ERRORS[:, 0], "errors must be a nonempty array"),
    ],
)
def test_invalid_target_raises_an_error(precision, errors, message):
    with pytest.raises(ValueError, match=message):
        gaussian.gaussian(precision, errors)


@pytest.mark.parametrize(
    ("n_data", "covariance", "message"),
    [
        (2, [1.0, 1.0], "n_data must be larger than D"),
        (9, [[1.0, 2.0], [2.0, 1.0]], "negative eigenvalues"),
        (9, [[1.0, 2.0], [0.0, 1.0]], "symmetric"),
        (9, [[1.0, 0.0, 0.0], [0.0, 1.0, 0.0]], "symmetric"),
    ],
)
def test_invalid_covariance_raises_an_error(n_data, covariance, message):
    with pytest.raises(ValueError, match=message):
        gaussian.score_errors(jax.random.key(0), n_data, covariance)
