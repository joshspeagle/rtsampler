# SPDX-License-Identifier: MIT
import math

import counted
import jax
import jax.numpy as jnp
import numpy as np
from scipy import special

from rtsampler import core
from rtsampler import pilot_run
from rtsampler.models import gaussian
from rtsampler.models import regression


def axis_errors(n_data, dim):
    """Errors along the axes, so that d_i d_j = 0 for i != j."""
    errors = np.zeros((n_data, dim))
    rows = np.arange(n_data)
    signs = np.where(rows % (2 * dim) < dim, 1.0, -1.0)
    errors[rows, rows % dim] = signs * (1 + rows % dim)
    return errors


def heavy_errors(n_data, dim):
    """Centered normal vectors with very different lengths."""
    rng = np.random.default_rng(2)
    lengths = np.where(np.arange(n_data) % 10 == 0, 3.0, 0.5)
    errors = lengths[:, None] * rng.standard_normal((n_data, dim))
    return errors - errors.mean(0)


def kurtosis_and_error(errors, n_draws):
    """Kurtosis of the data, and the standard error of its estimate."""
    dim = errors.shape[1]
    squares = errors**2
    products = squares.sum(1) ** 2 - (squares**2).sum(1)
    products = products / (dim * (dim - 1))
    sizes = squares.mean(1)
    kurtosis = products.mean() / sizes.mean() ** 2
    influence = products / sizes.mean() ** 2 - 2 * kurtosis * sizes / (
        sizes.mean()
    )
    return kurtosis, influence.std() / math.sqrt(n_draws)


def check_covariance(noise, errors, group_size):
    """Compare an estimate with the exact covariance of the data.

    The covariance of n draws around their mean has the variance
    Var(d_i d_j) / n + (C_ii C_jj + C_ij^2) / (n (n - 1)).
    """
    products = errors[:, :, None] * errors[:, None, :]
    exact = products.mean(0)
    others = np.outer(np.diag(exact), np.diag(exact)) + exact**2
    variance = products.var(0) + others / (group_size - 1)
    tolerance = 4 * np.sqrt(variance / noise.n_gradients)
    assert (abs(noise.covariance - exact) < tolerance).all()


def test_all_data_are_used_if_they_are_few():
    rng = np.random.default_rng(0)
    features, labels = rng.standard_normal((60, 3)), np.arange(60) % 2
    model, count = counted.count_gradients(
        regression.logistic(features, labels)
    )
    positions = rng.standard_normal((5, 3))
    noise = pilot_run.measure_noise(
        model, jax.random.key(0), jnp.asarray(positions), 0.1
    )
    assert noise.n_gradients == count[0] == 5 * 60
    assert noise.dilution == 0
    expected = np.zeros((3, 3))
    for theta in positions:
        residuals = labels - special.expit(features @ theta)
        rows = 60 * residuals[:, None] * features
        expected += np.cov(rows.T, bias=True) / 5
    np.testing.assert_allclose(noise.covariance, expected, rtol=1e-11)


def test_sample_has_the_size_that_the_accuracy_needs():
    errors = axis_errors(900, 3)
    model, count = counted.count_gradients(
        gaussian.gaussian(np.ones(3), errors)
    )
    positions = jnp.zeros((50, 3))
    noise = pilot_run.measure_noise(model, jax.random.key(1), positions, 0.02)
    # 4 D / 0.02^2 = 30,000, in 3 groups with 200 + 1 data for each position.
    assert noise.n_gradients == count[0] == 50 * 3 * 201
    # The products d_i d_j vanish for i != j, apart from the error of the means.
    assert noise.dilution < 0.02 * 3 / 30_000
    check_covariance(noise, errors, 201)


def test_groups_of_two_data_give_an_unbiased_covariance():
    errors = heavy_errors(1000, 3)
    model = gaussian.gaussian(np.ones(3), errors)
    # The mean score of -50 at these positions is not a part of the noise.
    positions = jnp.full((4000, 3), 50.0)
    sums = pilot_run._sample_noise(model, jax.random.key(4), positions, 4000)
    assert sums.n_gradients == 2 * 4000
    covariance = sums.scatter / sums.degrees
    noise = pilot_run.Noise(covariance, 0.0, sums.n_gradients)
    check_covariance(noise, errors, 2)


def test_noise_with_heavy_tails_needs_a_larger_sample():
    errors = heavy_errors(5000, 4)
    model, count = counted.count_gradients(
        gaussian.gaussian(np.ones(4), errors)
    )
    positions = jnp.zeros((50, 4))
    noise = pilot_run.measure_noise(model, jax.random.key(2), positions, 0.05)
    assert noise.n_gradients == count[0]

    n_needed = 4 * 4 / 0.05**2
    kurtosis, error = kurtosis_and_error(errors, n_needed)
    assert kurtosis > 5
    assert abs(noise.n_gradients / n_needed - kurtosis) < 4 * error + 0.05
    kurtosis, error = kurtosis_and_error(errors, noise.n_gradients)
    estimate = noise.dilution * noise.n_gradients / 4
    assert abs(estimate - kurtosis) < 4 * error + 0.05
    check_covariance(noise, errors, 100)


def test_large_extension_is_replaced_by_all_data():
    errors = heavy_errors(200, 4)
    model, count = counted.count_gradients(
        gaussian.gaussian(np.ones(4), errors)
    )
    positions = jnp.zeros((50, 4))
    # 50 N lies between 4 D / 0.05^2 = 6,400 and the extension for heavy tails.
    noise = pilot_run.measure_noise(model, jax.random.key(3), positions, 0.05)
    assert noise.n_gradients == count[0] == 50 * 200 + 50 * 129
    assert noise.dilution == 0
    np.testing.assert_allclose(
        noise.covariance, errors.T @ errors / 200, atol=1e-10
    )


def test_pilot_run_reaches_the_bulk_from_the_mode():
    dim, step_size = 1000, math.sqrt(0.06)
    one = core.Model(dim, 7, lambda x: x @ x / 2, None)
    model, count = counted.count_gradients(one)
    positions = pilot_run.find_positions(
        model, jax.random.key(4), jnp.zeros(dim), step_size
    )
    assert count[0] == 7 * pilot_run.N_STEPS
    assert positions.shape == (50, dim)
    variances = (positions**2).mean(1)
    expected = 1 - step_size**2 / 6
    assert abs(variances - expected).max() < 5 * math.sqrt(2 / dim)
    assert abs(variances.mean() - expected) < 5 * math.sqrt(2 / (50 * dim))
