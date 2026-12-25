# SPDX-License-Identifier: MIT
import math

import counted
import jax
import jax.numpy as jnp
import numpy as np
import pytest
from scipy import linalg
from scipy import special

from rtsampler import core
from rtsampler import whitening
from rtsampler.models import gaussian
from rtsampler.models import regression


def tall_regression(n_data=300, dim=4, scales=1.0):
    """Features with different scales, and responses of a linear model."""
    rng = np.random.default_rng(5)
    features = rng.standard_normal((n_data, dim)) * [0.5, 1, 2, 4] * scales
    responses = features @ rng.standard_normal(dim)
    return features, responses + rng.standard_normal(n_data)


@pytest.mark.parametrize("shape", [(3,), (3, 3)])
def test_batches_in_new_coordinates_match_the_dense_matrices(shape):
    rng = np.random.default_rng(1)
    features, labels = rng.standard_normal((8, 3)), np.array([0, 1] * 4)
    model = regression.logistic(features, labels)
    center, factor = rng.standard_normal(3), rng.standard_normal(shape)
    new = whitening.Coordinates(jnp.asarray(center), jnp.asarray(factor))
    x, vector, weights = rng.standard_normal((3, 4))
    x, vector = x[:3], vector[:3]
    indices = np.array([1, 6, 3, 3])

    matrix = np.diag(factor) if factor.ndim == 1 else factor
    theta = center + matrix @ x
    residuals = labels - special.expit(features @ theta)
    rows = (8 * residuals[:, None] * features - theta)[indices] @ matrix
    centering = np.eye(4) - 1 / 4

    changed = whitening.transformed(model, new)
    batch = changed.batch(jnp.asarray(x), jnp.asarray(indices))
    pairs = {
        "gram": (
            centering @ batch.gram @ centering,
            centering @ rows @ rows.T @ centering,
        ),
        "mv": (centering @ batch.mv(vector), centering @ rows @ vector),
        "rmv": (batch.rmv(weights), weights @ rows),
        "loss": (changed.loss(jnp.asarray(x)), model.loss(jnp.asarray(theta))),
    }
    for name, (actual, expected) in pairs.items():
        np.testing.assert_allclose(actual, expected, atol=1e-11, err_msg=name)


def test_coordinates_of_another_dimension_raise():
    model = regression.linear(*tall_regression())
    wrong = whitening.Coordinates(jnp.zeros(4), jnp.eye(3))
    with pytest.raises(ValueError, match="4 parameters"):
        whitening.transformed(model, wrong)


def test_moments_contain_every_datum_once():
    features, responses = tall_regression()
    model = regression.linear(features, responses)
    theta = np.array([0.3, -0.2, 0.5, 0.1])
    residuals = responses - features @ theta
    rows = 300 * residuals[:, None] * features - theta
    mean, second = whitening.score_moments(model)(jnp.asarray(theta))
    np.testing.assert_allclose(mean, rows.mean(0), rtol=1e-11)
    np.testing.assert_allclose(second, rows.T @ rows / 300, rtol=1e-11)


def test_noise_at_the_mode_is_isotropic_in_whitened_coordinates():
    features, responses = tall_regression()
    model, count = counted.count_gradients(
        regression.linear(features, responses)
    )
    mean, covariance = regression.linear_posterior(features, responses)
    new, cost = whitening.whiten(model)
    assert cost == count[0]

    distance = np.linalg.solve(new.factor, mean - np.asarray(new.center))
    assert abs(distance).max() < 1e-4
    residuals = responses - features @ mean
    rows = (300 * residuals[:, None] * features - mean) @ new.factor
    np.testing.assert_allclose(rows.T @ rows / 300, 300 * np.eye(4), atol=0.1)
    # The model fits the data, so the posterior is close to the normal law.
    inverse = np.linalg.inv(new.factor)
    eigenvalues = np.linalg.eigvalsh(inverse @ covariance @ inverse.T)
    assert 0.7 < eigenvalues[0] < eigenvalues[-1] < 1.4


def test_whitening_does_not_depend_on_the_units_of_the_parameters():
    units = np.array([1e-9, 1.0, 1e3, 1e8])
    features, responses = tall_regression()
    model = regression.linear(features, responses)
    mode, _ = regression.linear_posterior(features, responses)
    other = whitening.transformed(
        model, whitening.Coordinates(jnp.zeros(4), jnp.asarray(units))
    )
    new, cost = whitening.whiten(model, mode)
    other_new, other_cost = whitening.whiten(other, mode / units)
    assert cost == other_cost == 300
    np.testing.assert_allclose(
        units[:, None] * other_new.factor, new.factor, rtol=1e-9, atol=1e-12
    )


def _collinear_features():
    features, _ = tall_regression()
    return np.column_stack([features[:, :3], features[:, :3].sum(1)])


@pytest.mark.parametrize(
    "features",
    [
        tall_regression(n_data=4)[0],
        tall_regression()[0] * [1, 1, 0, 1],
        _collinear_features(),
    ],
    ids=["as many data as parameters", "unused parameter", "collinear"],
)
def test_singular_scatter_matrix_gives_no_coordinates(features):
    responses = np.random.default_rng(0).standard_normal(len(features))
    model = regression.linear(features, responses, prior_scale=1e6)
    assert whitening.whiten(model)[0] is None


def test_search_in_a_curved_valley_finds_the_mode():
    """The valley of Rosenbrock's function, with constant score errors."""
    errors = jnp.asarray(
        gaussian.score_errors(jax.random.key(0), 50, np.eye(2))
    )

    def datum_loss(x, index):
        valley = (1 - x[0]) ** 2 + 100 * (x[1] - x[0] ** 2) ** 2
        return (valley - errors[index] @ (x - 1)) / 50

    new, _ = whitening.whiten(core.from_losses(2, 50, datum_loss))
    np.testing.assert_allclose(new.center, [1, 1], atol=1e-4)


def test_failed_search_for_the_mode_raises():
    """A plane separates the labels, so without a prior there is no mode."""
    features = np.random.default_rng(3).standard_normal((40, 2))
    labels = features[:, 0] > 0

    def datum_loss(x, index):
        eta = jnp.asarray(features)[index] @ x
        return jax.nn.softplus(eta) - jnp.asarray(labels)[index] * eta

    with pytest.raises(RuntimeError, match="search for the mode failed"):
        whitening.whiten(core.from_losses(2, 40, datum_loss))


def test_loss_that_is_not_finite_raises():
    model = regression.linear(*tall_regression())
    broken = model._replace(loss=lambda x: model.loss(x) * jnp.nan)
    broken = broken._replace(batch=lambda x, i: model.batch(x * jnp.nan, i))
    with pytest.raises(RuntimeError, match="search for the mode failed"):
        whitening.whiten(broken)


def test_mode_may_have_a_score_of_a_tenth_in_the_new_coordinates():
    """The mode is then right up to a tenth of a standard deviation.

    Version 0.2.0 allowed a hundredth, which 32-bit numbers do not reach if
    there are many data.
    """
    features, responses = tall_regression()
    model = regression.linear(features, responses)
    mode, covariance = regression.linear_posterior(features, responses)
    factor = np.asarray(whitening.whiten(model, mode)[0].factor)
    # From the mode this move gives the first new component the score -1.
    move = covariance @ np.linalg.inv(factor)[0]
    assert whitening.whiten(model, mode + 0.08 * move)[0] is not None
    with pytest.raises(ValueError, match="^mode is not a mode") as error:
        whitening.whiten(model, mode + 0.12 * move)
    assert "jax_enable_x64" not in str(error.value)


def test_error_in_32_bit_mode_tells_how_to_switch():
    features, responses = tall_regression()
    with (
        jax.enable_x64(False),
        pytest.raises(ValueError, match=r"'jax_enable_x64', True\)"),
    ):
        whitening.whiten(regression.linear(features, responses), np.zeros(4))


@pytest.mark.parametrize(
    ("curvatures", "most_products"),
    [
        # The products span all directions after one for each different value.
        ([1.0, 2.0, 4.0, 7.0, 11.0], 5),
        ([1.0] * 30 + [7.0] * 20, 2),
        ([3.0] * 8, 1),
        # One narrow direction among 199 similar ones.
        ([*np.linspace(0.9, 1.1, 199), 512.0], 3),
    ],
)
def test_search_for_the_largest_curvature_stops_at_a_small_residual(
    curvatures, most_products
):
    """A residual r bounds the error by r^2 over the gap to the next value."""
    dim, largest = len(curvatures), max(curvatures)
    axes = linalg.qr(np.random.default_rng(dim).standard_normal((dim, dim)))[0]
    hessian = jnp.asarray((axes * curvatures) @ axes.T)
    model, count = counted.count_gradients(
        core.Model(dim, 9, lambda x: x @ hessian @ x / 2, None)
    )
    found, cost = whitening.largest_curvature(
        model, jnp.ones(dim), jax.random.key(2)
    )
    others = [value for value in curvatures if value < largest]
    gap = largest - max(others, default=0.0)
    assert -1e-12 <= 1 - found / largest <= (1e-3) ** 2 * largest / gap
    assert cost == count[0]
    assert cost <= 2 * most_products * 9


def test_largest_curvature_of_a_dense_spectrum_is_a_close_lower_bound():
    # Twenty products do not resolve the end of 1,000 values without gaps.
    curvatures = jnp.linspace(0.5, 1.5, 1000)
    model = core.Model(1000, 3, lambda x: curvatures @ x**2 / 2, None)
    for seed in range(5):
        found, cost = whitening.largest_curvature(
            model, jnp.zeros(1000), jax.random.key(seed)
        )
        assert 0.98 * 1.5 < found <= 1.5
        assert cost <= 2 * 20 * 3


@pytest.mark.parametrize("mode", [np.zeros(4), np.zeros(3), math.nan])
def test_wrong_mode_raises(mode):
    model = regression.linear(*tall_regression())
    with pytest.raises(ValueError, match="^mode "):
        whitening.whiten(model, mode)
