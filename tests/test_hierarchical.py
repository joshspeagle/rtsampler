# SPDX-License-Identifier: MIT
"""Tests of the hierarchical models: named parameters and a known posterior."""

import jax
import jax.numpy as jnp
import numpy as np
import pytest

from rtsampler.models import hierarchical

RNG = np.random.default_rng(5)
FEATURES = RNG.normal(size=(20, 2))
NUMBERS = RNG.normal(size=20)
GROUPS = np.arange(20) % 4
FACTORS = np.stack([GROUPS, np.arange(20) // 7], axis=1)


@pytest.mark.parametrize(
    ("groups", "n_groups"), [(GROUPS, 4), (FACTORS, (4, 3))]
)
def test_named_parameters_give_the_loss_of_the_model(groups, n_groups):
    priors = (-0.5, 0.4), (0.3, 0.7)
    model = hierarchical.linear(FEATURES, groups, NUMBERS, *priors)
    position = jax.random.normal(jax.random.key(0), (model.dim,))
    named = hierarchical.parameters(position, 2, n_groups, *priors)
    if groups.ndim == 1:
        varying = named["mean"] + named["effects"][groups]
        predictors = (FEATURES * varying).sum(1)
        n_scales = 2
    else:
        shifts = [
            effects[levels]
            for effects, levels in zip(named["effects"], groups.T, strict=True)
        ]
        predictors = FEATURES @ named["mean"] + sum(shifts)
        n_scales = 2
        assert [part.size for part in named["effects"]] == [4, 3]
    level = named["noise_scale"]
    errors = (NUMBERS - predictors) / level
    prior = position @ position / 2
    expected = errors @ errors / 2 + 20 * jnp.log(level) + prior
    np.testing.assert_allclose(model.loss(position), expected, rtol=1e-13)
    log_scales = position[2 : 2 + n_scales]
    np.testing.assert_allclose(
        named["scales"], jnp.exp(-0.5 + 0.4 * log_scales), rtol=1e-14
    )


def _simulated_labels():
    """Return data from a hierarchical logistic regression.

    There are 100 groups with 20 data each, an intercept and three slopes, and
    D = 408 coordinates. The truth is a draw from the prior.
    """
    keys = jax.random.split(jax.random.key(4), 3)
    features = jax.random.normal(keys[0], (2000, 4), jnp.float32)
    features = features.at[:, 0].set(1.0)
    groups = np.repeat(np.arange(100), 20)
    truth = jax.random.normal(keys[1], (408,), jnp.float32)
    eta = _predictors(truth, features, groups)
    labels = jax.random.bernoulli(keys[2], jax.nn.sigmoid(eta))
    return features, groups, labels, truth


@jax.jit
def _predictors(position, features, groups):
    mean, log_scales = position[:4], -1 + 0.5 * position[4:8]
    deviations = position[8:].reshape(100, 4)
    varying = mean + jnp.exp(log_scales) * deviations[groups]
    return (features * varying).sum(1)


def test_loss_and_curvature_of_a_model_with_408_parameters():
    features, groups, labels, truth = _simulated_labels()
    model = hierarchical.logistic(features, groups, labels)
    assert (model.dim, model.n_data) == (408, 2000)
    for seed in range(2):
        position = jax.random.normal(jax.random.key(seed), (408,))
        eta = _predictors(position, features, groups)
        terms = labels * eta - jnp.logaddexp(0.0, eta)
        expected = position @ position / 2 - terms.sum()
        np.testing.assert_allclose(model.loss(position), expected, rtol=1e-12)

    # Curvature at the truth, from 40 power steps. An older program computed the
    # stored value in single precision.
    truth = truth.astype(float)
    eta = np.asarray(_predictors(truth, features, groups))
    jacobian = np.asarray(jax.jacfwd(_predictors)(truth, features, groups))
    variances = np.exp(eta) / (1 + np.exp(eta)) ** 2
    vector = np.ones(408)
    for _ in range(40):
        vector = vector / np.linalg.norm(vector)
        product = vector + jacobian.T @ (variances * (jacobian @ vector))
        curvature, vector = vector @ product, product
    np.testing.assert_allclose(curvature, 435.4378662109375, rtol=1e-5)


@pytest.mark.parametrize(
    ("groups", "message"),
    [
        (GROUPS + 1, "without gaps"),
        (np.where(GROUPS == 2, 9, GROUPS), "without gaps"),
        (GROUPS + 0.5, "without gaps"),
        (FACTORS + [[0, 1]], "without gaps"),
        (GROUPS[:-1], "groups must have the shape"),
        (np.zeros((20, 1, 1), int), "groups must have the shape"),
    ],
)
def test_invalid_groups_raise_an_error(groups, message):
    with pytest.raises(ValueError, match=message):
        hierarchical.logistic(FEATURES, groups, NUMBERS > 0)


def test_invalid_priors_labels_and_positions_raise_an_error():
    with pytest.raises(ValueError, match="log_scale_prior must be positive"):
        hierarchical.logistic(FEATURES, GROUPS, NUMBERS > 0, (0.0, 0.0))
    with pytest.raises(ValueError, match="log_noise_prior must be positive"):
        hierarchical.linear(FEATURES, GROUPS, NUMBERS, (0.0, 1.0), (0.0, -1.0))
    with pytest.raises(ValueError, match="integers 0 to 1"):
        hierarchical.logistic(FEATURES, GROUPS, NUMBERS)
    with pytest.raises(ValueError, match="position must have the shape"):
        hierarchical.parameters(jnp.zeros(9), 2, 4)
