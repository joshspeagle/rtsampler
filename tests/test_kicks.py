# SPDX-License-Identifier: MIT
"""Tests of the exact kick and of the functions of the noise covariance."""

import itertools

import jax
import jax.numpy as jnp
import numpy as np
import pytest
import reference

from rtsampler import core
from rtsampler import kicks


def _rows(size: int, dim: int, seed: int) -> np.ndarray:
    """Draw score estimates with a common part and unequal scales."""
    rng = np.random.default_rng(seed)
    scales = 10 ** rng.uniform(-1, 1, dim)
    return rng.normal(size=(size, dim)) * scales + 5 * rng.normal(size=dim)


def _relative_error(value: jax.Array, expected: np.ndarray) -> float:
    """Return |value - expected| / |expected|."""
    difference = np.linalg.norm(np.asarray(value) - expected)
    return float(difference / np.linalg.norm(expected))


@pytest.mark.parametrize("angle", [1e-6, 1e-4, 1e-2, 0.3, 1.5, 3.0])
@pytest.mark.parametrize(
    "rapidity", [1e-8, 1e-3, 0.5, 5.0, 17.0, 40.0, 300.0, 800.0]
)
def test_kick_at_any_angle_matches_420_digits(
    angle: float, rapidity: float
) -> None:
    """The angle is measured from the direction opposite to the score."""
    rng = np.random.default_rng(1)
    target, other = np.linalg.qr(rng.normal(size=(5, 2)))[0].T
    direction = -np.cos(angle) * target + np.sin(angle) * other

    turned, log_z = kicks.kick(
        jnp.asarray(direction), jnp.asarray(rapidity * target)
    )

    expected, expected_log_z = reference.kick(direction, rapidity * target)
    np.testing.assert_allclose(turned, expected, rtol=0, atol=1e-10)
    np.testing.assert_allclose(log_z, expected_log_z, rtol=0, atol=1e-10)


@pytest.mark.parametrize("rapidity", [1e-3, 5.0, 800.0])
def test_kick_against_an_opposite_score_keeps_the_direction(
    rapidity: float,
) -> None:
    direction = jnp.array([1.0, 0.0, 0.0])

    turned, log_z = kicks.kick(direction, -rapidity * direction)

    np.testing.assert_array_equal(turned, direction)
    np.testing.assert_allclose(log_z, -rapidity, rtol=1e-15)


def test_kick_without_a_score_returns_the_same_direction() -> None:
    direction = kicks.unit(jnp.array([0.3, -0.2, 0.7]))

    turned, log_z = kicks.kick(direction, jnp.zeros(3))

    np.testing.assert_array_equal(turned, direction)
    assert log_z == 0


def test_kick_with_a_nan_score_returns_nan() -> None:
    direction = jnp.array([1.0, 0.0])

    turned, log_z = kicks.kick(direction, jnp.array([jnp.nan, 1.0]))

    assert jnp.isnan(turned).all()
    assert jnp.isnan(log_z)


def test_two_kicks_by_the_same_score_equal_one_kick_by_twice_the_score() -> (
    None
):
    rng = np.random.default_rng(2)
    direction = kicks.unit(jnp.asarray(rng.normal(size=6)))
    impulse = jnp.asarray(rng.normal(size=6))

    halfway, first = kicks.kick(direction, impulse)
    twice, second = kicks.kick(halfway, impulse)
    once, log_z = kicks.kick(direction, 2 * impulse)

    np.testing.assert_allclose(twice, once, atol=1e-14)
    np.testing.assert_allclose(first + second, log_z, atol=1e-14)


def test_kick_of_a_float32_direction_returns_float32() -> None:
    direction = jnp.array([0.6, 0.8], jnp.float32)

    turned, log_z = kicks.kick(direction, jnp.array([1.0, 2.0], jnp.float64))

    assert turned.dtype == log_z.dtype == jnp.float32


@pytest.mark.parametrize("strength", [0.0, 0.05, 3.0])
def test_partial_refresh_matches_its_formula(strength: float) -> None:
    key = jax.random.key(3)
    direction = np.array([0.6, 0.0, -0.8, 0.0])
    noise = np.asarray(jax.random.normal(key, (4,)))

    refreshed = kicks.partial_refresh(key, jnp.asarray(direction), strength)

    expected = reference.refresh_direction(direction, strength, noise)
    np.testing.assert_allclose(refreshed, expected, atol=1e-15)


def test_partial_refresh_of_small_strength_has_the_documented_mean_cosine() -> (
    None
):
    dim, strength, n_draws = 20, 0.02, 20_000
    direction = kicks.unit(jnp.ones(dim))
    keys = jax.random.split(jax.random.key(4), n_draws)

    refreshed = jax.vmap(kicks.partial_refresh, (0, None, None))(
        keys, direction, strength
    )

    loss = 1 - np.asarray(refreshed @ direction)
    expected = strength**2 * (dim - 1) / 2
    # The next term of the expansion is smaller by the factor nu^2 D.
    tolerance = 4 * loss.std() / np.sqrt(n_draws) + strength**2 * dim * expected
    assert abs(loss.mean() - expected) < tolerance


@pytest.mark.parametrize("size", [1, 5, 8])
def test_mean_score_contains_every_row(size: int) -> None:
    rows = _rows(size, 3, 5)

    score = kicks.mean_score(core.dense_batch(jnp.asarray(rows)))

    np.testing.assert_allclose(score, rows.mean(0), atol=1e-14)


@pytest.mark.parametrize("size", [2, 9, 10])
def test_both_forms_of_the_thermometer_match_its_formula(size: int) -> None:
    """The Gram matrix and G v may lack terms that all data share."""
    rows = _rows(size, 3, 12)
    velocity = np.random.default_rng(13).normal(size=3)
    batch = core.dense_batch(jnp.asarray(rows))
    offsets = rows @ np.ones(3)
    reduced = batch._replace(
        gram=batch.gram - offsets[:, None] - offsets[None] + 3.0
    )

    reading = kicks.thermometer(batch, jnp.asarray(velocity))
    readings = [
        kicks.thermometer_from_products(batch, rows @ velocity),
        kicks.thermometer_from_products(reduced, rows @ velocity - 7.0),
    ]

    expected = reference.thermometer(velocity, rows)
    np.testing.assert_allclose(reading, expected, rtol=1e-13)
    # The part that all rows share cancels only after the products are formed.
    np.testing.assert_allclose(readings, expected, rtol=1e-12)


def test_thermometer_of_two_equal_halves_is_nan() -> None:
    """Halves with the same rows in another order differ by rounding errors."""
    equal = core.dense_batch(jnp.ones((4, 3)))
    rows = jnp.asarray(_rows(5, 3, 16))
    permuted = core.dense_batch(jnp.concatenate([rows, rows[::-1]]))

    assert jnp.isnan(kicks.thermometer(equal, jnp.ones(3)))
    for batch in (equal, permuted):
        projections = batch.mv(jnp.ones(3))
        assert jnp.isnan(kicks.thermometer_from_products(batch, projections))


def test_thermometer_of_one_datum_is_nan() -> None:
    batch = core.dense_batch(jnp.ones((1, 3)))

    assert jnp.isnan(kicks.thermometer(batch, jnp.ones(3)))


@pytest.mark.parametrize(("size", "dim"), [(7, 3), (12, 40)])
@pytest.mark.parametrize(
    "function",
    [
        lambda z: jnp.minimum(z, 1.5),
        lambda z: jnp.sqrt(jnp.maximum(1 - z / 2, 0.0)),
        lambda z: (0.9 - z / 4) / (1.1 + z / 4),
        lambda z: jnp.exp(-z / 2),
    ],
    ids=["limit", "root", "midpoint", "exponential"],
)
def test_covariance_weights_match_the_function_of_the_dense_matrix(
    function: object, size: int, dim: int
) -> None:
    rows = _rows(size, dim, 6)
    vector = np.random.default_rng(7).normal(size=dim)
    scale = 3.0 / np.linalg.eigvalsh(reference.scatter(rows))[-1]
    batch = core.dense_batch(jnp.asarray(rows))

    weights = kicks.covariance_weights(
        batch, jnp.asarray(vector), scale, function
    )

    dense = reference.matrix_function(scale * reference.scatter(rows), function)
    value = function(0.0) * vector + batch.rmv(weights)
    assert _relative_error(value, dense @ vector) < 1e-13
    np.testing.assert_allclose(weights.sum(), 0.0, atol=1e-14)


def test_centered_gram_contains_products_of_deviations_from_each_half() -> None:
    rows = _rows(10, 3, 14)

    gram = kicks.centered_gram(core.dense_batch(jnp.asarray(rows)))

    centers = np.repeat([rows[:5].mean(0), rows[5:].mean(0)], 5, axis=0)
    deviations = rows - centers
    scale = np.abs(rows @ rows.T).max()
    np.testing.assert_allclose(
        gram, deviations @ deviations.T, rtol=0, atol=1e-14 * scale
    )


@pytest.mark.parametrize(("size", "dim"), [(4, 1), (10, 3), (12, 40)])
@pytest.mark.parametrize("largest", [1.4, 6.0])
def test_damping_weights_match_the_definition_with_dense_matrices(
    size: int, dim: int, largest: float
) -> None:
    """The cap acts in the cases with the largest eigenvalue 6."""
    rows = _rows(size, dim, 8)
    velocity = np.random.default_rng(9).normal(size=dim)
    tops = [
        np.linalg.eigvalsh(estimate)[-1]
        for estimate in reference.half_covariances(rows, 1.0, 0.8)
    ]
    step_size = np.sqrt(largest / max(tops))
    batch = core.dense_batch(jnp.asarray(rows))

    weights, found = kicks.damping_weights(
        batch, batch.mv(velocity), step_size, variance_factor=0.8
    )

    expected = reference.damping_matrix(rows, step_size, 0.8) @ velocity
    value = velocity + batch.rmv(weights)
    assert np.linalg.norm(value - expected) < 1e-13 * np.linalg.norm(velocity)
    expected_tops = step_size**2 * np.array(tops)
    np.testing.assert_allclose(found, expected_tops, rtol=0, atol=1e-13)


def test_weights_do_not_depend_on_terms_that_all_data_share() -> None:
    """A model may leave the prior out of the Gram matrix and of G v."""
    rows = jnp.asarray(_rows(12, 40, 10))
    vector = jnp.linspace(-1.0, 1.0, 40)
    full = core.dense_batch(rows)
    offsets = rows @ jnp.ones(40)
    reduced = full._replace(
        gram=full.gram - offsets[:, None] - offsets[None] + 3.0,
        mv=lambda v: rows @ v - 7.0,
    )

    for function in (_damping, _exponential_damping):
        for ours, theirs in zip(
            function(full, vector, 0.1),
            function(reduced, vector, 0.1),
            strict=True,
        ):
            np.testing.assert_allclose(ours, theirs, rtol=0, atol=1e-14)


def _damping(
    batch: core.Batch, velocity: jax.Array, step_size: float
) -> tuple[jax.Array, jax.Array]:
    """Call `kicks.damping_weights` for a velocity."""
    return kicks.damping_weights(batch, batch.mv(velocity), step_size)


def _exponential_damping(
    batch: core.Batch, vector: jax.Array, step_size: float
) -> tuple[jax.Array]:
    """Apply exp(-Z) with the covariance Z of the noise in the kick h g."""
    size = batch.gram.shape[0]
    scale = step_size**2 / (size * (size - 1))
    return (
        kicks.covariance_weights(batch, vector, scale, lambda z: jnp.exp(-z)),
    )


@pytest.mark.parametrize("function", [_damping, _exponential_damping])
def test_common_part_of_the_scores_does_not_enter_the_corrections(
    function: object,
) -> None:
    """The scores of 20 batches have a common part of 100 times their noise.

    The Gram matrix contains the square of the common part. Its rounding error
    2e-16 is 2e-12 relative to the square of the noise.
    """
    noise = jnp.asarray(np.random.default_rng(15).normal(size=(20, 12, 40)))
    vector = jnp.linspace(0.0, 1.0, 40)

    def change(rows: jax.Array) -> jax.Array:
        batch = core.dense_batch(rows)
        return batch.rmv(function(batch, vector, 1.0)[0])

    changes = jax.jit(jax.vmap(change))
    expected = changes(noise)
    np.testing.assert_allclose(
        changes(noise + 100.0), expected, rtol=0, atol=2e-12
    )
    assert jnp.abs(expected).max() > 0.1


def test_damping_of_a_batch_without_noise_is_zero() -> None:
    batch = core.dense_batch(jnp.tile(jnp.array([3.0, -1.0, 2.0]), (10, 1)))

    weights, tops = _damping(batch, jnp.ones(3), 0.5)

    np.testing.assert_array_equal(weights, jnp.zeros(10))
    np.testing.assert_allclose(tops, 0.0, atol=1e-14)


@pytest.mark.parametrize("replace", [True, False])
def test_mean_damping_removes_the_heat_of_the_batches(replace: bool) -> None:
    """The linear part of the damping is half of the true covariance Z.

    All batches are enumerated, for independent draws and for halves without
    repeated data. The factor of the second case is 1 - B / (2 N).
    """
    n_data, size, dim = 5, 4, 3
    errors = _rows(n_data, dim, 11)
    errors -= errors.mean(0)
    if replace:
        batches = np.array(list(itertools.product(range(n_data), repeat=size)))
        factor = 1.0
    else:
        halves = list(itertools.permutations(range(n_data), size // 2))
        batches = np.array(
            [a + b for a, b in itertools.product(halves, repeat=2)]
        )
        factor = 1 - size / (2 * n_data)

    def damped(
        indices: jax.Array, velocity: jax.Array, variance: jax.Array
    ) -> jax.Array:
        batch = core.dense_batch(jnp.asarray(errors)[indices])
        weights, _ = kicks.damping_weights(
            batch, batch.mv(velocity), jnp.sqrt(variance), factor, cut=jnp.inf
        )
        return batch.rmv(weights)

    over_batches = jax.vmap(damped, (0, None, None))
    over_all = jax.jit(jax.vmap(over_batches, (None, 0, None)))
    first = over_all(batches, jnp.eye(dim), 2.0).mean(1)
    second = over_all(batches, jnp.eye(dim), 1.0).mean(1)
    # Without the cap the damping is a h^2 + b h^4, so this combination is the
    # term a h^2 at h^2 = 2.
    linear = 4 * second - first

    means = errors[batches].mean(1)
    true = 2.0 * means.T @ means / len(means)
    np.testing.assert_allclose(linear, -true / 2, rtol=0, atol=1e-14)
    assert true.max() > 0.1


@pytest.mark.parametrize("size", [2, 5])
def test_damping_with_a_batch_without_two_variances_raises(size: int) -> None:
    batch = core.dense_batch(jnp.ones((size, 3)))

    with pytest.raises(ValueError, match="batch_size"):
        _damping(batch, jnp.ones(3), 0.1)
