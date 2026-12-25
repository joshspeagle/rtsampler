# SPDX-License-Identifier: MIT
"""Tests of the batches, of the ways to draw them, and of the driver."""

import jax
import jax.numpy as jnp
import logistic
import numpy as np
import pytest

from rtsampler import core
from rtsampler import kicks
from rtsampler.models import networks
from rtsampler.models import regression

KEY = jax.random.key(31)


@pytest.mark.parametrize("indices", [[3, 0, 5, 5], [7, 1, 2, 9, 4]])
def test_batch_from_losses_contains_the_scaled_gradients(indices: list) -> None:
    x = np.random.default_rng(1).normal(size=logistic.DIM)
    vector = np.random.default_rng(2).normal(size=logistic.DIM)
    weights = np.random.default_rng(3).normal(size=len(indices))
    rows = logistic.rows(x, indices)

    batch = logistic.model().batch(jnp.asarray(x), jnp.asarray(indices))

    np.testing.assert_allclose(batch.gram, rows @ rows.T, atol=1e-12)
    np.testing.assert_allclose(batch.mv(vector), rows @ vector, atol=1e-13)
    np.testing.assert_allclose(batch.rmv(weights), weights @ rows, atol=1e-13)


def test_loss_from_losses_is_the_sum_over_the_data() -> None:
    x = np.random.default_rng(4).normal(size=logistic.DIM)
    model = logistic.model()

    value, gradient = jax.value_and_grad(model.loss)(jnp.asarray(x))

    assert value == pytest.approx(logistic.loss(x), abs=1e-13)
    np.testing.assert_allclose(gradient, -logistic.score(x), atol=1e-13)


def test_prior_loss_is_divided_by_the_number_of_data() -> None:
    """The model equals one whose losses contain an N-th of the prior."""
    features = jnp.asarray(logistic.FEATURES)
    labels = jnp.asarray(logistic.LABELS)
    x = np.random.default_rng(8).normal(size=logistic.DIM)

    def datum_loss(x: jax.Array, index: jax.Array) -> jax.Array:
        logit = features[index] @ x
        return jnp.logaddexp(0.0, logit) - labels[index] * logit

    model = core.from_losses(
        logistic.DIM, logistic.N_DATA, datum_loss, lambda x: x @ x / 2
    )

    assert model.loss(jnp.asarray(x)) == pytest.approx(
        logistic.loss(x), abs=1e-13
    )
    rows = logistic.rows(x, np.arange(logistic.N_DATA))
    np.testing.assert_allclose(_rows(model, x), rows, atol=1e-13)


def _rows(model: core.Model, x: np.ndarray) -> np.ndarray:
    """Return the score estimates from all data, shape (N, D)."""
    batch = model.batch(jnp.asarray(x), jnp.arange(model.n_data))
    return np.asarray(jax.vmap(batch.rmv)(jnp.eye(model.n_data)))


def _network() -> core.Model:
    """Build a small network, whose batches never form their rows."""
    rng = np.random.default_rng(5)
    features = rng.normal(size=(9, 2))
    return networks.dense(features, rng.normal(size=9), (3, 1))


@pytest.mark.parametrize("build", [logistic.model, _network])
def test_reference_point_removes_the_noise_there_and_keeps_the_mean(
    build: object,
) -> None:
    model = build()
    x, point = np.random.default_rng(6).normal(size=(2, model.dim))

    changed = core.with_reference_point(model, jnp.asarray(point))

    scores = [-jax.grad(model.loss)(jnp.asarray(at)) for at in (x, point)]
    rows = _rows(changed, x)
    assert rows.std(0).min() > 1e-3
    np.testing.assert_allclose(rows.mean(0), scores[0], atol=1e-12)
    expected = _rows(model, x) - _rows(model, point) + scores[1]
    np.testing.assert_allclose(rows, expected, atol=1e-12)
    np.testing.assert_allclose(
        _rows(changed, point), np.tile(scores[1], (model.n_data, 1)), atol=1e-12
    )
    assert changed.loss is model.loss


def test_reference_point_of_a_linear_model_equals_its_closed_form() -> None:
    """The errors are -N a_i a_i'(x - p), minus their mean."""
    rng = np.random.default_rng(7)
    features, responses = rng.normal(size=(8, 3)), rng.normal(size=8)
    x, point = rng.normal(size=(2, 3))

    model = core.with_reference_point(
        regression.linear(features, responses), jnp.asarray(point)
    )

    slopes = features @ (x - point)
    score = features.T @ (responses - features @ point) - x
    expected = score - 8 * slopes[:, None] * features
    np.testing.assert_allclose(_rows(model, x), expected, atol=1e-12)
    # The arithmetic keeps the precision of the position.
    batch = model.batch(jnp.zeros(3, jnp.float32), jnp.arange(4))
    assert kicks.mean_score(batch).dtype == batch.gram.dtype == jnp.float32


def test_independent_batches_draw_every_datum_equally_often() -> None:
    n_steps, n_data, size = 10_000, 7, 6

    batches = core.independent_batches(KEY, n_steps, n_data, size)

    assert batches.shape == (n_steps, size)
    n_draws = n_steps * size
    counts = np.bincount(np.asarray(batches).ravel(), minlength=n_data)
    error = np.sqrt(n_draws * (1 / n_data) * (1 - 1 / n_data))
    assert len(counts) == n_data
    assert np.abs(counts - n_draws / n_data).max() < 4 * error
    # The first and the last draw of a batch agree as often as by chance.
    same = np.mean(batches[:, 0] == batches[:, -1])
    assert abs(same - 1 / n_data) < 4 * np.sqrt(1 / n_data / n_steps)


def test_split_halves_have_no_repeated_data_and_the_documented_variance() -> (
    None
):
    """The variance of the mean is that of independent draws times 6 / 7."""
    n_steps, n_data, size = 40_000, 8, 4
    values = np.array([3.0, -1.0, 2.0, -2.5, 0.5, 1.0, -4.0, 1.0])

    batches = np.asarray(core.split_halves(KEY, n_steps, n_data, size))

    assert batches.shape == (n_steps, size)
    halves = np.sort(batches.reshape(-1, size // 2), axis=1)
    assert (np.diff(halves, axis=1) > 0).all()
    squares = values[batches].mean(1) ** 2
    expected = values @ values / n_data / size * (1 - 1 / 7)
    error = squares.std() / np.sqrt(n_steps)
    assert abs(squares.mean() - expected) < 4 * error
    assert error < 0.02 * expected
    # The two halves of a batch are independent, so they share data.
    products = values[batches[:, :2]].mean(1) * values[batches[:, 2:]].mean(1)
    assert abs(products.mean()) < 4 * products.std() / np.sqrt(n_steps)


@pytest.mark.parametrize(("n_data", "left_out"), [(12, 0), (14, 2)])
def test_every_epoch_contains_a_datum_at_most_once(
    n_data: int, left_out: int
) -> None:
    """Eleven batches of 4 are three epochs of 3 batches and a part of one."""
    batches = np.asarray(core.shuffled_epochs(KEY, 11, n_data, 4))

    assert batches.shape == (11, 4)
    epochs = [batches[start : start + 3].ravel() for start in range(0, 11, 3)]
    for epoch in epochs:
        assert len(set(epoch)) == len(epoch)
        assert set(epoch) <= set(range(n_data))
    assert len(epochs[0]) == n_data - left_out
    assert not np.array_equal(epochs[0], epochs[1])


@pytest.mark.parametrize(
    ("draw", "size"),
    [
        (core.split_halves, 3),
        (core.split_halves, 0),
        (core.split_halves, 12),
        (core.shuffled_epochs, 6),
    ],
)
def test_impossible_batch_size_raises(draw: object, size: int) -> None:
    with pytest.raises(ValueError, match="batch_size"):
        draw(KEY, 10, 5, size)


def _add_noise(
    state: jax.Array, params: float, inputs: jax.Array, key: jax.Array
) -> tuple[jax.Array, core.Info]:
    """Add the inputs times the parameter and a uniform random number."""
    state = state + params * inputs + jax.random.uniform(key)
    return state, core.Info(state, 2)


def test_run_uses_the_key_of_the_iteration_and_stores_the_observation() -> None:
    end, info = core.run(
        _add_noise,
        jnp.zeros(()),
        10.0,
        jnp.arange(3.0),
        KEY,
        start=5,
        observe=jnp.square,
    )

    noise = [jax.random.uniform(jax.random.fold_in(KEY, t)) for t in (5, 6, 7)]
    states = np.cumsum(10 * np.arange(3) + np.array(noise))
    assert end == pytest.approx(states[-1], rel=1e-14)
    np.testing.assert_allclose(info.record, states**2, rtol=1e-14)
    np.testing.assert_array_equal(info.cost, [2, 2, 2])


def test_compiled_function_equals_the_function_and_keeps_no_copy() -> None:
    """The arrays that a function closes over are arguments of its program."""
    data = jnp.arange(12.0).reshape(4, 3)
    calls = []

    def function(x: dict[str, jax.Array], scale: jax.Array) -> tuple:
        calls.append(1)
        return data @ x["a"] * scale, {"sum": (data * scale).sum()}

    call = core.compiled(function)
    x = {"a": jnp.array([1.0, -2.0, 0.5])}

    first = call(x, 2.0)
    second = call(x, 3.0)

    np.testing.assert_allclose(first[0], 2 * data @ x["a"], rtol=1e-15)
    np.testing.assert_allclose(second[1]["sum"], 3 * 66.0, rtol=1e-15)
    assert len(calls) == 1  # traced once for both calls
    call({"a": x["a"].astype(jnp.float32)}, 2.0)
    assert len(calls) == 2


def test_products_of_a_batch_ask_for_the_full_precision_of_float32() -> None:
    batch = core.dense_batch(jnp.ones((4, 3), jnp.float32))
    programs = [
        jax.make_jaxpr(lambda rows: core.dense_batch(rows).gram)(
            jnp.ones((4, 3), jnp.float32)
        ),
        jax.make_jaxpr(batch.mv)(jnp.ones(3, jnp.float32)),
        jax.make_jaxpr(batch.rmv)(jnp.ones(4, jnp.float32)),
    ]
    for program in programs:
        products = [
            equation
            for equation in program.jaxpr.eqns
            if equation.primitive.name == "dot_general"
        ]
        assert products
        for equation in products:
            assert "HIGHEST" in str(equation.params["precision"])
