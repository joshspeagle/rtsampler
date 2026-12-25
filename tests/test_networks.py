# SPDX-License-Identifier: MIT
"""Tests of the networks: predictions, known posteriors and memory."""

import math
import re

import jax
import jax.numpy as jnp
import numpy as np
import pytest

from rtsampler.models import networks

RNG = np.random.default_rng(6)
INPUTS = RNG.normal(size=(9, 3))
NUMBERS = RNG.normal(size=9)
LABELS = (NUMBERS > 0).astype(int)
CLASSES = np.arange(9) % 3


@pytest.mark.parametrize(
    ("likelihood", "responses", "n_outputs"),
    [("normal", NUMBERS, 1), ("logistic", LABELS, 1), ("softmax", CLASSES, 3)],
)
@pytest.mark.parametrize("weight_scale", [None, 0.7])
def test_predictions_from_named_parameters_give_the_loss_of_the_model(
    likelihood, responses, n_outputs, weight_scale
):
    widths = (5, n_outputs)
    model = networks.dense(
        INPUTS,
        responses,
        widths,
        "swish",
        likelihood,
        noise_scale=0.5,
        weight_scale=weight_scale,
        bias_scale=2.0,
    )
    position = jax.random.normal(jax.random.key(0), (model.dim,))
    named = networks.parameters(position, 3, widths, weight_scale, 2.0)
    outputs = networks.predict(named, jnp.asarray(INPUTS), "swish")
    assert outputs.shape == (9, n_outputs)
    misfits = {
        "normal": 2 * (outputs[:, 0] - NUMBERS) ** 2,
        "logistic": jnp.logaddexp(0.0, (1 - 2 * LABELS) * outputs[:, 0]),
        "softmax": -jax.nn.log_softmax(outputs)[np.arange(9), CLASSES],
    }
    expected = misfits[likelihood].sum() + position @ position / 2
    np.testing.assert_allclose(model.loss(position), expected, rtol=1e-13)


def test_predictions_ask_for_the_full_precision_of_float32():
    # See the test of the same property for the batches of all models.
    named = networks.parameters(jnp.zeros(26, jnp.float32), 3, (5, 1))
    inputs = jnp.asarray(INPUTS, jnp.float32)
    program = jax.jit(networks.predict).lower(named, inputs).as_text()
    products = [line for line in program.splitlines() if "dot_general" in line]
    assert len(products) == 2
    assert all("[HIGHEST, HIGHEST]" in line for line in products)


@jax.jit
def _outputs(position, inputs):
    """Evaluate a network with 10 inputs and 100 tanh units."""
    weights = position[:1000].reshape(10, 100)
    biases, last = position[1000:1100], position[1100:1200]
    return position[1200] + jnp.tanh(biases + inputs @ weights) @ last


@pytest.mark.parametrize(
    ("noise_scale", "stored"), [(0.1, 503016.4375), (1.0, 5031.16015625)]
)
def test_loss_and_curvature_of_a_network_with_1201_parameters(
    noise_scale, stored
):
    """D = 1,201 and N = 300, with a draw from the prior as truth."""
    keys = jax.random.split(jax.random.key(3), 3)
    inputs = jax.random.normal(keys[0], (300, 10), jnp.float32)
    truth = jax.random.normal(keys[1], (1201,), jnp.float32)
    noise = jax.random.normal(keys[2], (300,), jnp.float32)
    responses = _outputs(truth, inputs) + noise_scale * noise
    model = networks.dense(
        inputs, responses, (100, 1), noise_scale=noise_scale, weight_scale=1.0
    )
    assert (model.dim, model.n_data) == (1201, 300)
    for seed in range(2):
        position = jax.random.normal(jax.random.key(seed), (1201,))
        errors = (responses - _outputs(position, inputs)) / noise_scale
        expected = (errors @ errors + position @ position) / 2
        np.testing.assert_allclose(model.loss(position), expected, rtol=1e-12)

    # Curvature at the truth, from 40 power steps. An older program computed the
    # stored values in single precision on a graphics card.
    jacobian = np.asarray(jax.jacrev(_outputs)(truth.astype(float), inputs))
    jacobian = jacobian / noise_scale
    vector = np.ones(1201)
    for _ in range(40):
        vector = vector / np.linalg.norm(vector)
        product = vector + jacobian.T @ (jacobian @ vector)
        curvature, vector = vector @ product, product
    np.testing.assert_allclose(curvature, stored, rtol=3e-5)


def _wide_network():
    """Return a network with D = 42,601 and a function of its batch."""
    model = networks.dense(
        np.tile(INPUTS, (1, 3))[:, :9], NUMBERS, (200, 200, 1), "softplus"
    )

    def operations(position, vector, weights):
        batch = model.batch(position, jnp.array([0, 4, 4, 7, 1, 2, 8, 3]))
        return batch.gram, batch.mv(vector), batch.rmv(weights)

    return model, operations


def test_batch_of_a_wide_network_never_forms_the_matrix_of_scores():
    """No array is larger than a vector with D entries."""
    model, operations = _wide_network()
    vector = jnp.zeros(model.dim)
    program = str(jax.make_jaxpr(operations)(vector, vector, jnp.zeros(8)))
    shapes = re.findall(r"\bf64\[([\d,]+)\]", program)
    sizes = [math.prod(map(int, shape.split(","))) for shape in shapes]
    assert max(sizes) == model.dim


def test_operations_of_a_wide_network_are_consistent():
    """For weights c with sum zero, c.Gv = v.G'c and |G'c|^2 = c'GG'c."""
    model, operations = _wide_network()
    keys = jax.random.split(jax.random.key(1), 3)
    position, vector = jax.random.normal(keys[0], (2, model.dim))
    weights = jax.random.normal(keys[1], (8,))
    weights = weights - weights.mean()
    operations = jax.jit(operations)
    gram, along, combined = operations(position, vector, weights)
    np.testing.assert_allclose(weights @ along, vector @ combined, rtol=1e-11)
    squared = combined @ combined
    np.testing.assert_allclose(weights @ gram @ weights, squared, rtol=1e-11)


@pytest.mark.parametrize(
    ("changes", "message"),
    [
        ({"widths": ()}, "widths must be positive"),
        ({"widths": (0, 1)}, "widths must be positive"),
        ({"widths": (4, 2)}, "last entry of widths must be"),
        ({"activation": "relu"}, "activation must be one of"),
        ({"likelihood": "poisson"}, "likelihood must be one of"),
        ({"likelihood": "logistic"}, "integers 0 to 1"),
        ({"noise_scale": 0.0}, "noise_scale must be positive"),
        ({"weight_scale": (1.0,)}, "weight_scale needs one number"),
        ({"weight_scale": (1.0, -1.0)}, "weight_scale must be positive"),
        ({"bias_scale": 0.0}, "bias_scale must be positive"),
        ({"responses": NUMBERS[:3]}, "responses needs one row"),
        (
            {"likelihood": "softmax", "responses": CLASSES, "widths": (4, 2)},
            "integers 0 to 1",
        ),
    ],
)
def test_invalid_arguments_raise_an_error(changes, message):
    arguments = {"features": INPUTS, "responses": NUMBERS, "widths": (4, 1)}
    with pytest.raises(ValueError, match=message):
        networks.dense(**(arguments | changes))
