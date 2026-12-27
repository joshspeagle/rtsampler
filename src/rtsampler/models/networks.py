# SPDX-License-Identifier: MIT
"""Bayesian neural networks made of dense layers.

A layer maps its inputs a to a W + b, and an activation function follows in all
layers but the last. The weights and biases have independent normal priors with
mean zero. The coordinates x are their values in units of the prior standard
deviations and so have standard normal priors. These are networks as in the
proposition "Models with a descent field" (Online Appendix 1 of the thermostat
paper).

**Batches without per-datum gradients.** The gradient of the loss of one datum
in the weights of a layer is the outer product of the inputs of the layer and of
the derivative of the loss in its outputs. One forward and one backward pass
give these factors for all data of a batch. If A and E contain them as rows, the
Gram matrix of the scores is the sum over the layers of (A A') * (E E') entry by
entry, and a product G'c is one more backward pass with the weights c. The
(B, D) matrix G itself is never formed.

The arithmetic uses the float type of the coordinates, so a run in single
precision only needs a start in single precision. The loss is added up in double
precision if JAX has it enabled.

Typical usage example:

```python
widths = (50, 50, 1)
model = networks.dense(features, responses, widths)
start = jax.random.normal(key, (model.dim,))  # A draw from the prior.
named = networks.parameters(start, features.shape[1], widths)
outputs = networks.predict(named, new_features)
```
"""

from collections.abc import Callable, Sequence
import math
from typing import Any, NamedTuple, TypeAlias

import jax
import jax.numpy as jnp

from rtsampler import core
from rtsampler.models import _parts

_ACTIVATIONS = {
    "tanh": jnp.tanh,
    "softplus": jax.nn.softplus,
    "swish": jax.nn.swish,
}
_LIKELIHOODS = ("normal", "logistic", "softmax")

_Named: TypeAlias = dict[str, list[jax.Array]]
_Loss: TypeAlias = Callable[[jax.Array, jax.Array], jax.Array]


class _Layer(NamedTuple):
    """Size and prior scales of one layer.

    Its coordinates form a matrix with the shape (n_inputs + 1, n_outputs). The
    last row holds the biases.
    """

    n_inputs: int
    n_outputs: int
    weight_scale: float
    bias_scale: float


class _Factors(NamedTuple):
    """Scores of a batch in one layer, as outer products of two rows.

    Attributes:
        inputs: Inputs of the layer in units of the prior scale of the weights,
            and the prior scale of the biases as last column, shape
            (B, n_inputs + 1).
        slopes: Derivatives of -N L_j in the outputs of the layer without the
            prior, shape (B, n_outputs).
    """

    inputs: jax.Array
    slopes: jax.Array


def dense(
    features: Any,
    responses: Any,
    widths: Sequence[int],
    activation: str = "tanh",
    likelihood: str = "normal",
    noise_scale: float = 1.0,
    weight_scale: float | Sequence[float] | None = None,
    bias_scale: float = 1.0,
) -> core.Model:
    """Build the posterior of a network with dense layers.

    Args:
        features: Inputs of the network, shape (N, n_inputs).
        responses: Numbers with the shape (N,) or (N, K) for the normal
            likelihood, labels 0 or 1 with the shape (N,) for the logistic
            likelihood, and classes from 0 to K - 1 with the shape (N,) for the
            softmax likelihood.
        widths: Number of outputs of each layer. The last one is the number K of
            outputs of the network, which is 1 for the logistic likelihood and
            the number of classes for the softmax likelihood.
        activation: "tanh", "softplus" or "swish".
        likelihood: "normal", "logistic" or "softmax".
        noise_scale: Standard deviation of the normal likelihood in units of the
            responses. The other likelihoods do not use it.
        weight_scale: Prior standard deviation of the weights, one number or one
            for each layer. By default it is 1 / sqrt(n) in a layer with n
            inputs, so that the outputs of wide layers stay of order one.
        bias_scale: Prior standard deviation of the biases.

    Returns:
        The model. The coordinates are ordered by layers, in each layer first
        the weights, input by input, and then the biases. The draws of a sampler
        are in units of the prior, and `parameters` turns them into weights and
        biases. For the outputs at new inputs in place of the draws use
        `observe=lambda x: predict(parameters(x, n_inputs, widths), inputs)`,
        with the same scales and activation as here if they are not the
        defaults.

    Raises:
        ValueError: If the responses do not suit the likelihood or an argument
            has a value that is not listed above.
    """
    inputs = _parts.float_array("features", features, 2)
    n_data, n_inputs = inputs.shape
    layers = _layers(n_inputs, widths, weight_scale, bias_scale)
    activate = _look_up(activation)
    targets, datum_loss = _likelihood(
        likelihood, responses, n_data, widths[-1], noise_scale
    )

    def loss(x: jax.Array) -> jax.Array:
        named = _scale(x, layers)
        outputs = _forward(named, inputs.astype(x.dtype), activate)[0]
        misfit = datum_loss(outputs, targets).sum(dtype=float)
        return misfit + _parts.standard_normal_loss(x)

    def batch(x: jax.Array, indices: jax.Array) -> core.Batch:
        def scaled_loss(outputs: jax.Array) -> jax.Array:
            return -n_data * datum_loss(outputs, targets[indices]).sum()

        first = inputs[indices].astype(x.dtype)
        factors = _factors(x, layers, first, activate, scaled_loss)
        return _parts.factored_batch(-x, factors, _gram, _push, _pull)

    return _parts.model(_dim(layers), n_data, loss, batch)


def parameters(
    position: jax.Array,
    n_inputs: int,
    widths: Sequence[int],
    weight_scale: float | Sequence[float] | None = None,
    bias_scale: float = 1.0,
) -> dict[str, list[jax.Array]]:
    """Turn coordinates into the weights and biases of the network.

    Args:
        position: Coordinates x, shape (D,).
        n_inputs: Number of inputs of the network.
        widths: Number of outputs of each layer, as in the model.
        weight_scale: Prior scale of the weights, as in the model.
        bias_scale: Prior scale of the biases, as in the model.

    Returns:
        A dictionary with the entries "weights" and "biases". Both are lists
        with one array for each layer, with the shapes (inputs, outputs) and
        (outputs,).
    """
    return _scale(position, _layers(n_inputs, widths, weight_scale, bias_scale))


def predict(
    named: dict[str, list[jax.Array]],
    inputs: jax.Array,
    activation: str = "tanh",
) -> jax.Array:
    """Evaluate the network.

    Args:
        named: Weights and biases, as returned by `parameters`.
        inputs: Inputs, shape (n, n_inputs).
        activation: The activation function of the model.

    Returns:
        Outputs of the last layer, shape (n, K). They are the means of the
        normal likelihood and the logits of the other two.
    """
    forward = core.full_precision(_forward)
    return forward(named, inputs, _look_up(activation))[0]


def _dim(layers: Sequence[_Layer]) -> int:
    """Return the number D of weights and biases."""
    return sum((layer.n_inputs + 1) * layer.n_outputs for layer in layers)


def _scale(x: jax.Array, layers: Sequence[_Layer]) -> _Named:
    """Return the weights and biases for the coordinates x, shape (D,)."""
    _parts.check_position(x, _dim(layers))
    shapes = [(layer.n_inputs + 1, layer.n_outputs) for layer in layers]
    pairs = list(zip(layers, _split(x, shapes), strict=True))
    return {
        "weights": [layer.weight_scale * block[:-1] for layer, block in pairs],
        "biases": [layer.bias_scale * block[-1] for layer, block in pairs],
    }


def _forward(
    named: _Named,
    inputs: jax.Array,
    activate: Callable[[jax.Array], jax.Array],
    shifts: Sequence[jax.Array | float] | None = None,
) -> tuple[jax.Array, list[jax.Array]]:
    """Evaluate the network and keep the inputs of all layers.

    Args:
        named: Weights and biases.
        inputs: Inputs of the network, shape (n, n_inputs).
        activate: Activation function.
        shifts: Numbers that are added to the outputs of each layer, or None. A
            derivative in them is the derivative in the outputs of the layer.

    Returns:
        A tuple (outputs, layer_inputs): the outputs of the last layer, shape
        (n, K), and the inputs of each layer, shape (n, inputs of the layer).
    """
    if shifts is None:
        shifts = [0.0] * len(named["weights"])
    layer_inputs: list[jax.Array] = []
    signal = inputs
    for weights, biases, shift in zip(
        named["weights"], named["biases"], shifts, strict=True
    ):
        if layer_inputs:
            signal = activate(signal)
        layer_inputs.append(signal)
        signal = signal @ weights + biases + shift
    return signal, layer_inputs


def _factors(
    x: jax.Array,
    layers: Sequence[_Layer],
    inputs: jax.Array,
    activate: Callable[[jax.Array], jax.Array],
    scaled_loss: Callable[[jax.Array], jax.Array],
) -> list[_Factors]:
    """Run one forward and one backward pass and return the factors.

    Args:
        x: Coordinates, shape (D,).
        layers: The layers of the network.
        inputs: Inputs of the network for the batch, shape (B, n_inputs).
        activate: Activation function.
        scaled_loss: Maps the outputs of the network, shape (B, K), to the sum
            of -N times the loss of each datum.

    Returns:
        The factors of the scores in each layer.
    """
    named = _scale(x, layers)
    size = inputs.shape[0]

    def shifted_loss(
        shifts: list[jax.Array],
    ) -> tuple[jax.Array, list[jax.Array]]:
        outputs, layer_inputs = _forward(named, inputs, activate, shifts)
        return scaled_loss(outputs), layer_inputs

    shifts = [jnp.zeros((size, layer.n_outputs), x.dtype) for layer in layers]
    slopes, layer_inputs = jax.grad(shifted_loss, has_aux=True)(shifts)
    factors = []
    for layer, signal, slope in zip(layers, layer_inputs, slopes, strict=True):
        column = jnp.full((size, 1), layer.bias_scale, x.dtype)
        scaled = jnp.concatenate([layer.weight_scale * signal, column], axis=1)
        factors.append(_Factors(scaled, slope))
    return factors


def _gram(factors: list[_Factors]) -> jax.Array:
    """Return the products of the rows of a batch with each other, (B, B)."""
    layers = [
        (inputs @ inputs.T) * (slopes @ slopes.T) for inputs, slopes in factors
    ]
    return jnp.stack(layers).sum(0)


def _push(factors: list[_Factors], vector: jax.Array) -> jax.Array:
    """Return the products of the rows of a batch with v, shape (B,)."""
    shapes = [(a.shape[1], slopes.shape[1]) for a, slopes in factors]
    layers = [
        ((inputs @ block) * slopes).sum(1)
        for (inputs, slopes), block in zip(
            factors, _split(vector, shapes), strict=True
        )
    ]
    return jnp.stack(layers).sum(0)


def _pull(factors: list[_Factors], weights: jax.Array) -> jax.Array:
    """Return the sum of the rows of a batch with weights c, shape (D,)."""
    layers = [
        (inputs.T @ (weights[:, None] * slopes)).ravel()
        for inputs, slopes in factors
    ]
    return jnp.concatenate(layers)


def _split(
    vector: jax.Array, shapes: Sequence[tuple[int, int]]
) -> list[jax.Array]:
    """Split a vector with the shape (D,) into matrices of the given shapes."""
    ends = [0]
    for n_rows, n_columns in shapes:
        ends.append(ends[-1] + n_rows * n_columns)
    return [
        vector[start:end].reshape(shape)
        for start, end, shape in zip(ends[:-1], ends[1:], shapes, strict=True)
    ]


def _layers(
    n_inputs: int,
    widths: Sequence[int],
    weight_scale: float | Sequence[float] | None,
    bias_scale: float,
) -> list[_Layer]:
    """Check the sizes and prior scales and list them by layers."""
    if not widths or min(widths) < 1:
        raise ValueError(f"widths must be positive integers: {widths=}")
    sizes = [n_inputs, *widths[:-1]]
    if weight_scale is None:
        weight_scale = [1 / math.sqrt(size) for size in sizes]
    elif not isinstance(weight_scale, Sequence):
        weight_scale = [weight_scale] * len(sizes)
    if len(weight_scale) != len(sizes):
        raise ValueError(
            f"weight_scale needs one number for each of the {len(sizes)}"
            f" layers: {weight_scale=}"
        )
    bias_scale = _parts.positive("bias_scale", bias_scale)
    return [
        _Layer(size, width, _parts.positive("weight_scale", scale), bias_scale)
        for size, width, scale in zip(sizes, widths, weight_scale, strict=True)
    ]


def _look_up(activation: str) -> Callable[[jax.Array], jax.Array]:
    """Return the activation function with the given name."""
    if activation not in _ACTIVATIONS:
        raise ValueError(
            f"activation must be one of {list(_ACTIVATIONS)}: {activation=}"
        )
    return _ACTIVATIONS[activation]


def _likelihood(
    name: str,
    responses: Any,
    n_data: int,
    n_outputs: int,
    noise_scale: float,
) -> tuple[jax.Array, _Loss]:
    """Check the responses and return them with the loss of a datum.

    Args:
        name: Name of the likelihood.
        responses: Responses, shape (N,) or (N, K).
        n_data: Number N of data.
        n_outputs: Number K of outputs of the network.
        noise_scale: Standard deviation of the normal likelihood.

    Returns:
        A tuple (targets, loss). The loss maps outputs with the shape (n, K) and
        n rows of the targets to n negative log likelihoods, up to constants.
    """
    if name not in _LIKELIHOODS:
        raise ValueError(f"likelihood must be one of {_LIKELIHOODS}: {name!r}")
    n_axes = 2 if name == "normal" and jnp.ndim(responses) == 2 else 1
    targets = _parts.float_array("responses", responses, n_axes)
    _parts.check_length("responses", targets, n_data)
    if name == "softmax":
        _parts.check_labels("responses", targets, n_outputs)
        return targets.astype(int), _softmax_loss
    targets = targets.reshape(n_data, -1)
    if targets.shape[1] != n_outputs:
        raise ValueError(
            f"the last entry of widths must be the number of responses of a"
            f" datum, {targets.shape[1]}, and it is {n_outputs}"
        )
    if name == "logistic":
        _parts.check_labels("responses", targets, 2)
        return targets, _logistic_loss
    noise_scale = _parts.positive("noise_scale", noise_scale)
    return targets, lambda outputs, y: _normal_loss(outputs, y, noise_scale)


def _normal_loss(
    outputs: jax.Array, y: jax.Array, noise_scale: float
) -> jax.Array:
    """Return |f - y|^2 / (2 s^2) for outputs f and responses y, (n, K)."""
    errors = (outputs - y.astype(outputs.dtype)) / noise_scale
    return (errors**2).sum(1) / 2


def _logistic_loss(outputs: jax.Array, y: jax.Array) -> jax.Array:
    """Return log(1 + exp(f)) - y f for logits f and labels y, shape (n, 1)."""
    losses = jax.nn.softplus(outputs) - y.astype(outputs.dtype) * outputs
    return losses[:, 0]


def _softmax_loss(outputs: jax.Array, y: jax.Array) -> jax.Array:
    """Return log(sum_k exp(f_k)) - f_y for logits f, shape (n, K)."""
    chosen = jnp.take_along_axis(outputs, y[:, None], axis=1)[:, 0]
    return jax.nn.logsumexp(outputs, axis=1) - chosen
