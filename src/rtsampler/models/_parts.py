# SPDX-License-Identifier: MIT
"""Pieces that the models share: batches, precision, the prior and checks.

The score estimates of a batch form a matrix G with one row per datum. In the
models of this package a row is a vector that is the same for all data, such as
the score of the prior, plus a product of a few short arrays. The operations
that a sampler needs follow from these factors, so the (B, D) matrix never has
to be stored.
"""

from collections.abc import Callable
from typing import Any

import jax
import jax.numpy as jnp
import numpy as np

from rtsampler import core


def model(
    dim: int,
    n_data: int,
    loss: Callable[[jax.Array], jax.Array],
    batch: Callable[[jax.Array, jax.Array], core.Batch],
) -> core.Model:
    """Build a `Model` whose functions all compute in `core.full_precision`.

    Args:
        dim: Number D of coordinates.
        n_data: Number N of data.
        loss: Maps x, shape (D,), to L(x).
        batch: Maps x and the indices of a batch to a `Batch`.

    Returns:
        The model.
    """

    def precise_batch(x: jax.Array, indices: jax.Array) -> core.Batch:
        made = core.full_precision(batch)(x, indices)
        return made._replace(
            mv=core.full_precision(made.mv), rmv=core.full_precision(made.rmv)
        )

    return core.Model(dim, n_data, core.full_precision(loss), precise_batch)


def factored_batch(
    common: jax.Array,
    factors: Any,
    gram: Callable[[Any], jax.Array],
    push: Callable[[Any, jax.Array], jax.Array],
    pull: Callable[[Any, jax.Array], jax.Array],
) -> core.Batch:
    """Build a `Batch` whose rows are a common vector plus factored rows.

    Row j of the matrix G of score estimates is common + F_j, and F is known
    through its factors. The common vector drops out when rows are centered, so
    it enters only where it matters, in the products G'c.

    Args:
        common: Part of the score that is the same for all data, shape (D,).
        factors: Pytree of arrays with the batch size B as leading axis.
        gram: Maps the factors to F F', shape (B, B).
        push: Maps the factors and v, shape (D,), to F v, shape (B,).
        pull: Maps the factors and weights c, shape (B,), to F'c, shape (D,).

    Returns:
        The operations on G.
    """
    return core.Batch(
        gram=gram(factors),
        mv=lambda vector: push(factors, vector),
        rmv=lambda weights: weights.sum() * common + pull(factors, weights),
    )


def standard_normal_loss(position: jax.Array) -> jax.Array:
    """Return |x|^2 / 2, the negative log density of the prior.

    Args:
        position: Coordinates x, shape (D,).

    Returns:
        The loss up to a constant, a scalar in double precision if JAX has it
        enabled.
    """
    return (position.astype(float) ** 2).sum() / 2


def float_array(name: str, value: Any, n_axes: int) -> jax.Array:
    """Convert an argument to a float array and check it.

    A JAX array is used without a copy. Other arrays are copied, and the check
    of the values waits for the copy, so later changes of the caller's array do
    not reach the model.

    Args:
        name: Name of the argument, for the error message.
        value: Array of numbers. Single and double precision are kept.
        n_axes: Required number of axes.

    Returns:
        The array.

    Raises:
        ValueError: If the number of axes is wrong, or if the array is empty or
            has entries that are not finite.
    """
    array = jnp.asarray(value)
    array = array.astype(jnp.result_type(array, float))
    if array.ndim != n_axes or array.size == 0:
        raise ValueError(
            f"{name} must be a nonempty array with {n_axes} axes, and its shape"
            f" is {array.shape}"
        )
    if not jnp.isfinite(array).all():
        raise ValueError(f"{name} must be finite")
    return array


def check_length(name: str, array: jax.Array, n_data: int) -> None:
    """Check that an argument has one row per datum.

    Args:
        name: Name of the argument, for the error message.
        array: The argument, any shape with at least one axis.
        n_data: Number N of data.

    Raises:
        ValueError: If the length of the first axis is not N.
    """
    if array.shape[0] != n_data:
        raise ValueError(
            f"{name} needs one row for each of the {n_data} rows of features,"
            f" and its shape is {array.shape}"
        )


def check_position(position: jax.Array, dim: int) -> None:
    """Check that a vector of coordinates has the length D.

    Args:
        position: Coordinates x.
        dim: Number D of coordinates of the model.

    Raises:
        ValueError: If the shape is not (D,).
    """
    if position.shape != (dim,):
        raise ValueError(
            f"a position must have the shape ({dim},), and its shape is"
            f" {position.shape}"
        )


def positive(name: str, value: Any) -> float:
    """Check a number and convert it to a Python float.

    Products with Python floats keep the precision of an array. Those with NumPy
    numbers would change single to double precision.

    Args:
        name: Name of the argument, for the error message.
        value: The number.

    Returns:
        The same number.

    Raises:
        ValueError: If it is not a positive finite number.
    """
    check_positive(name, value)
    return float(value)


def check_positive(name: str, value: Any) -> None:
    """Check that all entries of an argument are positive and finite.

    The check uses NumPy, so that it also works inside a compiled function,
    where JAX would trace it.

    Args:
        name: Name of the argument, for the error message.
        value: Number or array of numbers.

    Raises:
        ValueError: If an entry is not a positive finite number.
    """
    array = np.asarray(value)
    if not ((array > 0) & np.isfinite(array)).all():
        raise ValueError(f"{name} must be positive and finite: {value}")


def check_labels(name: str, labels: jax.Array, n_labels: int) -> None:
    """Check that an argument consists of the labels 0, ..., n_labels - 1.

    Args:
        name: Name of the argument, for the error message.
        labels: The labels, any shape.
        n_labels: Number of different labels that are allowed.

    Raises:
        ValueError: If an entry is not one of the labels.
    """
    allowed = (labels >= 0) & (labels < n_labels) & (labels == labels // 1)
    if not allowed.all():
        raise ValueError(
            f"{name} must consist of the integers 0 to {n_labels - 1}"
        )
