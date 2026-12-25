"""The posterior of the figure "A network" and the scores of its predictions.

The network classifies the 8 x 8 images of handwritten digits of scikit-learn.
It has two hidden layers with tanh units and a softmax loss. The weights have
independent normal priors with the variance 1 / (number of inputs of the layer)
and the biases standard normal ones, so all coordinates of the position have
standard normal priors. The posterior is not tempered.
"""

from __future__ import annotations

from typing import NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import core
from rtsampler.models import networks
from sklearn import datasets
from sklearn import model_selection

N_TRAIN = 1437
N_CLASSES = 10
N_BINS = 15


class Digits(NamedTuple):
    """Images and labels of the digits.

    Attributes:
        train_images: Pixels divided by 8, shape (1437, 64). Their root mean
            square is 0.97.
        train_labels: Digits from 0 to 9, shape (1437,).
        test_images: Shape (360, 64).
        test_labels: Shape (360,).
    """

    train_images: np.ndarray
    train_labels: np.ndarray
    test_images: np.ndarray
    test_labels: np.ndarray


def digits() -> Digits:
    """Load the images that scikit-learn contains, with a fixed split."""
    images, labels = datasets.load_digits(return_X_y=True)
    parts = model_selection.train_test_split(
        images / 8.0, labels, test_size=0.2, random_state=0
    )
    train_images, test_images, train_labels, test_labels = parts
    return Digits(train_images, train_labels, test_images, test_labels)


def layers(width: int) -> tuple[int, int, int]:
    """Return the numbers of outputs of the three layers."""
    return width, width, N_CLASSES


def network(width: int) -> core.Model:
    """Build the posterior of the network with two hidden layers of a width."""
    data = digits()
    return networks.dense(
        data.train_images,
        data.train_labels,
        layers(width),
        activation="tanh",
        likelihood="softmax",
    )


def probabilities(
    position: jax.Array, images: jax.Array, width: int
) -> jax.Array:
    """Return the probabilities of the classes, shape (n, 10).

    Args:
        position: Coordinates of the network, shape (D,).
        images: Images, shape (n, 64).
        width: Number of units in each hidden layer.
    """
    named = networks.parameters(position, images.shape[1], layers(width))
    return jax.nn.softmax(networks.predict(named, images, "tanh"), axis=1)


def total_variation(first: np.ndarray, second: np.ndarray) -> np.ndarray:
    """Average the total variation distance over the images.

    Args:
        first: Probabilities, shape (..., n, 10).
        second: Probabilities of a shape that broadcasts with the first.

    Returns:
        Means over the images of half the sum of |p - q|, shape (...).
    """
    return np.abs(first - second).sum(-1).mean(-1) / 2


def agreement(first: np.ndarray, second: np.ndarray) -> np.ndarray:
    """Return the share of the images with the same most probable class."""
    return (first.argmax(-1) == second.argmax(-1)).mean(-1)


def log_score(probability: np.ndarray, labels: np.ndarray) -> np.ndarray:
    """Return the mean log probability of the true class, shape (...).

    Args:
        probability: Probabilities, shape (..., n, 10).
        labels: True classes, shape (n,).
    """
    chosen = probability[..., np.arange(labels.size), labels]
    return np.log(chosen).mean(-1)


def accuracy(probability: np.ndarray, labels: np.ndarray) -> np.ndarray:
    """Return the share of the images whose most probable class is right."""
    return (probability.argmax(-1) == labels).mean(-1)


def calibration_error(probability: np.ndarray, labels: np.ndarray) -> float:
    """Return the expected calibration error with 15 equal bins.

    Args:
        probability: Probabilities, shape (n, 10).
        labels: True classes, shape (n,).

    Returns:
        The mean over the images of |share of right classes - mean confidence|
        in the bin of the confidence of the image.
    """
    confidence = probability.max(-1)
    right = probability.argmax(-1) == labels
    index = np.minimum((confidence * N_BINS).astype(int), N_BINS - 1)
    gaps = np.bincount(index, right - confidence, minlength=N_BINS)
    return float(np.abs(gaps).sum() / labels.size)


def directions(
    model: core.Model, position: jax.Array, n_each: int = 32
) -> tuple[np.ndarray, jax.Array]:
    """Return the unit vectors along which the temperature is measured.

    The first ones are the principal axes with the largest variances of the
    score of one datum at a position. The others are random.

    Args:
        model: The posterior.
        position: Typical position, shape (D,).
        n_each: Number of directions of each kind.

    Returns:
        The variances of w . g for the score g = -N grad L_i of a random datum
        i, shape (2 n_each,), and the vectors w, shape (2 n_each, D). The mean
        score of a batch of B data has these variances divided by B.
    """
    batch = model.batch(position, jnp.arange(model.n_data))
    gram = np.asarray(batch.gram)
    gram = gram - gram.mean(0) - gram.mean(1, keepdims=True) + gram.mean()
    _, vectors = np.linalg.eigh(gram)
    weights = jnp.asarray(vectors[:, : -n_each - 1 : -1].T)
    noisy = jax.vmap(batch.rmv)(weights - weights.mean(1, keepdims=True))
    key = jax.random.key(0)
    random = jax.random.normal(key, noisy.shape, noisy.dtype)
    axes = jnp.concatenate([noisy, random])
    axes = axes / jnp.linalg.norm(axes, axis=1, keepdims=True)
    projections = np.asarray(jax.vmap(batch.mv)(axes))
    return projections.var(1), axes


def average_noise(model: core.Model, position: jax.Array) -> float:
    """Return the variance of the score of one datum per direction, tr C / D."""
    batch = model.batch(position, jnp.arange(model.n_data))
    gram = np.asarray(batch.gram)
    total = np.trace(gram) / model.n_data - gram.mean()
    return float(total) / model.dim
