# SPDX-License-Identifier: MIT
"""A small logistic regression, once in JAX and once in plain NumPy."""

import jax
import jax.numpy as jnp
import numpy as np

from rtsampler import core

N_DATA, DIM = 12, 5
FEATURES = np.random.default_rng(100).normal(size=(N_DATA, DIM)) * 1.5
LABELS = np.random.default_rng(101).integers(0, 2, N_DATA)


def model() -> core.Model:
    """Build the posterior with standard normal priors."""
    features, labels = jnp.asarray(FEATURES), jnp.asarray(LABELS)

    def datum_loss(x: jax.Array, index: jax.Array) -> jax.Array:
        logit = features[index] @ x
        prior = x @ x / (2 * N_DATA)
        return jnp.logaddexp(0.0, logit) - labels[index] * logit + prior

    return core.from_losses(DIM, N_DATA, datum_loss)


def rows(x: np.ndarray, indices: np.ndarray) -> np.ndarray:
    """Return the score estimates -N grad L_i(x), shape (B, D)."""
    estimates = []
    for index in indices:
        chance = 1 / (1 + np.exp(-FEATURES[index] @ x))
        residual = LABELS[index] - chance
        estimates.append(N_DATA * residual * FEATURES[index] - x)
    return np.array(estimates)


def score(x: np.ndarray) -> np.ndarray:
    """Return the full score -grad L(x), shape (D,)."""
    return rows(x, np.arange(N_DATA)).mean(0)


def loss(x: np.ndarray) -> float:
    """Return L(x)."""
    logits = FEATURES @ x
    terms = np.log(1 + np.exp(logits)) - LABELS * logits
    return float(terms.sum() + x @ x / 2)
