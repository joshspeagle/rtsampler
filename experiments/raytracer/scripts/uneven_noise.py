"""A standard normal target whose noise depends on direction or position.

A batch of two data gives the score -x plus a normal error. Each datum has its
own error, a normal vector that is generated from the index of the datum. The
kernels of the package then run without a change, and the noise of a kick has
exactly the covariance that the propositions assume.
"""

from __future__ import annotations

from collections.abc import Callable

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import core

BATCH_SIZE = 2


def model(
    dim: int,
    variance: float,
    shares: np.ndarray | None = None,
    profile: Callable[[jax.Array], jax.Array] | None = None,
) -> core.Model:
    """Build the target N(0, I_D) with noisy scores.

    Args:
        dim: Number D of parameters.
        variance: Variance sigma^2 of the error of a kick per coordinate, for
            batches of two data.
        shares: Variance along each axis over the average, shape (D,), with the
            mean 1. The default is 1 along every axis.
        profile: Factor of the variance as a function of the first coordinate.
            The default is 1 everywhere.

    Returns:
        The model. Its number of data is that of the 32-bit integers, so no
        datum occurs twice in practice.
    """
    spread = jnp.sqrt(variance * BATCH_SIZE)
    if shares is not None:
        spread = spread * jnp.sqrt(jnp.asarray(shares))

    def error(index: jax.Array) -> jax.Array:
        return jax.random.normal(jax.random.key(index), (dim,))

    def batch(x: jax.Array, indices: jax.Array) -> core.Batch:
        factor = spread
        if profile is not None:
            factor = spread * jnp.sqrt(profile(x[0]))
        return core.dense_batch(-x + factor * jax.vmap(error)(indices))

    return core.Model(dim, 2**31 - 1, lambda x: x @ x / 2, batch)
