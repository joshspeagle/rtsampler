"""Exact scores plus independent normal noise, for the kernels of `rtsampler`.

The theorems on isotropic noise add sigma zeta to the score, with a new standard
normal vector zeta at every evaluation. The kernels of the package ask a model
for the scores of a batch. Here the two "indices" of a batch are the two words
of a random key, and both rows of the batch contain the same score with the
noise that belongs to this key.
"""

from __future__ import annotations

from collections.abc import Callable

import jax
import jax.numpy as jnp
from rtsampler import core
from rtsampler import steps

Loss = Callable[[jax.Array], jax.Array]


def noisy_model(dim: int, loss: Loss, sigma: float) -> core.Model:
    """Build a model whose batches are exact scores plus normal noise.

    Args:
        dim: Number D of parameters.
        loss: Maps x with the shape (D,) to the loss L(x).
        sigma: Standard deviation of the noise in every coordinate.

    Returns:
        The model. Its number of data has no meaning.
    """
    gradient = jax.grad(loss)

    def batch(x: jax.Array, words: jax.Array) -> core.Batch:
        noise = jax.random.normal(jax.random.wrap_key_data(words), (dim,))
        score = sigma * noise - gradient(x)
        return core.Batch(
            halves=jnp.stack([score, score]),
            gram=jnp.zeros((2, 2)),
            mv=lambda v: jnp.full(2, score @ v),
            rmv=lambda weights: weights.sum() * score,
        )

    return core.Model(dim, 1, loss, batch)


def noise_words(key: jax.Array, n_steps: int) -> jax.Array:
    """Draw the inputs of a kernel with one evaluation per iteration.

    Args:
        key: Random key.
        n_steps: Number n of iterations.

    Returns:
        The two words of n random keys, shape (n, 2).
    """
    return jax.random.key_data(jax.random.split(key, n_steps))


def trajectory_words(
    n_steps: int,
) -> Callable[[jax.Array, int], steps.TrajectoryInputs]:
    """Build the inputs of a kernel with K evaluations per iteration.

    Args:
        n_steps: Number K of steps of a trajectory.

    Returns:
        A function for the argument `inputs` of `chains.run_chains`.
    """

    def inputs(key: jax.Array, n_trajectories: int) -> steps.TrajectoryInputs:
        words = noise_words(key, n_trajectories * n_steps)
        return steps.TrajectoryInputs(
            jnp.full(n_trajectories, n_steps),
            words.reshape(n_trajectories, n_steps, 2),
        )

    return inputs
