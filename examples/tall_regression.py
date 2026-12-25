# SPDX-License-Identifier: MIT
"""A logistic regression with many data, with the self-tuned ray tracer.

There are 10,000 data and 5 parameters, and every step uses 500 random data. The
model is built from the loss of a single datum, as for any own model.
"""

import jax
import jax.numpy as jnp
import numpy as np

from rtsampler import core
from rtsampler import diagnostics
from rtsampler import raytrace

N_DATA, SLOPES = 10_000, np.array([1.0, -1.0, 0.5, 0.0, 0.2])


def _prior_loss(x: jax.Array) -> jax.Array:
    """Return the negative log density of a standard normal prior."""
    return x @ x / 2


def main() -> None:
    """Simulate data, sample the posterior and print the results."""
    jax.config.update("jax_enable_x64", True)
    rng = np.random.default_rng(2)
    features = jnp.asarray(rng.normal(size=(N_DATA, SLOPES.size)))
    signs = jnp.where(rng.logistic(size=N_DATA) < features @ SLOPES, 1, -1)

    def datum_loss(x: jax.Array, index: jax.Array) -> jax.Array:
        """Return the negative log likelihood of one datum."""
        return jax.nn.softplus(-signs[index] * (features[index] @ x))

    result = raytrace.sample(
        core.from_losses(SLOPES.size, N_DATA, datum_loss, _prior_loss),
        jax.random.key(0),
        n_steps=20_000,
        batch_size=500,
    )
    print(result)
    print(diagnostics.summary(result.draws, result.cost))


if __name__ == "__main__":
    main()
