# SPDX-License-Identifier: MIT
"""Group effects in a logistic regression, with the directional thermostat.

The labels of 500 data depend on one feature. The data form 20 groups, and the
intercept and the slope differ between the groups. This gives 44 parameters: two
means, two scales and 40 group effects. Every step uses 32 random data.
"""

import jax
import jax.numpy as jnp
import numpy as np

from rtsampler import diagnostics
from rtsampler import directional
from rtsampler.models import hierarchical

N_DATA, N_GROUPS = 500, 20
NAMES = ["intercept", "slope", "sd of intercepts", "sd of slopes"]


def population(position: jax.Array) -> jax.Array:
    """Select the parameters that describe all groups together."""
    named = hierarchical.parameters(position, n_features=2, n_groups=N_GROUPS)
    return jnp.concatenate([named["mean"], named["scales"]])


def main() -> None:
    """Simulate data, sample the posterior and print the results."""
    jax.config.update("jax_enable_x64", True)
    rng = np.random.default_rng(1)
    features = np.column_stack([np.ones(N_DATA), rng.normal(size=N_DATA)])
    groups = np.arange(N_DATA) % N_GROUPS
    slopes = [0.5, -1.0] + [0.8, 0.4] * rng.normal(size=(N_GROUPS, 2))
    logits = (features * slopes[groups]).sum(1)
    labels = rng.random(N_DATA) < 1 / (1 + np.exp(-logits))

    result = directional.sample(
        hierarchical.logistic(features, groups, labels),
        jax.random.key(0),
        n_steps=50_000,
        batch_size=32,
        observe=population,
    )
    print(result)
    print(diagnostics.summary(result.draws, result.cost, NAMES))


if __name__ == "__main__":
    main()
