# SPDX-License-Identifier: MIT
"""Posteriors with fast gradients of mini-batches.

Every function that builds a model returns a `Model` whose batches multiply
with the matrix of score estimates without storing it. Except in `gaussian`, the
coordinates have standard normal priors, so ``jax.random.normal(key,
(model.dim,))`` is a draw from the prior, and the function `parameters` of a
module turns coordinates into named parameters. Other posteriors can be built
from the loss of one datum with `rtsampler.core.from_losses`.

Modules:
    gaussian: Normal targets with score errors that do not depend on x.
    regression: Linear, Student-t, logistic and Poisson regression.
    hierarchical: Logistic and linear regression with group effects.
    networks: Neural networks with dense layers.
"""

from rtsampler.models import gaussian
from rtsampler.models import hierarchical
from rtsampler.models import networks
from rtsampler.models import regression

__all__ = ["gaussian", "hierarchical", "networks", "regression"]
