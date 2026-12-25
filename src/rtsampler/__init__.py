# SPDX-License-Identifier: MIT
"""Samplers for Bayesian models with exact and mini-batch gradients.

Modules for a first use:
    directional: The directional thermostat, for every model and batch size.
    raytrace: The self-tuned ray tracer, for data that outnumber the
        parameters, and its version with exact gradients.
    models: Regressions, hierarchical models and neural networks.
    core: `from_losses` builds a model from the loss of one datum.
    diagnostics: Accuracy of the averages over a run.

Modules for own samplers and comparisons:
    chains: Runs any kernel for many chains.
    steps: Kernels of the two samplers.
    kicks: How the score of a batch changes the velocity.
    adjusted: Published samplers with exact gradients and a Metropolis test.
    baselines: Published samplers for mini-batches.
    whitening: Linear changes of coordinates.
    pilot_run: Measurement of the noise in the bulk of a posterior.
    laws: Closed forms for biases, temperatures and costs.

The docstrings cite statements by their titles from two companion papers
(Speagle, 2026), each with a unified online supplement:
    The ray tracer paper (Paper 1): "Constant-Speed Ray Tracing MCMC: Implicit
        Friction, Scaling Limits, and Boundaries Under Exact and Noisy
        Gradients".
    The thermostat paper (Paper 2): "Self-Tuning Matrix-Free Directional
        Friction for Stochastic Gradient MCMC".
"""

from rtsampler import adjusted
from rtsampler import baselines
from rtsampler import chains
from rtsampler import core
from rtsampler import diagnostics
from rtsampler import directional
from rtsampler import kicks
from rtsampler import laws
from rtsampler import models
from rtsampler import pilot_run
from rtsampler import raytrace
from rtsampler import steps
from rtsampler import whitening

__version__ = "0.2.1"

__all__ = [
    "adjusted",
    "baselines",
    "chains",
    "core",
    "diagnostics",
    "directional",
    "kicks",
    "laws",
    "models",
    "pilot_run",
    "raytrace",
    "steps",
    "whitening",
]
