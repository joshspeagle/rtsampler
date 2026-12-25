"""Step size and refresh of the ray tracer with batches (Algorithm 2).

With rtsampler 0.2.0 the rule differs in two points from
`raytrace.choose_settings` of the package. The step gets shorter for posteriors
with narrow directions, and wherever the noise has a friction below 1, a partial
refresh in every step adds the rest. Version 0.2.1 implements both points, and
this module then calls the package with `largest_curvature`. Both versions give
the same step size, friction and refresh strength.
"""

from __future__ import annotations

import rtsampler
from rtsampler import laws
from rtsampler import raytrace


def choose_settings(
    noise_variance: float, curvature: float, dim: int, batch_size: int
) -> raytrace.Settings:
    """Choose the settings for budgets of 1%.

    With the noise variance s of the score estimate from a single datum and the
    largest curvature omega^2 the step size is

        h = min(2 B / s, (12 * 0.01 B / s)^(1/2), 2 * 0.01^(1/2) / omega).

    The noise has the friction gamma_n = s h / (2 B), and the refresh has the
    friction 1 - gamma_n.

    Args:
        noise_variance: Variance s per coordinate.
        curvature: Largest eigenvalue omega^2 of the Hessian at the mode.
        dim: Number D of parameters.
        batch_size: Even number B of data in a batch.

    Returns:
        The settings.
    """
    if rtsampler.__version__ != "0.2.0":
        # The package limits the step to 2 (b / omega^2)^(1/2) for a budget b.
        return raytrace.choose_settings(
            noise_variance,
            dim=dim,
            batch_size=batch_size,
            step_budget=0.01,
            largest_curvature=curvature,
        )
    # For a budget b version 0.2.0 limits the step to (6 b)^(1/2).
    settings = raytrace.choose_settings(
        noise_variance,
        dim=dim,
        batch_size=batch_size,
        step_budget=2 / 3 * 0.01 / curvature,
    )
    if settings.refresh == "none":
        return settings
    strength = laws.refresh_strength(
        1 - settings.noise_friction, settings.step_size, dim
    )
    return settings._replace(refresh="partial", strength=strength, n_steps=1)
