"""Calls that differ between rtsampler 0.2.0 and 0.2.1.

The scripts run with either version (`common/run.sh` takes the source folder
from RTSAMPLER). Version 0.2.1 removed `core.Batch.halves`, and
`kicks.thermometer` takes the batch and the velocity. `kicks.mean_score` exists
in both versions; it averages all rows of the batch.
"""

from __future__ import annotations

import jax
import rtsampler
from rtsampler import core
from rtsampler import kicks

VERSION = rtsampler.__version__
NEW = VERSION != "0.2.0"


def thermometer(batch: core.Batch, velocity: jax.Array) -> jax.Array:
    """Return the reading (v . n)^2 along the difference of the half batches.

    Args:
        batch: Score estimates of the batch.
        velocity: Velocity before the kick, shape (D,).

    Returns:
        The reading, a scalar.
    """
    if NEW:
        return kicks.thermometer(batch, velocity)
    return kicks.thermometer(velocity, batch.halves)
