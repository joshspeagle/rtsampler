"""Change of the noise between the mode and the positions of the chains.

In the coordinates of the algorithm the noise of a batch has the same variance
in every direction at the mode. This script computes its covariance at positions
that have the reference moments of the posterior, like the starting points of
the runs for the figure `batches`, and stores the eigenvalues over their value
at the mode. It also stores the shares of the axes in the noise of coordinates
that are only scaled.
"""

from __future__ import annotations

import pathlib
import sys

import jax.numpy as jnp
import numpy as np
from rtsampler import whitening

import batch_settings
import batches_runs
import regressions

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
N_POSITIONS = 200
SEED = 10_500


def eigenvalues(name: str) -> np.ndarray:
    """Compute the eigenvalues of the relative noise covariance.

    Args:
        name: Name of the posterior.

    Returns:
        The eigenvalues in ascending order, shape (N_POSITIONS, D). All of them
        are 1 at the mode.
    """
    model = regressions.ALL[name]()
    factor = np.asarray(regressions.frame(model).whitened.factor)
    known = np.load(DATA / f"batches_reference_{name}.npz")
    rng = np.random.default_rng(SEED + list(regressions.ALL).index(name))
    draws = rng.multivariate_normal(
        known["mean"], known["covariance"], N_POSITIONS
    )
    moments = whitening.score_moments(model)
    found = []
    for draw in draws:
        score, second = moments(jnp.asarray(draw))
        scatter = (second - np.outer(score, score)) / model.n_data
        found.append(np.linalg.eigvalsh(factor.T @ scatter @ factor))
    return np.array(found)


def without_transformation(
    name: str, batch_size: int = 64
) -> tuple[np.ndarray, float]:
    """Describe the noise in coordinates that are only scaled.

    Args:
        name: Name of the posterior.
        batch_size: Number of data in a batch.

    Returns:
        The shares of the axes in the noise, shape (D,), and the predicted cost
        of a draw along the most expensive axis in passes.
    """
    model = regressions.ALL[name]()
    frame = regressions.frame(model)
    widths = np.asarray(frame.scaled_widths)
    settings = batch_settings.choose_settings(
        frame.level * model.n_data, 1 / widths.min(), model.dim, batch_size
    )
    costs = batches_runs.predicted_price(
        widths, settings, frame.level, model.dim
    )
    return np.asarray(frame.shares), float(np.max(costs))


def main() -> None:
    """Compute and store the eigenvalues for the given posteriors."""
    for name in sys.argv[1:]:
        values = eigenvalues(name)
        shares, cost = without_transformation(name)
        np.savez(
            DATA / f"noise_check_{name}.npz",
            eigenvalues=values,
            shares=shares,
            scaled_cost=cost,
            seed=SEED + list(regressions.ALL).index(name),
        )
        print(
            name,
            f"smallest {values.min():.3f}, largest {values.max():.3f},",
            f"median extremes {np.median(values[:, 0]):.3f}",
            f"{np.median(values[:, -1]):.3f}",
        )


if __name__ == "__main__":
    main()
