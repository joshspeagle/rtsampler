"""Directions along which the variances of a posterior are compared.

Usage: axes.py NAME
The directions are the eigenvectors of the Hessian of the loss at the mode. For
a normal posterior they are the principal axes of the covariance. For the other
posteriors the covariance is known from a finite number of draws, and its own
eigenvectors would be chosen by the errors of these draws: with n independent
draws in D dimensions, perfect samples of the same law then show a root mean
square error of up to (D / n)^(1/2) in the ratios of the variances. Directions
that do not depend on the draws avoid this. Writes data/axes_NAME.npz. If the
raw chains of the reference exist, both choices are compared on two halves of
the reference.
"""

from __future__ import annotations

import sys
import time

import jax.numpy as jnp
import numpy as np

import problems


def error(whitener: np.ndarray, mean: np.ndarray, draws: np.ndarray) -> float:
    """Root mean square of (variance ratio - 1) for given directions."""
    z = (draws - mean) @ whitener.T
    return float(np.sqrt(np.mean((z.var(0) - 1.0) ** 2)))


def compare(name: str, axes: np.ndarray) -> None:
    """Compare two halves of the reference draws along both sets of axes."""
    files = sorted((problems.DATA / "chains").glob(f"{name}_[0-9]*.npz"))
    if not files:
        return
    draws = [np.load(file)["draws"] for file in files]
    half = len(draws) // 2
    first, second = np.concatenate(draws[:half]), np.concatenate(draws[half:])
    mean = first.mean(0)
    values, own = np.linalg.eigh(np.cov(first.T))
    spread = ((first - mean) @ axes).std(0)
    print(
        f"{name}: {len(first)} and {len(second)} draws, D = {len(mean)}, "
        f"(D / n)^(1/2) = {(len(mean) / len(first)) ** 0.5:.3f}, error of the "
        "second half "
        f"{error(own.T / np.sqrt(values)[:, None], mean, second):.3f}"
        f" along the eigenvectors of the first half and "
        f"{error(axes.T / spread[:, None], mean, second):.3f} along those of "
        "the Hessian",
        flush=True,
    )


def main() -> None:
    """Compute and store the directions of one posterior."""
    name = sys.argv[1]
    begin = time.time()
    problem = problems.ALL[name]()
    model = problem.model
    mode = problems.mode(model, problem.mean)
    hessian = np.asarray(problems.hessian_of(model)(jnp.asarray(mode)))
    curvatures, axes = np.linalg.eigh((hessian + hessian.T) / 2)
    np.savez(
        problems.DATA / f"axes_{name}.npz",
        mode=mode,
        curvatures=curvatures,
        axes=axes,
    )
    print(
        f"{name}: curvatures {curvatures[0]:.4g} to {curvatures[-1]:.4g}, "
        f"{time.time() - begin:.0f} s",
        flush=True,
    )
    compare(name, axes)


if __name__ == "__main__":
    main()
