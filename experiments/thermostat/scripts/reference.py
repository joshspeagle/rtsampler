"""Compute reference moments of posteriors that are not normal.

Adaptive importance sampling: the proposal is a Student-t law with 8 degrees of
freedom around the mode, with the inverse Hessian as scale matrix. After a first
round its center and scale are set to the weighted mean and covariance. The
draws are independent, so the errors follow from the spread between blocks.

Usage: reference.py NAME [draws]
"""

from __future__ import annotations

import sys
import time

import jax
import numpy as np
from scipy import linalg

import problems

DEGREES = 8.0
CHUNK = 64


def weighted(name: str, n_draws: int) -> None:
    """Estimate mean and covariance of a posterior and store them."""
    problem = problems.ALL[name]()
    model = problem.model
    dim = model.dim
    start = time.time()
    center = problems.mode(model)
    scale = linalg.inv(np.asarray(jax.hessian(model.loss)(center)))
    losses = jax.jit(jax.vmap(model.loss))
    rng = np.random.default_rng(20261223)
    rounds = [min(20_000, n_draws // 4)] * 2 + [n_draws]
    for number, size in enumerate(rounds):
        root = linalg.cholesky((scale + scale.T) / 2, lower=True)
        size = size // CHUNK * CHUNK
        normal = rng.standard_normal((size, dim))
        radius = np.sqrt(DEGREES / rng.chisquare(DEGREES, size))
        steps = normal * radius[:, None]
        draws = center + steps @ root.T
        log_target = -np.concatenate(
            [
                np.asarray(losses(draws[i : i + CHUNK]))
                for i in range(0, size, CHUNK)
            ]
        )
        square = (steps**2).sum(1)
        log_proposal = -(DEGREES + dim) / 2 * np.log1p(square / DEGREES)
        log_weight = log_target - log_proposal
        weight = np.exp(log_weight - log_weight.max())
        weight /= weight.sum()
        effective = 1 / (weight**2).sum()
        mean = weight @ draws
        centered = draws - mean
        covariance = (centered * weight[:, None]).T @ centered
        print(
            f"{name}: round {number}, {size} draws, effective {effective:.0f}, "
            f"largest weight {weight.max():.2e}, {time.time() - start:.0f} s",
            flush=True,
        )
        center, scale = mean, covariance
    # Errors of the variances along the principal axes, from 40 blocks.
    values, axes = np.linalg.eigh(covariance)
    coordinates = centered @ axes / np.sqrt(values)
    block = np.arange(size) % 40
    parts = []
    for index in range(40):
        chosen = block == index
        w = weight[chosen] / weight[chosen].sum()
        parts.append(w @ coordinates[chosen] ** 2)
    error = np.std(parts, axis=0, ddof=1) / np.sqrt(40)
    skew = weight @ coordinates**3
    kurtosis = weight @ coordinates**4 - 3
    np.savez(
        problems.DATA / f"reference_{name}.npz",
        mean=mean,
        covariance=covariance,
        variance_error=error,
        effective=effective,
        skewness=skew,
        excess_kurtosis=kurtosis,
    )
    print(
        f"{name}: D = {dim}, N = {model.n_data}, effective draws "
        f"{effective:.0f}, largest relative error of a variance "
        f"{error.max():.4f}, largest |skewness| {np.abs(skew).max():.3f}, "
        f"condition number {values[-1] / values[0]:.3g}",
        flush=True,
    )


if __name__ == "__main__":
    weighted(sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 200_000)
