"""The largest safe step h_+ and the probability that a warm-up exceeds it.

Usage: safe_step.py NAME ...

The theorem on the automatic step describes a batch by the estimates X_1 and X_2
of the noise from its two halves at the step size h, and by the matrices that
remain after the eigenvalues are cut at 3/2. The step h_+ is the largest one for
which

    E l <= (4/3) 0.4,
    E [X_1 - cut(X_1)] <= 0.03 E cut(X_1) + (4/3) 0.41 tanh(gamma h/2) I,

where l is the largest eigenvalue of (X_1 + X_2) / 2 and the second line
compares symmetric matrices. The automatic step exceeds h_+ only if the averages
over the R batches of the warm-up satisfy the last two conditions of the step
rule at h_+. The script computes h_+ and the probability p_+ of this event.

The gradient errors are those at positions from the posterior. For posteriors
with stored NUTS chains the positions are draws of these chains. For the other
posteriors that are not normal, a Student proposal with 8 degrees of freedom is
resampled with its importance weights.

The means above are averages over batches that draw a tenth of their data with
probabilities proportional to the squared length of the error, because uniform
batches rarely contain the data with the largest gradients. Every batch has a
weight that corrects for this. For p_+ the script draws sets of R batches from a
large number of uniform batches, which are those of the sampler. Writes
data/safe_step_NAME.npz.
"""

from __future__ import annotations

from collections.abc import Callable
import math
import sys
import time
from typing import NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import core
from rtsampler import kicks

import problems

BATCH_SIZE = 16
FRICTION = 0.7
SEED = 20261223
N_POSITIONS = 100
# Batches for the means and for p_+, in all positions together, for posteriors
# with at most 60 parameters, at most 500 parameters, and more.
N_WEIGHTED = (400_000, 100_000, 40_000)
N_UNIFORM = (1_000_000, 400_000, 100_000)
# Proposal for the positions: degrees of freedom and draws for each position.
DEGREES = 8.0
PROPOSALS = 200
# Share of the data that are drawn according to the length of their errors.
TILT = 0.1
# Conditions of the step rule, their factor at h_+, and the tolerance there.
MAX_NOISE = 0.4
MAX_EXCESS = 0.41
SLACK = 4 / 3
TOLERANCE = 0.03
# Largest multiple of the automatic step that the search for h_+ considers.
LARGEST_MULTIPLE = 2.0
# Numbers R of batches in a phase of the warm-up: one chain and four chains.
PHASES = (1000, 4000)
N_SETS = 20_000
# Upper limit for the stored entries of eigenvectors.
MAX_ENTRIES = 1.5e8


class Parts(NamedTuple):
    """Eigenpairs of the estimates whose eigenvalue can exceed the cut.

    Attributes:
        values: Eigenvalues at h = 1, shape (n,).
        vectors: Unit eigenvectors, shape (n, D).
        weights: Weights whose sums are means over one half, shape (n,).
    """

    values: np.ndarray
    vectors: np.ndarray
    weights: np.ndarray


def errors_at(model: core.Model) -> Callable[[np.ndarray], np.ndarray]:
    """Return the function that computes the errors of all data at a point.

    The result has the shape (N, D) and columns with the mean zero.
    """

    @jax.jit
    def scores(position: jax.Array) -> jax.Array:
        batch = model.batch(position, jnp.arange(model.n_data))
        return jax.lax.map(batch.mv, jnp.eye(model.dim))

    def errors(position: np.ndarray) -> np.ndarray:
        rows = np.asarray(scores(jnp.asarray(position))).T
        return rows - rows.mean(0)

    return errors


def positions_of(
    name: str, problem: problems.Problem, rng: np.random.Generator
) -> np.ndarray:
    """Return positions from the posterior, shape (N_POSITIONS, D)."""
    dim = problem.model.dim
    mean = np.asarray(problem.mean)
    root = np.linalg.cholesky(np.asarray(problem.covariance))
    if problem.exact:
        return mean + rng.normal(size=(N_POSITIONS, dim)) @ root.T
    stored = sorted((problems.DATA / "chains").glob(f"{name}_[0-9].npz"))
    if stored:
        draws = np.concatenate([np.load(path)["draws"] for path in stored])
        return draws[rng.choice(len(draws), N_POSITIONS, replace=False)]
    size = PROPOSALS * N_POSITIONS
    radius = np.sqrt(DEGREES / rng.chisquare(DEGREES, size))
    steps = rng.normal(size=(size, dim)) * radius[:, None]
    draws = mean + steps @ root.T
    loss = jax.jit(problem.model.loss)
    log_target = np.array([-float(loss(jnp.asarray(x))) for x in draws])
    log_proposal = -(DEGREES + dim) / 2 * np.log1p((steps**2).sum(1) / DEGREES)
    weights = np.exp(
        log_target - log_proposal - (log_target - log_proposal).max()
    )
    weights /= weights.sum()
    print(f"{name}: effective {1 / (weights**2).sum():.0f} of {size} draws")
    return draws[rng.choice(size, N_POSITIONS, replace=False, p=weights)]


def draw(
    errors: np.ndarray,
    chances: np.ndarray,
    n_batches: int,
    smallest: float | None,
    rng: np.random.Generator,
) -> tuple[np.ndarray, np.ndarray, list[Parts]]:
    """Draw batches and compute the eigenvalues of their noise estimates.

    Args:
        errors: Errors of all data, shape (N, D).
        chances: Probabilities of the data, shape (N,).
        n_batches: Number of batches.
        smallest: Eigenvectors are returned for eigenvalues above this number.
            None returns no eigenvectors.
        rng: Random generator.

    Returns:
        The largest eigenvalues of X_1, X_2 and (X_1 + X_2)/2 at h = 1, shape
        (n_batches, 3), the weights of the batches with the mean one, shape
        (n_batches,), and the eigenpairs in blocks.
    """
    n_data, dim = errors.shape
    half = BATCH_SIZE // 2
    scale = 2 / (BATCH_SIZE * (BATCH_SIZE - 2))
    ends = np.cumsum(chances)
    ends /= ends[-1]
    size = max(100, min(4000, int(6e6 / (BATCH_SIZE * dim))))
    top, weights, parts = [], [], []
    for begin in range(0, n_batches, size):
        count = min(size, n_batches - begin)
        levels = rng.random((count, BATCH_SIZE))
        chosen = np.searchsorted(ends, levels, side="right")
        weight = np.exp(-np.log(n_data * chances[chosen]).sum(1))
        rows = errors[chosen].reshape(count, 2, half, dim)
        rows = rows - rows.mean(2, keepdims=True)
        gram = scale * rows @ rows.swapaxes(2, 3)
        values, axes = np.linalg.eigh(gram)
        flat = rows.reshape(count, BATCH_SIZE, dim)
        both = np.linalg.eigvalsh(scale * flat @ flat.swapaxes(1, 2))[:, -1]
        top.append(np.column_stack([values[:, :, -1], both / 2]))
        weights.append(weight)
        if smallest is None:
            continue
        i, a, j = np.nonzero(values > smallest)
        if i.size:
            vectors = np.einsum("nk,nkd->nd", axes[i, a, :, j], rows[i, a])
            vectors /= np.linalg.norm(vectors, axis=1, keepdims=True)
            parts.append(
                Parts(
                    values[i, a, j],
                    vectors.astype(np.float32),
                    weight[i] / 2,
                )
            )
    return np.concatenate(top), np.concatenate(weights), parts


def excess(eigenvalues: np.ndarray, step_size: float) -> np.ndarray:
    """Return the excess over the cut, averaged over the two halves."""
    scaled = step_size**2 * eigenvalues[:, :2]
    return np.maximum(scaled - kicks.CUT, 0.0).mean(1)


def refresh_part(step_size: float) -> float:
    """Return the right side of the third condition of the step rule."""
    return MAX_EXCESS * math.tanh(FRICTION * step_size / 2)


def gap(parts: Parts, noise: np.ndarray, step_size: float) -> float:
    """Return the largest eigenvalue that the second condition of h_+ bounds.

    Args:
        parts: Eigenpairs above the cut, with weights for the mean.
        noise: Mean of X_1 at h = 1, shape (D, D).
        step_size: Step size h.

    Returns:
        The largest eigenvalue of (1 + t) E[X - cut(X)] - t E[X] with the
        tolerance t, which has to be at most (4/3) 0.41 tanh(gamma h/2).
    """
    left = np.maximum(step_size**2 * parts.values - kicks.CUT, 0.0)
    is_on = left > 0
    root = np.sqrt((1 + TOLERANCE) * parts.weights[is_on] * left[is_on])
    rows = root[:, None] * parts.vectors[is_on]
    matrix = rows.T @ rows - TOLERANCE * step_size**2 * noise
    return float(np.linalg.eigvalsh(matrix)[-1])


def largest_safe_step(parts: Parts, noise: np.ndarray, high: float) -> float:
    """Return the largest step up to `high` with the condition on the excess."""

    def is_allowed(step_size: float) -> bool:
        limit = SLACK * refresh_part(step_size)
        return gap(parts, noise, step_size) <= limit

    if is_allowed(high):
        return high
    low = 0.0
    while high - low > 1e-4 * high:
        middle = (low + high) / 2
        if is_allowed(middle):
            low = middle
        else:
            high = middle
    return low


def main() -> None:
    """Compute and store h_+ and p_+ for every posterior of the command line."""
    for name in sys.argv[1:]:
        begin = time.time()
        problem = problems.ALL[name]()
        run_path = problems.DATA / f"bands_{name}_B{BATCH_SIZE}_s1.npz"
        automatic = float(np.load(run_path)["step_size"])
        rng = np.random.default_rng(SEED)
        dim = problem.model.dim
        errors_of = errors_at(problem.model)
        smallest = kicks.CUT / (LARGEST_MULTIPLE * automatic) ** 2
        group = 0 if dim <= 60 else 1 if dim <= 500 else 2
        n_weighted, n_uniform = N_WEIGHTED[group], N_UNIFORM[group]

        noise = np.zeros((dim, dim))
        weighted, weights, uniform, parts = [], [], [], []
        for position in positions_of(name, problem, rng):
            errors = errors_of(position)
            n_data = len(errors)
            noise += errors.T @ errors / (n_data * BATCH_SIZE * N_POSITIONS)
            squares = (errors**2).sum(1)
            chances = (1 - TILT) / n_data + TILT * squares / squares.sum()
            found = draw(
                errors, chances, n_weighted // N_POSITIONS, smallest, rng
            )
            weighted.append(found[0])
            weights.append(found[1])
            parts += found[2]
            equal = np.full(n_data, 1 / n_data)
            uniform.append(
                draw(errors, equal, n_uniform // N_POSITIONS, None, rng)[0]
            )
        weighted, weights = np.concatenate(weighted), np.concatenate(weights)
        uniform = np.concatenate(uniform)
        parts = Parts(*(np.concatenate(p) for p in zip(*parts, strict=True)))
        parts = parts._replace(weights=parts.weights / n_weighted)
        if parts.vectors.size > MAX_ENTRIES:
            raise MemoryError("Too many eigenvectors for this posterior.")

        mean_noise = float((weights * weighted[:, 2]).mean())
        noise_step = math.sqrt(SLACK * MAX_NOISE / mean_noise)
        largest = largest_safe_step(
            parts, noise, min(noise_step, LARGEST_MULTIPLE * automatic)
        )

        # The event at h_+ for sets of R batches of the sampler.
        above = excess(uniform, largest)
        heat = largest**2 * uniform[:, 2]
        limit = refresh_part(largest)
        chance = []
        for n_batches in PHASES:
            hits = 0
            for _ in range(N_SETS // 500):
                sets = rng.integers(0, len(above), (500, n_batches))
                hits += int(
                    (
                        (above[sets].mean(1) <= limit)
                        & (heat[sets].mean(1) <= MAX_NOISE)
                    ).sum()
                )
            chance.append(hits / N_SETS)

        seeds_path = problems.DATA / f"seeds_{name}_B{BATCH_SIZE}.npz"
        steps = (
            np.load(seeds_path)["step_sizes"]
            if seeds_path.exists()
            else np.array([automatic])
        )
        result = {
            "step_size": automatic,
            "largest_step": largest,
            "noise_step": noise_step,
            "chance_one": chance[0],
            "chance_four": chance[1],
            "share_beyond": float((above > 0).mean()),
            "bound_four": float((above <= PHASES[1] * limit).mean())
            ** PHASES[1],
            "mean_weight": float(weights.mean()),
            "n_vectors": len(parts.values),
            "n_warm_ups": len(steps),
            "n_above": int((steps > largest).sum()),
            "largest_ratio": float(steps.max() / largest),
            "seconds": time.time() - begin,
        }
        np.savez(problems.DATA / f"safe_step_{name}.npz", **result)
        print(
            name,
            f"ratio={largest / automatic:.4f}",
            *(f"{k}={float(v):.4g}" for k, v in result.items()),
            flush=True,
        )


if __name__ == "__main__":
    main()
