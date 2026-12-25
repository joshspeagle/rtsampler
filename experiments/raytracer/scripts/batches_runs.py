"""Runs for the figure `batches`: the ray tracer with batches on real data.

Usage: python batches_runs.py PART NAME, where NAME is a posterior of
`regressions.py`, and PART is one of

* `reference`: mean and covariance of the posterior, by importance sampling or,
  for `additive` and `cubic` with more than 100 parameters, from a long run of
  NUTS. This run needs the part `pilot`, a shorter run that finds the scales.
* `price`: the sampler in the coordinates that whiten the noise, with batches
  of 16 to 4,096 data, and for `cubic` with batches of 64 data.
* `scaled`: the sampler with batches of 64 data in coordinates that are only
  scaled by the posterior standard deviations.
* `diag_j`: the sampler with batches of 64 data in coordinates scaled by the
  diagonal of J^(1/2) (diagonal noise preconditioning, as in Sommer et al.
  2026).
* `recommended`: the sampler in whitened coordinates at the recommended batch
  size B ≈ 3% N (620 for doctor/houses/additive, 190 for survey).
* `normal`: the known answer for `scaled`, from a simulation of a normal
  posterior with the same derivatives at the mode, without the package.
* `sghmc`, `sgnht`: two other samplers with batches of 64 data, in the
  coordinates and with the step of `price`.

The settings follow from the noise and the curvature at the mode and budgets of
1% for the bias. Nothing is tuned.
"""

from __future__ import annotations

import math
import pathlib
import sys
import time
from typing import Any

import jax
import jax.numpy as jnp
import numpy as np
import rtsampler
from rtsampler import adjusted
from rtsampler import baselines
from rtsampler import chains
from rtsampler import core
from rtsampler import diagnostics
from rtsampler import kicks
from rtsampler import raytrace
from rtsampler import steps
from rtsampler import whitening
from scipy import linalg

import batch_settings
import regressions

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

NAMES = tuple(regressions.ALL)
BATCH_SIZES = (16, 64, 256, 1024, 4096)
# Recommended batch sizes B ≈ 3% N (even integers).
RECOMMENDED_BATCH = {
    "doctor": 620,
    "houses": 620,
    "survey": 190,
    "additive": 620,
    "cubic": 620,
}
# Posteriors with more than 100 parameters.
WIDE = ("additive", "cubic")
# Blocks of 25 correlation times in each chain, fewer for the larger data sets.
N_BLOCKS = {"doctor": 4, "houses": 4, "survey": 8, "cubic": 2, "additive": 4}
# Steps whose batches are drawn at once. Other runs take the 1,000 of the
# package, which would need 3 to 5 GB for these.
BLOCK_LENGTHS = {
    ("doctor", 4096): 200,
    ("houses", 4096): 200,
    ("survey", 1024): 200,
    ("survey", 4096): 200,
    ("additive", 1024): 200,
    ("additive", 4096): 100,
}
# Time between recorded positions.
SPACING = 0.25
# Degrees of freedom of the proposals of the importance sampler.
DEGREES = 8.0


def reference(name: str, n_draws: int = 200_000) -> dict[str, np.ndarray]:
    """Compute the first two moments of a posterior by importance sampling.

    The method is that of thermostat/scripts/reference.py. The proposals come
    from a Student law around the mode with the inverse Hessian as scale matrix.
    Two short rounds adapt its center and scale to the weighted draws.

    Args:
        name: Name of the posterior.
        n_draws: Number of draws in the last round, a multiple of 40.

    Returns:
        The mean, the covariance, the effective number of draws, and the
        variances along the 2 D directions of `regressions.Frame` with their
        standard errors from 40 blocks.
    """
    model = regressions.ALL[name]()
    frame = regressions.frame(model)
    losses = jax.jit(jax.vmap(model.loss))
    rng = np.random.default_rng(10_000 + NAMES.index(name))
    center = np.asarray(frame.whitened.center)
    scale = linalg.inv(np.asarray(jax.hessian(model.loss)(center)))
    for size in (20_000, 20_000, n_draws):
        root = linalg.cholesky((scale + scale.T) / 2, lower=True)
        steps = rng.standard_normal((size, model.dim))
        steps *= np.sqrt(DEGREES / rng.chisquare(DEGREES, size))[:, None]
        draws = center + steps @ root.T
        parts = [np.asarray(losses(part)) for part in np.split(draws, 200)]
        square = np.sum(steps**2, axis=1)
        proposal = -(DEGREES + model.dim) / 2 * np.log1p(square / DEGREES)
        weights = -np.concatenate(parts) - proposal
        weights = np.exp(weights - weights.max())
        weights /= weights.sum()
        center = weights @ draws
        scale = (draws - center).T @ ((draws - center) * weights[:, None])
    squares = ((draws - center) @ frame.projections.T) ** 2
    blocks = [
        np.average(squares[start::40], axis=0, weights=weights[start::40])
        for start in range(40)
    ]
    return {
        "mean": center,
        "covariance": scale,
        "effective": 1 / np.sum(weights**2),
        "variance": weights @ squares,
        "variance_error": np.std(blocks, axis=0, ddof=1) / math.sqrt(40),
    }


def long_reference(
    name: str, is_pilot: bool, n_chains: int = 8
) -> dict[str, np.ndarray]:
    """Compute the first two moments of a posterior with NUTS.

    The chains of the pilot run move in coordinates in which the normal
    approximation at the mode is standard normal, and those of the final run in
    coordinates that give the draws of the pilot run the covariance I.

    Args:
        name: Name of the posterior.
        is_pilot: Whether to make the pilot run with 3,000 draws per chain or
            the final run with 6,000, both after a warm-up of 500.
        n_chains: Number of chains.

    Returns:
        The same numbers as `reference`, with standard errors from ten blocks
        in every chain, and the largest split R-hat.
    """
    model = regressions.ALL[name]()
    frame = regressions.frame(model)
    if is_pilot:
        n_draws, seed = 3000, 10_000 + NAMES.index(name)
        center = np.asarray(frame.whitened.center)
        covariance = linalg.inv(np.asarray(jax.hessian(model.loss)(center)))
    else:
        n_draws, seed = 6000, 10_050 + NAMES.index(name)
        known = np.load(DATA / f"batches_pilot_{name}.npz")
        center, covariance = known["mean"], known["covariance"]
    root = linalg.cholesky((covariance + covariance.T) / 2, lower=True)
    coordinates = whitening.Coordinates(jnp.asarray(center), jnp.asarray(root))
    found = adjusted.sample_nuts(
        whitening.transformed(model, coordinates),
        jax.random.key(seed),
        n_steps=n_draws,
        n_chains=n_chains,
        n_warm_up=500,
        start=np.random.default_rng(seed).standard_normal(
            (n_chains, len(root))
        ),
    )
    draws = center + np.asarray(found.draws, np.float64) @ root.T
    flat = draws.reshape(-1, model.dim)
    mean = flat.mean(0)
    components = (draws - mean) @ frame.projections.T
    squares = components**2
    blocks = squares.reshape(10 * n_chains, -1, squares.shape[-1]).mean(1)
    effective = [
        diagnostics.effective_size(column, 4)
        for column in np.moveaxis(squares, -1, 0)
    ]
    rhat = [
        diagnostics.split_rhat(column)
        for column in np.moveaxis(components, -1, 0)
    ]
    print(f"R-hat {max(rhat):.4f}, effective {min(effective):.0f} (squares)")
    return {
        "mean": mean,
        "covariance": np.cov(flat.T),
        "effective": np.array(min(effective)),
        "rhat": np.array(max(rhat)),
        "variance": squares.mean((0, 1)),
        "variance_error": blocks.std(0, ddof=1) / math.sqrt(len(blocks)),
    }


def predicted_price(
    widths: np.ndarray, settings: raytrace.Settings, level: float, dim: int
) -> tuple[np.ndarray, np.ndarray]:
    """Predict the passes per independent draw for a normal posterior.

    For small steps a coordinate with the posterior variance w follows the
    Langevin equation with the score -x / w and the friction
    g = gamma_n D / (D - 1) + gamma_r. Its correlation time is 2 g w, and that
    of its square is g w + 1 / g.

    Args:
        widths: Variances w of the posterior along its axes, shape (Q,).
        settings: Step size and refresh rule.
        level: Variance of the noise of one datum over N.
        dim: Number D of parameters.

    Returns:
        The costs for x and for x^2 in passes, both with the shape (Q,).
    """
    friction = settings.noise_friction * dim / (dim - 1)
    if settings.refresh == "partial":
        friction += 1 - settings.noise_friction
    first = 2 * friction * widths
    second = friction * widths + 1 / friction
    # A unit of time takes 1 / h steps with B data.
    passes = level / (2 * settings.noise_friction)
    return passes * first, passes * second


def correlation_times(
    draws: np.ndarray, n_blocks: int
) -> tuple[np.ndarray, np.ndarray]:
    """Estimate autocorrelation times from the scatter of the means of blocks.

    `diagnostics.autocorrelation_time` computes the same numbers and rejects
    those that exceed a twentieth of a block. The blocks here have 25 times the
    predicted correlation time, so this rule would remove only estimates that
    are high by chance.

    Args:
        draws: Recorded quantities, shape (C, T, Q).
        n_blocks: Number of blocks in each chain, a divisor of T.

    Returns:
        The times in units of the spacing of the draws, and their standard
        errors, both with the shape (Q,).
    """
    blocks = draws.reshape(len(draws) * n_blocks, -1, draws.shape[-1])
    scatter = blocks.mean(1).var(0, ddof=1) / draws.var((0, 1))
    times = blocks.shape[1] * scatter
    return times, times * math.sqrt(2 / (len(blocks) - 1))


def kernel(
    sampler: str,
    model: core.Model,
    settings: raytrace.Settings,
    starts: jax.Array,
    noise: jax.Array,
) -> tuple[core.Step, Any, Any]:
    """Build a sampler with the step and the total friction of the settings.

    Args:
        sampler: "ray" for the ray tracer. "sghmc" removes the noise with the
            friction of the settings, and "sgnht" adapts one friction, which
            starts at this value. Both add the push of a partial refresh.
        model: The posterior in the coordinates of the run.
        settings: Step size and refresh rule.
        starts: Positions, shape (C, D).
        noise: Standard normal numbers for the velocities, shape (C, D).

    Returns:
        The kernel, its first states and its parameters.
    """
    if sampler == "ray":
        states = steps.RayState(starts, jax.vmap(kicks.unit)(noise))
        params = steps.RayParams(settings.step_size, settings.strength)
        return steps.ray(model), states, params
    added = 1 - settings.noise_friction if settings.strength else 0.0
    friction = settings.noise_friction + added
    if sampler == "sghmc":
        return (
            baselines.sghmc(model),
            steps.ThermostatState(starts, noise),
            baselines.SghmcParams(
                settings.step_size, friction, settings.noise_friction
            ),
        )
    return (
        baselines.sgnht(model),
        baselines.NoseHooverState(
            starts, noise, jnp.full(len(starts), friction)
        ),
        baselines.NoseHooverParams(settings.step_size, added),
    )


def simulate(
    name: str,
    is_whitened: bool,
    batch_size: int,
    n_blocks: int,
    seed: int,
    sampler: str = "ray",
) -> dict[str, np.ndarray]:
    """Run the sampler in one set of coordinates and summarize its positions.

    The 64 chains (32 with batches of 4,096 data and for the posteriors with
    more than 100 parameters) start from the normal law with the reference
    moments. Each of them consists of blocks of 25 predicted correlation times
    of the slowest coordinate, after a burn-in of one block.

    Args:
        name: Name of the posterior.
        is_whitened: Whether the coordinates whiten the noise. Otherwise they
            are only scaled.
        batch_size: Number B of data in a batch.
        n_blocks: Number of blocks in each chain.
        seed: Seed of the run.
        sampler: Name of the sampler, see `kernel`.

    Returns:
        The settings, and the results for the 2 D projections of the frame. The
        latter are the costs of an independent draw of x and of x^2 in passes,
        and the variances over the reference, all with standard errors. The laws
        of the costs belong to the D axes in the coordinates of the run.
    """
    model = regressions.ALL[name]()
    frame = regressions.frame(model)
    known = np.load(DATA / f"batches_reference_{name}.npz")
    coordinates, level, widths = frame.whitened, 1.0, frame.widths
    inverse = np.linalg.inv(np.asarray(frame.whitened.factor))
    if not is_whitened:
        coordinates, level = frame.scaled, frame.level
        widths = frame.scaled_widths
        inverse = np.diag(1 / np.asarray(frame.scaled.factor))
    settings = batch_settings.choose_settings(
        level * model.n_data, 1 / widths.min(), model.dim, batch_size
    )
    laws = predicted_price(widths, settings, level, model.dim)

    n_chains = 32 if batch_size == 4096 or name in WIDE else 64
    keys = jax.random.split(jax.random.key(seed))
    draws = jax.random.multivariate_normal(
        keys[0], known["mean"], known["covariance"], (n_chains,)
    )
    starts = (draws - coordinates.center) @ inverse.T
    direction_key, run_key = jax.random.split(keys[1])
    noise = jax.random.normal(direction_key, starts.shape)
    per_record = max(1, round(SPACING / settings.step_size))
    passes = per_record * batch_size / model.n_data
    length = math.ceil(25 * np.max(laws) / passes)
    n_kept = n_blocks * length
    projections = jnp.asarray(frame.projections)
    mean = jnp.asarray(known["mean"])
    transformed = whitening.transformed(model, coordinates)
    step, states, params = kernel(sampler, transformed, settings, starts, noise)
    begin = time.perf_counter()
    _, trace = chains.run_chains(
        step,
        states,
        params,
        chains.batch_indices(transformed, batch_size),
        run_key,
        (n_kept + length) * per_record,
        observe=lambda x: projections @ (coordinates.to_original(x) - mean),
        thin=per_record,
        block_length=BLOCK_LENGTHS.get((name, batch_size), 1000),
    )
    kept = np.asarray(trace.draws[:, -n_kept:], np.float64)
    first, first_error = correlation_times(kept, n_blocks)
    second, second_error = correlation_times(kept**2, n_blocks)
    ratios = np.mean(kept**2, axis=1) / known["variance"]
    row = {
        "batch_size": batch_size,
        "step_size": settings.step_size,
        "noise_friction": settings.noise_friction,
        "refresh": settings.refresh,
        "strength": settings.strength,
        "n_passes": (n_kept + length) * passes,
        "price": passes * first,
        "price_error": passes * first_error,
        "price_law": laws[0],
        "square_price": passes * second,
        "square_price_error": passes * second_error,
        "square_price_law": laws[1],
        "ratio": ratios.mean(0),
        "ratio_error": ratios.std(0, ddof=1) / math.sqrt(n_chains),
        "diverged": np.sum(trace.diverged),
        "seconds": time.perf_counter() - begin,
    }
    own = slice(0, model.dim) if is_whitened else slice(model.dim, None)
    for key, value in row.items():
        array = np.asarray(value)
        if array.size == 2 * model.dim:
            array = array[own]
        print(f"  {key}: {np.round(array, 4) if array.ndim else value}")
    sys.stdout.flush()
    return {key: np.asarray(value) for key, value in row.items()}


def price(name: str) -> dict[str, np.ndarray]:
    """Run all batch sizes in the coordinates that whiten the noise.

    Args:
        name: Name of the posterior.

    Returns:
        The results of `simulate` with a leading axis for the batch size, the
        variances of the normal approximation along the whitened axes, N, and
        the cost of the search for the mode and of the matrix J in passes.
    """
    model = regressions.ALL[name]()
    seed = 10_100 + 10 * NAMES.index(name)
    rows = [
        simulate(name, True, batch_size, N_BLOCKS[name], seed + number)
        for number, batch_size in enumerate(BATCH_SIZES)
        if name != "cubic" or batch_size == 64
    ]
    found = {key: np.stack([row[key] for row in rows]) for key in rows[0]}
    found["widths"] = regressions.frame(model).widths
    found["n_data"] = np.array(model.n_data)
    found["setup_passes"] = np.array(whitening.whiten(model)[1] / model.n_data)
    return found


def scaled(name: str) -> dict[str, np.ndarray]:
    """Run batches of 64 data in coordinates that are only scaled."""
    return simulate(name, False, 64, 2, 10_200 + NAMES.index(name))


def diag_j(name: str, batch_size: int = 64) -> dict[str, np.ndarray]:
    """Run batches of 64 data with diagonal-of-J noise preconditioning.

    In coordinates x with theta = center + D_J x and D_J = diag(J)^(-1/2),
    every coordinate has unit noise variance at the mode (mean noise level 1),
    while off-diagonal noise correlations remain.
    """
    model = regressions.ALL[name]()
    frame = regressions.frame(model)
    known = np.load(DATA / f"batches_reference_{name}.npz")
    factor_w = np.asarray(frame.whitened.factor)
    inv_w = np.linalg.inv(factor_w)
    j_matrix = inv_w.T @ inv_w
    diag_scale = 1.0 / np.sqrt(np.diag(j_matrix))
    coords = whitening.Coordinates(frame.whitened.center, jnp.asarray(diag_scale))
    hessian = np.asarray(jax.hessian(model.loss)(frame.whitened.center))
    diag_hessian = hessian * np.outer(diag_scale, diag_scale)
    curvatures, axes = np.linalg.eigh(diag_hessian)
    curvatures, axes = curvatures[::-1], axes[:, ::-1]
    widths = 1.0 / curvatures
    proj_diag = np.sqrt(curvatures)[:, None] * (axes.T / diag_scale)
    noise_diag = j_matrix * np.outer(diag_scale, diag_scale)
    shares = np.einsum("ji,jk,ki->i", axes, noise_diag, axes)
    level = float(np.trace(noise_diag) / model.dim)
    settings = batch_settings.choose_settings(
        level * model.n_data, float(curvatures[0]), model.dim, batch_size
    )
    laws = predicted_price(widths, settings, level, model.dim)
    n_chains = 32 if name in WIDE else 64
    seed = 10_600 + NAMES.index(name)
    keys = jax.random.split(jax.random.key(seed))
    draws = jax.random.multivariate_normal(
        keys[0], known["mean"], known["covariance"], (n_chains,)
    )
    starts = (draws - np.asarray(coords.center)) / diag_scale
    direction_key, run_key = jax.random.split(keys[1])
    noise = jax.random.normal(direction_key, starts.shape)
    per_record = max(1, round(SPACING / settings.step_size))
    passes = per_record * batch_size / model.n_data
    length = math.ceil(25 * np.max(laws) / passes)
    n_blocks = 2
    n_kept = n_blocks * length
    ref_cov = known["covariance"]
    ref_var_diag = np.einsum("ij,jk,ik->i", proj_diag, ref_cov, proj_diag)
    ref_var_all = np.concatenate([known["variance"], ref_var_diag])
    proj_all = jnp.asarray(np.concatenate([frame.projections, proj_diag]))
    mean = jnp.asarray(known["mean"])
    transformed = whitening.transformed(model, coords)
    step, states, params = kernel("ray", transformed, settings, starts, noise)
    begin = time.perf_counter()
    _, trace = chains.run_chains(
        step,
        states,
        params,
        chains.batch_indices(transformed, batch_size),
        run_key,
        (n_kept + length) * per_record,
        observe=lambda x: proj_all @ (coords.to_original(x) - mean),
        thin=per_record,
        block_length=BLOCK_LENGTHS.get((name, batch_size), 1000),
    )
    kept = np.asarray(trace.draws[:, -n_kept:], np.float64)
    first, first_error = correlation_times(kept, n_blocks)
    second, second_error = correlation_times(kept**2, n_blocks)
    ratios = np.mean(kept**2, axis=1) / ref_var_all
    d = model.dim
    row = {
        "batch_size": batch_size,
        "step_size": settings.step_size,
        "noise_friction": settings.noise_friction,
        "refresh": settings.refresh,
        "strength": settings.strength,
        "n_passes": (n_kept + length) * passes,
        "price": passes * first,
        "price_error": passes * first_error,
        "price_law": laws[0],
        "square_price": passes * second,
        "square_price_error": passes * second_error,
        "square_price_law": laws[1],
        "ratio": ratios.mean(0),
        "ratio_error": ratios.std(0, ddof=1) / math.sqrt(n_chains),
        "diag_ratio": ratios[:, 2 * d :].mean(0),
        "diag_ratio_error": ratios[:, 2 * d :].std(0, ddof=1) / math.sqrt(n_chains),
        "diag_price": passes * first[2 * d :],
        "diag_price_error": passes * first_error[2 * d :],
        "diag_shares": shares,
        "diag_eigs": np.linalg.eigvalsh(noise_diag),
        "widths": widths,
        "diverged": np.sum(trace.diverged),
        "seconds": time.perf_counter() - begin,
    }
    print(
        f"  diag_j {name}: eigs=[{row['diag_eigs'][0]:.3f}, {row['diag_eigs'][-1]:.3f}] "
        f"ratio=[{row['diag_ratio'].min():.3f}, {row['diag_ratio'].max():.3f}] "
        f"max_price={row['diag_price'].max():.2f}({row['diag_price_error'][np.argmax(row['diag_price'])]:.2f})",
        flush=True,
    )
    return {key: np.asarray(value) for key, value in row.items()}


def recommended(name: str) -> dict[str, np.ndarray]:
    """Run whitened ray tracer at the recommended B ≈ 3% N batch size."""
    batch_size = RECOMMENDED_BATCH[name]
    seed = 10_700 + NAMES.index(name)
    row = simulate(name, True, batch_size, N_BLOCKS[name], seed)
    model = regressions.ALL[name]()
    row["widths"] = regressions.frame(model).widths
    row["n_data"] = np.array(model.n_data)
    return row


def rival(name: str, sampler: str) -> dict[str, np.ndarray]:
    """Run another sampler with batches of 64 data in whitened coordinates."""
    seed = 10_400 + 10 * NAMES.index(name) + (sampler == "sgnht")
    return simulate(name, True, 64, N_BLOCKS[name], seed, sampler)


def normal(name: str, n_chains: int = 1000) -> dict[str, np.ndarray]:
    """Simulate a normal posterior that has the same derivatives at the mode.

    In the scaled coordinates its precision is that of the posterior, and the
    noise is normal with the covariance of the single gradients. The noise
    friction is 1 and the step h = 0.02, so only the finite dimension separates
    the variances from the shares of the noise.

    Args:
        name: Name of the posterior.
        n_chains: Number of chains. They run for 50 correlation times of the
            slowest coordinate, and the first 10 are left out.

    Returns:
        The variances along the principal axes over those of the target, with
        standard errors from the scatter of the chains, shape (D,).
    """
    frame = regressions.frame(regressions.ALL[name]())
    dim, step_size = len(frame.widths), 0.02
    deviations = np.asarray(frame.scaled.factor)
    # Rows that map x to components of variance 1, and a root of the noise.
    components = frame.projections[dim:] * deviations
    precision = components.T @ components
    root = np.linalg.inv(np.asarray(frame.whitened.factor)) * deviations
    root *= math.sqrt(2 / step_size / frame.level)
    drift = step_size / 2 * math.sqrt(dim)

    rng = np.random.default_rng(10_300 + NAMES.index(name))
    x = rng.standard_normal((n_chains, dim)) @ np.linalg.inv(components).T
    u = rng.standard_normal((n_chains, dim))
    u /= np.linalg.norm(u, axis=1, keepdims=True)
    slowest = 2 / np.linalg.eigvalsh(precision)[0]
    n_steps, n_burn = (round(n * slowest / step_size) for n in (50, 10))
    total = np.zeros((n_chains, dim))
    for number in range(n_steps):
        x += drift * u
        score = rng.standard_normal((n_chains, dim)) @ root - x @ precision
        size = np.linalg.norm(score, axis=1, keepdims=True)
        score /= size
        turn = 2 * drift / (dim - 1) * size
        cosine = np.sum(u * score, axis=1, keepdims=True)
        u += score * (np.sinh(turn) + cosine * (np.cosh(turn) - 1))
        u /= np.linalg.norm(u, axis=1, keepdims=True)
        x += drift * u
        if number >= n_burn:
            total += (x @ components.T) ** 2
    means = total / (n_steps - n_burn)
    row = {
        "ratio": means.mean(0),
        "ratio_error": means.std(0, ddof=1) / math.sqrt(n_chains),
        "shares": frame.shares,
    }
    print(*(f"{key}={np.round(value, 4)}" for key, value in row.items()))
    return row


PARTS = {
    "reference": reference,
    "price": price,
    "scaled": scaled,
    "diag_j": diag_j,
    "recommended": recommended,
    "normal": normal,
}


def main() -> None:
    """Make one part of the runs for one posterior and store it."""
    part, name = sys.argv[1:]
    begin = time.perf_counter()
    if part in ("sghmc", "sgnht"):
        found = rival(name, part)
    elif part == "pilot" or (part == "reference" and name in WIDE):
        found = long_reference(name, part == "pilot")
    else:
        found = PARTS[part](name)
    seconds = time.perf_counter() - begin
    np.savez(
        DATA / f"batches_{part}_{name}.npz",
        **found,
        package=PACKAGE,
        wall_seconds=seconds,
    )
    print(f"{part} {name}: {seconds:.0f} s")


if __name__ == "__main__":
    main()
