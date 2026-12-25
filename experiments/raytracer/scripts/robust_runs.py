"""Runs for the figure `robust`: a wrong noise level.

Usage: python robust_runs.py PART with one of the parts

* `level`: variance of SGHMC and of the ray tracer if both get their settings
  from an assumed noise level that is wrong by a factor from 0.1 to 10.
* `position`: skewness of both samplers if the noise level depends on the first
  coordinate, for slopes of its logarithm up to 0.5.
* `steep`: the same for slopes up to 1.2.
* `reference`: the known answer for the ray tracer in the last two parts, from a
  long simulation of four numbers per chain without the package.
* `slopes`: how much the noise level of five real regressions changes over one
  standard deviation of the posterior.
* `real_skew`: real-data skewness verification on `survey` and `doctor`
  (comparing ray tracer, SGHMC, and SGNHT against the exact reference along
  the steepest noise-gradient direction).

Except for `slopes`, the target is the standard normal law, and the noise is
normal.
"""

from __future__ import annotations

from collections.abc import Callable
import math
import pathlib
import sys
import time

import jax
import jax.numpy as jnp
import numpy as np
import problems
import rtsampler
from rtsampler import baselines
from rtsampler import chains
from rtsampler import kicks
from rtsampler import laws
from rtsampler import raytrace
from rtsampler import steps
from rtsampler import whitening
from rtsampler.models import hierarchical

import batch_settings
import posteriors
import uneven_noise

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

DIM = 100
# Variance sigma^2 of the noise of one kick per coordinate.
NOISE_VARIANCE = 20.0
# Largest and smallest logarithm of the relative noise level of `profile`.
BOUND = 2.0


def mean_and_error(draws: np.ndarray) -> tuple[float, float]:
    """Average over independent chains.

    Args:
        draws: Values, shape (C, T).

    Returns:
        The mean and its standard error from the scatter of the chains.
    """
    means = draws.mean(1)
    return float(means.mean()), float(means.std(ddof=1) / math.sqrt(len(means)))


def level(
    ratios: np.ndarray, seed: int, n_chains: int = 64
) -> dict[str, np.ndarray]:
    """Run both samplers at the settings for several assumed noise levels.

    The step size and the refresh are those of Algorithm 2 for the assumed level
    and budgets of 1%. SGHMC uses the same step and removes the assumed noise
    with the friction (assumed variance) h / 2. A run lasts 400 units of time,
    and the first tenth of it is left out.

    Args:
        ratios: Assumed over true noise variance, shape (R,).
        seed: Seed of the first ratio. The others follow.
        n_chains: Number of chains, which start near their stationary law.

    Returns:
        One entry per assumed level: its ratio to the true level, h, the noise
        friction, the variance of both samplers with errors, and the laws, which
        hold as D grows for the ray tracer and in every dimension for SGHMC.
    """
    model = uneven_noise.model(DIM, NOISE_VARIANCE)
    batch_size = uneven_noise.BATCH_SIZE
    rows = []
    for number, ratio in enumerate(ratios):
        assumed = ratio * NOISE_VARIANCE
        settings = batch_settings.choose_settings(
            assumed * batch_size, 1.0, DIM, batch_size
        )
        n_steps = 100 * math.ceil(400 / settings.step_size / 100)
        keys = jax.random.split(jax.random.key(seed + number), 4)
        starts = jax.random.normal(keys[0], (n_chains, DIM))
        found = raytrace.WarmUp(
            model=model,
            coordinates=whitening.Coordinates(jnp.zeros(DIM), jnp.ones(DIM)),
            starts=starts,
            settings=settings,
            pilot=None,
            batch_size=batch_size,
            cost=0,
            obstacle="",
        )
        rays = raytrace.run(keys[1], found, n_steps=n_steps, observe=_square)
        friction = assumed * settings.step_size / 2
        spread = ratio**-0.5
        velocities = jax.random.normal(keys[2], (n_chains, DIM))
        _, trace = chains.run_chains(
            baselines.sghmc(model),
            steps.ThermostatState(spread * starts, spread * velocities),
            baselines.SghmcParams(settings.step_size, friction, friction),
            chains.batch_indices(model, batch_size),
            keys[3],
            n_steps,
            observe=_square,
        )
        ray, ray_error = _late_mean(rays.draws)
        sghmc, sghmc_error = _late_mean(trace.draws)
        row = {
            "ratio": ratio,
            "step_size": settings.step_size,
            "friction": NOISE_VARIANCE * settings.step_size / 2,
            "refresh": settings.refresh,
            "ray": ray,
            "ray_error": ray_error,
            "ray_law": laws.ray_variance(settings.step_size, NOISE_VARIANCE),
            "sghmc": sghmc,
            "sghmc_error": sghmc_error,
            "sghmc_law": laws.sghmc_variance(
                settings.step_size, friction, NOISE_VARIANCE, 0.0
            ),
        }
        print(*(f"{key}={value}" for key, value in row.items()), flush=True)
        rows.append(row)
    columns = {key: np.array([row[key] for row in rows]) for key in rows[0]}
    return {**columns, "dim": np.array(DIM)}


def _square(x: jax.Array) -> jax.Array:
    return jnp.mean(x**2)


def _late_mean(draws: np.ndarray) -> tuple[float, float]:
    """Average a run without its first tenth."""
    return mean_and_error(draws[:, draws.shape[1] // 10 :])


def profile(slope: float) -> Callable[[jax.Array], jax.Array]:
    """Build the relative noise variance as a function of the position.

    Its logarithm is slope z - slope^2 / 2 between the bounds -2 and 2, and its
    mean over a standard normal z is 1.
    """

    def raw(z: jax.Array) -> jax.Array:
        return jnp.exp(jnp.clip(slope * z - slope**2 / 2, -BOUND, BOUND))

    grid = jnp.linspace(-12.0, 12.0, 240_001)
    weights = jnp.exp(-(grid**2) / 2)
    mean = jnp.sum(raw(grid) * weights) / jnp.sum(weights)
    return lambda z: raw(z) / mean


def position(
    slopes: tuple[float, ...],
    seed: int,
    step_size: float = 0.1,
    n_chains: int = 64,
    n_steps: int = 40_000,
) -> dict[str, np.ndarray]:
    """Run both samplers with a noise level that depends on x_1.

    The noise friction at the mean level is 1. SGHMC removes the noise of the
    mean level, and the ray tracer runs without a refresh. The first 5,000 steps
    are left out.

    Args:
        slopes: Slopes of the log noise level.
        seed: Seed of the first slope. The others follow.
        step_size: Step h.
        n_chains: Number of chains, which start from draws of the target.
        n_steps: Number of steps per chain.

    Returns:
        The slopes, and the skewness of both samplers with its error and the
        exact value for SGHMC.
    """
    variance = 2 / step_size
    batch_size = uneven_noise.BATCH_SIZE
    rows = []
    for number, slope in enumerate(slopes):
        relative = profile(slope)
        model = uneven_noise.model(DIM, variance, profile=relative)
        inputs = chains.batch_indices(model, batch_size)
        keys = jax.random.split(jax.random.key(seed + number), 4)
        starts = jax.random.normal(keys[0], (n_chains, DIM))
        velocities = jax.random.normal(keys[1], (n_chains, DIM))
        runs = {
            "ray": (
                steps.ray(model),
                steps.RayState(starts, jax.vmap(kicks.unit)(velocities)),
                steps.RayParams(step_size, 0.0),
            ),
            "sghmc": (
                baselines.sghmc(model),
                steps.ThermostatState(starts, velocities),
                baselines.SghmcParams(step_size, 1.0, 1.0),
            ),
        }
        row = {"slope": slope, "sghmc_law": sghmc_skewness(slope, step_size)}
        for name, (kernel, states, params) in runs.items():
            _, trace = chains.run_chains(
                kernel,
                states,
                params,
                inputs,
                keys[2],
                n_steps,
                observe=lambda x: x[0] ** jnp.arange(1, 4),
                block_length=5_000,
            )
            row[name], row[f"{name}_error"] = skewness(trace.draws[:, 5_000:])
        print(*(f"{key}={value}" for key, value in row.items()), flush=True)
        rows.append(row)
    found = {key: np.array([row[key] for row in rows]) for key in rows[0]}
    return {**found, "step_size": np.array(step_size), "dim": np.array(DIM)}


def _from_moments(moments: np.ndarray) -> np.ndarray:
    """Compute the skewness from the means of x, x^2, x^3, shape (..., 3)."""
    first, second, third = np.moveaxis(moments, -1, 0)
    variance = second - first**2
    central = third - 3 * first * second + 2 * first**3
    return central / variance**1.5


def skewness(powers: np.ndarray) -> tuple[float, float]:
    """Estimate a skewness and its error from independent chains.

    Args:
        powers: Values of x, x^2 and x^3, shape (C, T, 3).

    Returns:
        The skewness of all draws, and its standard error by the jackknife over
        the chains.
    """
    means = powers.mean(1)
    n_chains = len(means)
    left_out = (means.sum(0) - means) / (n_chains - 1)
    values = _from_moments(left_out)
    error = math.sqrt((n_chains - 1) * values.var())
    return float(_from_moments(means.mean(0))), error


def sghmc_skewness(slope: float, step_size: float) -> float:
    """Compute the skewness of x_1 under SGHMC without simulation.

    The pair (x_1, v_1) is a Markov chain of its own. Its density on a grid is
    advanced until it is stationary. A kick is a matrix product with the exact
    normal transition density for each position, and a drift is a shift along x
    with Fourier series.

    Args:
        slope: Slope of the log noise level.
        step_size: Step h. The friction is 1, and the noise at the mean level
            has the variance 2 h per kick.

    Returns:
        The skewness of the recorded positions.
    """
    grid = np.linspace(-14.0, 14.0, 280, endpoint=False)
    relative = np.asarray(profile(slope)(jnp.asarray(grid)))
    variances = 2 * step_size * relative
    kept = 1 - step_size
    centers = kept * grid[None, :] - step_size * grid[:, None]
    # Transition densities, with the axes (position, new velocity, old one).
    gaps = grid[None, :, None] - centers[:, None, :]
    transition = np.exp(-(gaps**2) / (2 * variances[:, None, None]))
    transition /= transition.sum(1, keepdims=True)
    frequencies = 2 * np.pi * np.fft.rfftfreq(grid.size, grid[1] - grid[0])
    shift = np.exp(-1j * step_size * np.outer(frequencies, grid))

    density = np.exp(-(grid[:, None] ** 2 + grid[None, :] ** 2) / 2)
    density /= density.sum()
    for _ in range(round(60 / step_size)):
        kicked = np.einsum("xab,xb->xa", transition, density, optimize=True)
        moved = np.fft.rfft(kicked, axis=0) * shift
        density = np.fft.irfft(moved, grid.size, axis=0)
    records = grid[:, None] + step_size / 2 * grid[None, :]
    moments = [(kicked * records**power).sum() for power in (1, 2, 3)]
    first, second, third = moments
    central = third - 3 * first * second + 2 * first**3
    return float(central / (second - first**2) ** 1.5)


def reference(
    step_size: float = 0.1,
    n_chains: int = 5_000,
    n_steps: int = 30_000,
    n_burn_in: int = 1_000,
) -> dict[str, np.ndarray]:
    """Compute the skewness of x_1 under the ray tracer without the package.

    The other D - 1 coordinates have the same law in every rotated frame. Hence
    x_1, v_1, P = |x|^2 and B = x.v, where P and B leave out the first
    coordinate, form a Markov chain of their own. Of the noise it needs the
    first component, the ones along the other coordinates of v and y, and the
    squared length of the rest, which has D - 3 degrees of freedom.

    Args:
        step_size: Step h. The noise friction at the mean level is 1.
        n_chains: Number of chains, which start from draws of the target.
        n_steps: Number of steps per chain after the burn-in.
        n_burn_in: Number of steps that are left out.

    Returns:
        The slopes, and the skewness with its error.
    """
    h, dim = step_size, DIM
    grid = np.linspace(-12.0, 12.0, 24_001)
    values, errors, slopes = [], [], np.array([*np.arange(7) / 10, 0.8, 1, 1.2])
    for number, slope in enumerate(slopes):
        relative = np.asarray(profile(slope)(jnp.asarray(grid)))
        rng = np.random.default_rng(8400 + number)
        x, v = rng.standard_normal((2, n_chains))
        others = rng.chisquare(dim - 1, n_chains)
        product = np.sqrt(others) * rng.standard_normal(n_chains)
        sums = np.zeros((n_chains, 3))
        for step in range(n_burn_in + n_steps):
            rest = dim - v**2
            y = x + h / 2 * v
            along = (product + h / 2 * rest) / np.sqrt(rest)
            square = others + h * product + h**2 / 4 * rest
            across = np.sqrt(np.maximum(square - along**2, 0.0))
            variance = 2 / h * np.interp(y, grid, relative)
            noise = np.sqrt(variance) * rng.standard_normal((3, n_chains))
            first, second, third = noise - np.stack([y, along, across])
            tail = variance * rng.chisquare(dim - 3, n_chains)
            length = np.sqrt(first**2 + second**2 + third**2 + tail)
            rapidity = h * math.sqrt(dim) / (dim - 1) * length
            cosine = (first * v + second * np.sqrt(rest)) / length
            cosine /= math.sqrt(dim)
            scale = np.cosh(rapidity) + cosine * np.sinh(rapidity)
            push = np.sinh(rapidity) + cosine * (np.cosh(rapidity) - 1)
            push *= math.sqrt(dim) / length
            v = (v + push * first) / scale
            overlap = along * second + across * third
            overlap = (along * np.sqrt(rest) + push * overlap) / scale
            rest = dim - v**2
            x = y + h / 2 * v
            others = square + h * overlap + h**2 / 4 * rest
            product = overlap + h / 2 * rest
            if step >= n_burn_in:
                sums += np.stack([x, x**2, x**3], axis=1)
        value, error = skewness(sums[:, None] / n_steps)
        print(f"slope={slope} skewness={value} error={error}", flush=True)
        values.append(value)
        errors.append(error)
    return {
        "slope": slopes,
        "ray": np.array(values),
        "ray_error": np.array(errors),
        "step_size": np.array(h),
        "dim": np.array(dim),
    }


def real_slopes() -> dict[str, np.ndarray]:
    """Measure the slope of the log noise level on five real regressions.

    The draws are those of the reference runs of the figure `exact_gradients`,
    and exact ones for the linear regression. In coordinates z in which they
    have the covariance I, the noise level is the variance of the score of a
    single datum, averaged over all z_i. The norm of the coefficients of a
    linear fit of its logarithm is the slope along the steepest direction. The
    scatter of the coefficients adds D s^2 / n to the square of the norm, with
    the variance s^2 of the residuals of the n draws, and is subtracted.

    Returns:
        The names of the regressions, D, N, the slopes, the share of the
        variance of the log noise level that the linear fit explains, and the
        standard deviation of the log noise level.
    """
    rows = []
    for name in ("diabetes", "housing", "cancer", "digits", "survey"):
        if name == "survey":
            model = hierarchical.logistic(*posteriors.survey_data())
        else:
            model = posteriors.ALL[name]().model
        if name == "diabetes":
            mode = problems.mode(model)
            factor = np.linalg.cholesky(
                np.linalg.inv(jax.hessian(model.loss)(mode))
            )
            normal = np.random.default_rng(8200).standard_normal
            draws = mode + normal((2_000, model.dim)) @ factor.T
        else:
            path = DATA / f"exact_gradients_reference_{name}.npz"
            with np.load(path) as stored:
                draws = stored["draws"]
        factor = np.linalg.cholesky(np.cov(draws.T))
        scaled = np.linalg.solve(factor, (draws - draws.mean(0)).T).T
        moments = whitening.score_moments(model)
        logs = np.empty(len(draws))
        for number, draw in enumerate(draws):
            mean, second = moments(jnp.asarray(draw))
            covariance = second - np.outer(mean, mean)
            logs[number] = np.log(np.sum((covariance @ factor) * factor))
        columns = np.column_stack([np.ones(len(draws)), scaled])
        fit = np.linalg.lstsq(columns, logs, rcond=None)[0]
        residuals = logs - columns @ fit
        spare = len(draws) - model.dim - 1
        scatter = model.dim * np.sum(residuals**2) / spare / len(draws)
        row = {
            "name": name,
            "dim": model.dim,
            "n_data": model.n_data,
            "slope": math.sqrt(np.sum(fit[1:] ** 2) - scatter),
            "explained": 1 - np.var(residuals) / np.var(logs),
            "spread": logs.std(),
        }
        print(*(f"{key}={value}" for key, value in row.items()), flush=True)
        rows.append(row)
    return {key: np.array([row[key] for row in rows]) for key in rows[0]}


def real_skew(
    names: tuple[str, ...] = ("survey", "doctor"),
    batch_size: int = 64,
    n_chains: int = 64,
) -> dict[str, np.ndarray]:
    """Verify skewness along the steepest noise-gradient direction on real data.

    In whitened coordinates, fit log(tr(Sigma_1(x))) as a linear function of
    posterior draws to find the unit direction u along which the noise level
    grows fastest. Then run ray tracer, SGHMC, and SGNHT at B=64 (settings from
    Algorithm 2) and compare the skewness of u^T x to the reference skewness.
    """
    import regressions

    out: dict[str, np.ndarray] = {"names": np.array(names)}
    for idx, name in enumerate(names):
        model = regressions.ALL[name]()
        frame = regressions.frame(model)
        known = np.load(DATA / f"batches_reference_{name}.npz")
        rng = np.random.default_rng(8500 + idx)
        # Estimate steepest noise-gradient direction in whitened coordinates.
        ref_draws = rng.multivariate_normal(
            known["mean"], known["covariance"], 500
        )
        factor = np.asarray(frame.whitened.factor)
        inv_f = np.linalg.inv(factor)
        w_draws = (ref_draws - np.asarray(frame.whitened.center)) @ inv_f.T
        moments = whitening.score_moments(model)
        logs = np.empty(len(ref_draws))
        for k, d in enumerate(ref_draws):
            m_g, s_g = moments(jnp.asarray(d))
            cov_g = s_g - np.outer(m_g, m_g)
            logs[k] = np.log(np.trace(factor.T @ cov_g @ factor) / model.n_data)
        cols = np.column_stack([np.ones(len(w_draws)), w_draws])
        fit = np.linalg.lstsq(cols, logs, rcond=None)[0]
        direction = fit[1:] / np.linalg.norm(fit[1:])
        # Compute reference skewness via importance sampling around reference.
        center = np.asarray(frame.whitened.center)
        scale = linalg_inv = np.linalg.inv(np.asarray(jax.hessian(model.loss)(center)))
        root = np.linalg.cholesky((scale + scale.T) / 2)
        losses = jax.jit(jax.vmap(model.loss))
        n_is = 100_000
        steps_is = rng.standard_normal((n_is, model.dim))
        steps_is *= np.sqrt(8.0 / rng.chisquare(8.0, n_is))[:, None]
        is_draws = center + steps_is @ root.T
        parts = [np.asarray(losses(p)) for p in np.split(is_draws, 100)]
        prop = -(8.0 + model.dim) / 2 * np.log1p(np.sum(steps_is**2, axis=1) / 8.0)
        w_is = -np.concatenate(parts) - prop
        w_is = np.exp(w_is - w_is.max())
        w_is /= w_is.sum()
        proj_is = ((is_draws - center) @ inv_f.T) @ direction
        m1 = float(np.sum(w_is * proj_is))
        m2 = float(np.sum(w_is * (proj_is - m1) ** 2))
        m3 = float(np.sum(w_is * (proj_is - m1) ** 3))
        ref_skew = m3 / (m2**1.5)
        # Run samplers in whitened coordinates.
        settings = batch_settings.choose_settings(
            float(model.n_data), float(1.0 / frame.widths.min()), model.dim, batch_size
        )
        transformed = whitening.transformed(model, frame.whitened)
        keys = jax.random.split(jax.random.key(8600 + idx), 5)
        starts_orig = jax.random.multivariate_normal(
            keys[0], known["mean"], known["covariance"], (n_chains,)
        )
        starts = (starts_orig - frame.whitened.center) @ inv_f.T
        vel = jax.random.normal(keys[1], starts.shape)
        dir_j = jnp.asarray(direction)
        obs = lambda x: (x @ dir_j) ** jnp.arange(1, 4)
        thin = max(1, round(0.25 / settings.step_size))
        n_steps = max(20_000, 100 * math.ceil(300 / settings.step_size / 100))
        n_steps = math.ceil(n_steps / thin) * thin
        block_length = min(2000, n_steps // thin) * thin
        added = 1.0 - settings.noise_friction if settings.strength else 0.0
        friction = settings.noise_friction + added
        samplers = {
            "ray": (
                steps.ray(transformed),
                steps.RayState(starts, jax.vmap(kicks.unit)(vel)),
                steps.RayParams(settings.step_size, settings.strength),
            ),
            "sghmc": (
                baselines.sghmc(transformed),
                steps.ThermostatState(starts, vel),
                baselines.SghmcParams(settings.step_size, friction, settings.noise_friction),
            ),
            "sgnht": (
                baselines.sgnht(transformed),
                baselines.NoseHooverState(starts, vel, jnp.full(n_chains, friction)),
                baselines.NoseHooverParams(settings.step_size, added),
            ),
        }
        out[f"{name}_slope"] = np.array(float(np.linalg.norm(fit[1:])))
        out[f"{name}_ref_skew"] = np.array(ref_skew)
        out[f"{name}_step_size"] = np.array(settings.step_size)
        out[f"{name}_noise_friction"] = np.array(settings.noise_friction)
        for s_idx, (sname, (kern, st0, par)) in enumerate(samplers.items()):
            _, tr = chains.run_chains(
                kern,
                st0,
                par,
                chains.batch_indices(transformed, batch_size),
                keys[2 + s_idx],
                n_steps,
                observe=obs,
                thin=thin,
                block_length=min(1000, n_steps),
            )
            kept = np.asarray(tr.draws[:, tr.draws.shape[1] // 5 :], np.float64)
            sk, sk_e = skewness(kept)
            out[f"{name}_{sname}_skew"] = np.array(sk)
            out[f"{name}_{sname}_skew_error"] = np.array(sk_e)
            print(
                f"real_skew {name} {sname}: skew={sk:.4f}({sk_e:.4f}) ref={ref_skew:.4f} slope={np.linalg.norm(fit[1:]):.3f}",
                flush=True,
            )
    return out


def main() -> None:
    """Make one part of the runs and store it with its settings."""
    ratios = np.geomspace(0.1, 10.0, 9)
    parts = {
        "level": lambda: level(ratios, seed=8000),
        "position": lambda: position((0.0, 0.1, 0.2, 0.3, 0.4, 0.5), seed=8100),
        "steep": lambda: position((0.6, 0.8, 1.0, 1.2), seed=8110),
        "reference": reference,
        "slopes": real_slopes,
        "real_skew": real_skew,
    }
    part = sys.argv[1]
    begin = time.perf_counter()
    found = parts[part]()
    seconds = time.perf_counter() - begin
    np.savez(
        DATA / f"robust_{part}.npz",
        **found,
        package=PACKAGE,
        wall_seconds=seconds,
    )
    print(f"{part}: {seconds:.0f} s")


if __name__ == "__main__":
    main()
