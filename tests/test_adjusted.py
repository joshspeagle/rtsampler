# SPDX-License-Identifier: MIT
import functools
import math

import counted
import jax
import jax.numpy as jnp
import numpy as np
import pytest

from rtsampler import adjusted
from rtsampler import chains
from rtsampler import core
from rtsampler import diagnostics
from rtsampler import steps


def normal_loss(x):
    return x @ x / 2


def quartic_loss(x):
    return (x**2).sum() / 2 + (x**4).sum() / 4 + x[0] * x[1] / 2


def cliff_loss(x):
    return x @ x / 2 + jnp.where(x[0] > 1, 1e4, 0.0)


def exact_model(loss, dim, n_data=1):
    return core.Model(dim, n_data, loss, None)


# --- Kernels and lengths -----------------------------------------------------


def test_acceptance_of_mala_equals_the_ratio_of_its_densities():
    step_size = 0.9
    model = exact_model(quartic_loss, 3)
    kernel = adjusted.mala(model)
    score = jax.grad(lambda x: -quartic_loss(x))
    start = jnp.array([0.7, -0.4, 1.1])

    def log_density(end, begin):
        """Log density of the proposal, without its constant."""
        mean = begin + step_size**2 / 2 * score(begin)
        return -((end - mean) ** 2).sum() / (2 * step_size**2)

    @jax.jit
    @jax.vmap
    def move(key):
        state = steps.score_position(model, start)
        params = steps.TrajectoryParams(step_size)
        return kernel(state, params, None, key)[1]

    @jax.jit
    @jax.vmap
    def log_ratio(end):
        change = quartic_loss(start) - quartic_loss(end)
        return change + log_density(start, end) - log_density(end, start)

    info = move(jax.random.split(jax.random.key(0), 200))
    moved = (info.record != start).any(1)
    assert 50 < moved.sum() < 150
    ratios = log_ratio(info.record)[moved]
    np.testing.assert_allclose(ratios, -info.diagnostic[moved], atol=1e-12)
    assert abs(ratios).max() > 1


@pytest.mark.parametrize("dynamics", ["hamiltonian", "constant_speed"])
def test_mean_weight_of_trajectories_from_the_posterior_is_one(dynamics):
    model = exact_model(normal_loss, 10)
    kernel = steps.trajectory(model, dynamics=dynamics, scheme="kdk")

    @jax.jit
    @jax.vmap
    def weight(key):
        start_key, key = jax.random.split(key)
        start = jax.random.normal(start_key, (10,))
        state = steps.score_position(model, start)
        params = steps.TrajectoryParams(0.5)
        info = kernel(state, params, steps.TrajectoryInputs(3), key)[1]
        return jnp.exp(-info.diagnostic)

    weights = weight(jax.random.split(jax.random.key(1), 200_000))
    error = weights.std() / math.sqrt(weights.size)
    assert error < 0.01
    assert abs(weights.mean() - 1) < 4 * error


@pytest.mark.parametrize("mean_steps", [1, 1.3, 2.5, 7.9, 60.2])
def test_lengths_are_uniform_and_have_the_exact_mean(mean_steps):
    n = 1_000_000
    uniform = (jnp.arange(n) + 0.5) / n
    counts = np.asarray(adjusted._n_steps(uniform, mean_steps))
    largest = math.floor(2 * mean_steps - 1) + 1
    assert counts.mean() == pytest.approx(mean_steps, abs=(largest + 1) / n)
    shares = np.bincount(counts, minlength=largest + 1)[1:] / n
    assert len(shares) == largest
    np.testing.assert_allclose(shares[:-1], shares[0], atol=2 / n)
    assert shares[-1] <= shares[0] + 2 / n
    drawn = adjusted.uniform_lengths(mean_steps)(jax.random.key(2), 10_000)
    error = drawn.n_steps.std() / 100
    assert abs(drawn.n_steps.mean() - mean_steps) <= 4 * error


def report_errors(state, params, errors, key):
    """Stay in place, and report the inputs as energy errors."""
    return state, core.Info(state, 1, diagnostic=errors)


def test_acceptance_is_reported_also_for_failed_trajectories():
    errors = jnp.array([-2.0, 0.0, 1.0, jnp.inf, jnp.nan])
    kernel = adjusted.report_acceptance(report_errors)
    rates = kernel(0, None, errors, None)[1].diagnostic
    np.testing.assert_allclose(rates, [1, 1, math.exp(-1), 0, 0], rtol=1e-15)


def test_errors_above_1000_and_undefined_errors_count_as_failures():
    errors = jnp.array([-5e3, 1e3, 1001.0, jnp.inf, jnp.nan])
    kernel = adjusted._count_failures(report_errors)
    counts = jnp.zeros(5, int)
    for _ in range(2):
        counts = kernel((0, counts), None, errors, None)[0][1]
    np.testing.assert_array_equal(counts, [0, 0, 2, 2, 2])


def test_low_acceptance_in_one_chain_and_a_single_failure_are_found():
    result = adjusted.Result(
        name="",
        draws=(),
        cost=1,
        warm_up_cost=0,
        step_size=np.ones(2),
        mean_steps=1.0,
        acceptance=np.array([0.9, 0.7]),
        least_acceptance=0.7,
        n_failures=np.zeros(2, dtype=int),
        diverged=np.zeros(2, dtype=bool),
    )
    assert [finding.passed for finding in result.findings()] == [True, True]
    worse = result._replace(least_acceptance=0.71, n_failures=np.array([0, 1]))
    findings = worse.findings()
    assert [finding.passed for finding in findings] == [False, False]
    assert findings[0].value == "0.70 or more, allowed 0.71"
    assert findings[1].value == "1"


# --- MAMS --------------------------------------------------------------------


def accept_small_steps(state, params, inputs, key):
    """Stay in place, and report the acceptance probability exp(-h)."""
    return state, core.Info(state, 3, diagnostic=jnp.exp(-params.step_size))


def test_step_size_follows_the_published_recursion():
    # An acceptance that depends on the step alone removes all randomness.
    adapt = adjusted._dual_averaging(accept_small_steps, 40, 0.8)
    found, cost = adapt(jnp.zeros((2, 1)), 0.1, 1.0, jax.random.key(0))[1:]
    # Algorithm 5 of Hoffman and Gelman (2014).
    center, log_step, error, log_average = math.log(1.0), math.log(0.1), 0, 0
    for t in range(1, 41):
        shortfall = 0.8 - math.exp(-math.exp(log_step))
        error = (1 - 1 / (t + 10)) * error + shortfall / (t + 10)
        log_step = center - math.sqrt(t) / 0.05 * error
        log_average = t**-0.75 * log_step + (1 - t**-0.75) * log_average
    assert found == pytest.approx(math.exp(log_average), rel=1e-12)
    assert cost == 2 * 40 * 3


@pytest.mark.parametrize("correlation", [0.8, 0.5, -0.3])
def test_correlation_times_equal_those_of_an_autoregression(correlation):
    rng = np.random.default_rng(3)
    n_draws = 20_000
    noise = rng.standard_normal((4, n_draws, 5))
    draws = np.empty_like(noise)
    draws[:, 0] = noise[:, 0]
    spread = math.sqrt(1 - correlation**2)
    for t in range(1, n_draws):
        draws[:, t] = correlation * draws[:, t - 1] + spread * noise[:, t]
    expected = (1 + correlation) / (1 - correlation)
    times = adjusted._correlation_times(draws)
    # The variance of a sum of 2 m + 1 estimated correlations (Sokal, 1997),
    # with a window of m = 6 times the correlation time.
    error = math.sqrt(2 * (12 * max(expected, 1) + 1) / (4 * n_draws))
    np.testing.assert_allclose(times, expected, rtol=4 * error)


def test_correlation_times_of_alternating_draws_have_a_lower_limit():
    signs = np.where(np.arange(1000) % 2, 1.0, -1.0)[:, None]
    draws = signs + 0.01 * np.random.default_rng(4).standard_normal(
        (2, 1000, 3)
    )
    times = adjusted._correlation_times(draws)
    np.testing.assert_allclose(times, 1 / math.log10(2000))


@pytest.mark.parametrize("smallest_curvature", [1.0, 1 / 16])
def test_length_of_mams_follows_the_published_rule(smallest_curvature):
    curvatures = np.repeat([1.0, smallest_curvature], 25)
    loss = functools.partial(lambda w, x: (w * x**2).sum() / 2, curvatures)
    result = adjusted.sample_mams(
        exact_model(loss, 50),
        jax.random.key(5),
        n_steps=2000,
        phase_length=1000,
    )
    # On a normal target with the curvature w a trajectory of the length a
    # multiplies the mean of x by cos(a w^(1/2)), and a rejection keeps x.
    step_size = float(result.step_size[0])
    uniform = (np.arange(100_000) + 0.5) / 100_000
    lengths = step_size * np.asarray(adjusted._n_steps(uniform, 1 / step_size))
    angles = lengths[:, None] * np.sqrt([1.0, smallest_curvature])
    correlations = 0.9 * np.cos(angles).mean(0) + 0.1
    sizes = (1 - correlations) / (1 + correlations)
    expected = 0.3 / sizes.mean()
    assert result.mean_steps * step_size == pytest.approx(expected, rel=0.08)
    assert result.acceptance.mean() == pytest.approx(0.9, abs=0.03)


def test_mams_samples_a_posterior_with_unequal_scales():
    curvatures = jnp.geomspace(1 / 16, 1, 10)
    loss = functools.partial(lambda w, x: (w * x**2).sum() / 2, curvatures)
    result = adjusted.sample_mams(
        exact_model(loss, 10, n_data=7),
        jax.random.key(6),
        n_steps=6000,
        observe=lambda x: curvatures * x**2,
    )
    ratios = diagnostics.summary(result.draws)
    assert (abs(ratios.mean - 1) < 4 * ratios.error).all()
    assert ratios.error.max() < 0.04
    assert "All checks were passed" in str(result)


# --- NUTS and what both have in common ---------------------------------------


def test_nuts_samples_a_posterior_with_unequal_scales():
    curvatures = jnp.geomspace(1 / 16, 1, 10)
    loss = functools.partial(lambda w, x: (w * x**2).sum() / 2, curvatures)
    result = adjusted.sample_nuts(
        exact_model(loss, 10, n_data=7),
        jax.random.key(7),
        n_steps=3000,
        n_warm_up=400,
        observe=lambda x: curvatures * x**2,
    )
    ratios = diagnostics.summary(result.draws)
    assert (abs(ratios.mean - 1) < 4 * ratios.error).all()
    assert ratios.error.max() < 0.05
    assert len(set(result.step_size)) == 4
    assert "All checks were passed" in str(result)


@pytest.mark.parametrize(
    "sample",
    [
        functools.partial(adjusted.sample_nuts, n_warm_up=60),
        functools.partial(adjusted.sample_mams, phase_length=50),
    ],
)
def test_cost_and_failures_equal_what_the_loss_sees(sample):
    # The cliff makes trajectories fail, which must be reported.
    model, count = counted.count_gradients(exact_model(cliff_loss, 3, n_data=7))
    result = sample(
        model, jax.random.key(8), n_steps=200, n_chains=1, start=jnp.zeros(3)
    )
    assert result.cost == count[0]
    after = result.cost - result.warm_up_cost
    assert result.mean_steps == pytest.approx(after / (7 * 200))
    assert 0 < after < result.cost
    assert result.n_failures.min() > 0
    assert result.draws[..., 0].max() <= 1
    text = str(result)
    assert f"failed paths    {result.n_failures.sum()} " in text
    assert "Do not trust these draws yet" in text


@pytest.mark.parametrize("sample", [adjusted.sample_nuts, adjusted.sample_mams])
def test_wrong_arguments_raise_an_error_that_names_them(sample):
    model = exact_model(normal_loss, 3)
    key = jax.random.key(10)
    with pytest.raises(ValueError, match="thin=3"):
        sample(model, key, n_steps=10, thin=3)
    with pytest.raises(ValueError, match=r"target_acceptance=1\.5"):
        sample(model, key, n_steps=10, target_acceptance=1.5)
    with pytest.raises(ValueError, match="n_chains=0"):
        sample(model, key, n_steps=10, n_chains=0)
    with jax.enable_x64(False), pytest.raises(RuntimeError, match="64-bit"):
        sample(model, jax.random.key(0), n_steps=10)
    with pytest.raises(ValueError, match=r"mean_steps=0\.5"):
        adjusted.uniform_lengths(0.5)


def test_short_warm_ups_raise_an_error():
    model = exact_model(normal_loss, 3)
    key = jax.random.key(11)
    with pytest.raises(ValueError, match="n_warm_up=5"):
        adjusted.sample_nuts(model, key, n_steps=10, n_warm_up=5)
    with pytest.raises(ValueError, match="phase_length=5"):
        adjusted.sample_mams(model, key, n_steps=10, phase_length=5)


def test_kernels_run_with_the_common_driver():
    model = exact_model(normal_loss, 5)
    start = jax.random.normal(jax.random.key(12), (4, 5))
    states = jax.vmap(functools.partial(steps.score_position, model))(start)
    _, trace = chains.run_chains(
        adjusted.report_acceptance(adjusted.hmc(model)),
        states,
        steps.TrajectoryParams(0.6),
        adjusted.uniform_lengths(3),
        jax.random.key(13),
        10_000,
        observe=lambda x: x**2,
    )
    ratios = diagnostics.summary(trace.draws)
    assert (abs(ratios.mean - 1) < 4 * ratios.error).all()
    assert 0.9 < trace.diagnostic.mean() < 1
    assert trace.cost == pytest.approx(3 * 40_000, rel=0.02)
