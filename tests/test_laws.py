# SPDX-License-Identifier: MIT
import itertools
import math

import numpy as np
import pytest
from scipy import integrate
from scipy import linalg
from scipy import optimize
from scipy import stats

from rtsampler import laws


def drift(time):
    return np.array([[1.0, time], [0.0, 1.0]])


def kick(step_size, precision=1.0):
    return np.array([[1.0, 0.0], [-precision * step_size, 1.0]])


def step_matrix(step_size, precision=1.0):
    """One step (half drift, kick, half drift) for a pair (x, v)."""
    half = drift(step_size / 2)
    return half @ kick(step_size, precision) @ half


def stationary(matrix, noise):
    """Covariance S with S = M S M' + Q."""
    return linalg.solve_discrete_lyapunov(matrix, noise)


@pytest.mark.parametrize(
    ("step_size", "n_steps", "expected"),
    [(0.3, 5, 5.1584309885e-4), (0.1, 16, 6.2600946775e-06)],
)
def test_energy_variance_equals_the_printed_values(
    step_size, n_steps, expected
):
    assert laws.energy_variance(step_size, n_steps) == pytest.approx(
        expected, abs=1e-14
    )


@pytest.mark.parametrize("step_size", [0.05, 0.4, 1.1, 1.9])
@pytest.mark.parametrize("n_steps", [1, 2, 7])
def test_energy_variance_equals_the_trace_formula(step_size, n_steps):
    matrix = np.linalg.matrix_power(step_matrix(step_size), n_steps)
    change = matrix.T @ matrix - np.eye(2)
    expected = np.trace(change @ change) / 2
    assert laws.energy_variance(step_size, n_steps) == pytest.approx(
        expected, rel=1e-11
    )


def test_energy_profile_of_hmc_is_the_limit_for_small_steps():
    for n_steps in (400, 900, 2_000):
        step_size = 1e-3
        ratio = laws.energy_variance(step_size, n_steps) / step_size**4
        angle = n_steps * step_size
        limit = laws.energy_profile(angle, "hamiltonian")
        assert abs(ratio - limit) <= (1 + angle) / 16 * step_size**2


@pytest.mark.parametrize("n_steps", [40, 79, 150])
def test_energy_profile_of_the_ray_tracer_matches_exact_trajectories(n_steps):
    # The trajectory stays in the plane of x and u, so |x|^2 and x . u suffice.
    dim, step_size, n_draws = 10_000, 0.02, 100_000
    rng = np.random.default_rng(1)
    along = rng.standard_normal(n_draws)
    square = along**2 + rng.chisquare(dim - 1, n_draws)
    cosine = rng.standard_normal(n_draws)
    cosine /= np.sqrt(cosine**2 + rng.chisquare(dim - 1, n_draws))
    start, product = square, np.sqrt(square) * cosine
    arc = step_size * math.sqrt(dim)
    log_jacobian = np.zeros(n_draws)
    for _ in range(n_steps):
        square = square + arc * product + arc**2 / 4
        product = product + arc / 2
        radius = np.sqrt(square)
        rapidity = arc / (dim - 1) * radius
        cosh, sinh = np.cosh(rapidity), np.sinh(rapidity)
        toward = -product / radius
        normalizer = cosh + toward * sinh
        product = -radius * (sinh + toward * cosh) / normalizer
        log_jacobian += np.log(normalizer)
        square = square + arc * product + arc**2 / 4
        product = product + arc / 2
    energy_error = (square - start) / 2 + (dim - 1) * log_jacobian
    ratio = energy_error.var() / (dim * step_size**4)
    limit = laws.energy_profile(n_steps * step_size)
    assert abs(ratio / limit - 1) < 4 * math.sqrt(2 / n_draws) + 2 / dim**0.5


@pytest.mark.parametrize("variance", [1e-4, 0.5, 2.0, 9.0])
def test_acceptance_rate_equals_the_mean_over_a_normal_energy_error(variance):
    law = stats.norm(variance / 2, math.sqrt(variance))
    tail = integrate.quad(
        lambda error: math.exp(-error) * law.pdf(error),
        0,
        variance / 2 + 12 * math.sqrt(variance),
        epsabs=1e-13,
    )[0]
    assert laws.acceptance_rate(variance) == pytest.approx(
        law.cdf(0) + tail, abs=1e-10
    )


@pytest.mark.parametrize("mean_steps", [1, 4, 25])
@pytest.mark.parametrize("phase", [0.03, 0.7, 3.0])
def test_jittered_correlation_equals_the_mean_of_cosines(mean_steps, phase):
    lengths = np.arange(1, 2 * mean_steps + 1)
    assert laws.jittered_correlation(mean_steps, phase) == pytest.approx(
        np.cos(lengths * phase).mean(), abs=1e-14
    )


def test_ray_variance_without_noise_equals_the_printed_value_and_series():
    assert laws.ray_variance(0.5) == pytest.approx(0.958684705704744, abs=1e-13)
    for step_size in (0.05, 0.1, 0.2):
        square = step_size**2
        series = 1 - square / 6 + square**2 / 180 + square**3 / 3780
        assert abs(laws.ray_variance(step_size) - series) < square**4


@pytest.mark.parametrize("step_size", [0.1, 0.4, 0.9])
@pytest.mark.parametrize("noise_variance", [0.5, 5.0, 60.0])
def test_ray_variance_is_the_fixed_point_of_the_limit_map(
    step_size, noise_variance
):
    # State: r = |x|^2 / D and j = x . v / D for a velocity with |v|^2 = D.
    square, product = 1.3, 0.2
    for _ in range(40_000):
        square += step_size * product + step_size**2 / 4
        product += step_size / 2
        size = math.sqrt(square + noise_variance)
        toward = -product / size
        cosh = math.cosh(step_size * size)
        sinh = math.sinh(step_size * size)
        gain = (sinh + toward * (cosh - 1)) / size
        product = (product - gain * square) / (cosh + toward * sinh)
        square += step_size * product + step_size**2 / 4
        product += step_size / 2
    assert abs(product) < 1e-12
    assert laws.ray_variance(step_size, noise_variance) == pytest.approx(
        square, abs=1e-12
    )


def test_noise_excess_is_the_leading_term_of_the_ray_variance():
    step_size, noise_variance = 1e-3, 2_000.0
    excess = laws.ray_variance(step_size, noise_variance)
    excess -= laws.ray_variance(step_size)
    leading = laws.noise_excess(step_size, noise_variance, 10**9)
    assert excess == pytest.approx(leading, rel=2e-3)
    ratio = laws.noise_excess(0.1, 3.0, 5) / laws.noise_excess(0.1, 3.0, 10**9)
    assert ratio == pytest.approx(5 / 4)


@pytest.mark.parametrize("step_size", [0.02, 0.5, 1.3])
@pytest.mark.parametrize("n_steps", [1, 3, 11])
@pytest.mark.parametrize("noise_variance", [0.0, 7.0])
def test_hmc_variance_solves_the_lyapunov_equation(
    step_size, n_steps, noise_variance
):
    matrix = np.linalg.matrix_power(step_matrix(step_size), n_steps)
    noise = np.zeros((2, 2))
    for remaining in range(n_steps):
        response = np.linalg.matrix_power(step_matrix(step_size), remaining)
        response = response @ drift(step_size / 2) @ [0.0, step_size]
        noise += noise_variance * np.outer(response, response)
    # A full refresh forgets v, so only the first column of the map acts on x.
    refreshed = np.array([[matrix[0, 0], 0.0], [0.0, 0.0]])
    added = np.diag([matrix[0, 1] ** 2 + noise[0, 0], 1.0])
    expected = stationary(refreshed, added)[0, 0]
    assert laws.hmc_variance(
        step_size, n_steps, noise_variance
    ) == pytest.approx(expected, rel=1e-11)


def test_hmc_heating_is_the_limit_for_small_steps():
    assert laws.hmc_heating(math.pi / 2) == pytest.approx(math.pi / 4)
    step_size = 1e-4
    for angle in (0.5, 1.2, 2.5):
        n_steps = round(angle / step_size)
        change = laws.hmc_variance(step_size, n_steps, 3.0)
        change -= laws.hmc_variance(step_size, n_steps)
        assert change / (3 * step_size) == pytest.approx(
            laws.hmc_heating(angle), rel=1e-6
        )


@pytest.mark.parametrize("step_size", [0.05, 0.8, 1.7])
def test_sgld_variance_solves_the_lyapunov_equation(step_size):
    noise_variance = 11.0
    decay = 1 - step_size**2 / 2
    added = step_size**4 * noise_variance / 4 + step_size**2
    assert laws.sgld_variance(step_size, noise_variance) == pytest.approx(
        added / (1 - decay**2), rel=1e-11
    )


def sghmc_matrix(step_size, friction):
    half = drift(step_size / 2)
    damping = np.diag([1.0, 1 - friction * step_size])
    return half @ kick(step_size) @ damping @ half


@pytest.mark.parametrize(
    ("step_size", "friction"), [(0.05, 1.0), (0.4, 0.3), (0.9, 1.6)]
)
def test_sghmc_variance_solves_the_lyapunov_equation(step_size, friction):
    noise_variance, added_noise = 6.0, 0.13
    total = noise_variance * step_size**2 + added_noise
    response = drift(step_size / 2) @ [0.0, 1.0]
    expected = stationary(
        sghmc_matrix(step_size, friction),
        total * np.outer(response, response),
    )
    assert laws.sghmc_variance(
        step_size, friction, noise_variance, added_noise
    ) == pytest.approx(expected[0, 0], rel=1e-11)


def test_sghmc_with_full_added_noise_is_heated_by_the_ratio_of_frictions():
    step_size, friction, noise_variance = 0.3, 0.8, 4.0
    ratio = noise_variance * step_size / 2 / friction
    assert laws.sghmc_variance(
        step_size, friction, noise_variance, 2 * friction * step_size
    ) == pytest.approx(1 + ratio, abs=1e-12)


def test_sghmc_is_stable_exactly_where_the_law_exists():
    grid = itertools.product(np.linspace(0.05, 2.2, 23), (0.1, 0.7, 2.0, 9.0))
    n_unstable = 0
    for step_size, friction in grid:
        radius = abs(np.linalg.eigvals(sghmc_matrix(step_size, friction))).max()
        if radius < 1:
            assert laws.sghmc_variance(step_size, friction, 1.0, 0.0) > 0
        else:
            n_unstable += 1
            with pytest.raises(ValueError, match=r"step_size.*friction"):
                laws.sghmc_variance(step_size, friction, 1.0, 0.0)
    assert 20 < n_unstable < 80


def frozen_thermostat(friction, step_size, noise_variance, diffusion):
    """Variance of x before a kick, and the mean of v^2 around the friction."""
    decay = math.exp(-friction * step_size)
    added = np.diag([0.0, diffusion * (1 - decay**2) / friction])
    noise = np.diag([0.0, noise_variance * step_size**2])
    half = drift(step_size / 2)
    rest = half @ np.diag([1.0, decay]) @ half
    before = stationary(
        rest @ kick(step_size),
        rest @ noise @ rest.T + half @ added @ half.T,
    )
    after = kick(step_size) @ before @ kick(step_size).T + noise
    return before[0, 0], (after[1, 1] + before[1, 1]) / 2


@pytest.mark.parametrize("step_size", [0.05, 0.2, 0.7])
@pytest.mark.parametrize("noise_variance", [0.0, 1.0, 3.0])
def test_sgnht_variance_solves_the_equations_of_the_chain(
    step_size, noise_variance
):
    diffusion = 0.8
    friction = optimize.brentq(
        lambda value: (
            frozen_thermostat(value, step_size, noise_variance, diffusion)[1]
            - 1
        ),
        0.7,
        60.0,
        xtol=1e-14,
    )
    expected, _ = frozen_thermostat(
        friction, step_size, noise_variance, diffusion
    )
    assert laws.sgnht_variance(
        step_size, noise_variance, diffusion
    ) == pytest.approx(expected, rel=1e-11)


def test_sgnht_variance_equals_its_reference_value():
    assert laws.sgnht_variance(0.2, 1.0, 1.0) - 1 == pytest.approx(
        -0.0011092880763, abs=1e-12
    )


def test_sgnht_variance_raises_if_no_friction_balances_the_noise():
    """At h = 0.7 the limit of the noise variance is 3.58."""
    assert laws.sgnht_variance(0.7, 3.5, 1.0) < 1
    with pytest.raises(ValueError, match=r"noise_variance=3\.6"):
        laws.sgnht_variance(0.7, 3.6, 1.0)


@pytest.mark.parametrize("friction", [0.1, 0.7, 5.0])
def test_thermostat_variance_solves_the_lyapunov_equation(friction):
    precision, step_size = 2.0, 0.3
    decay = math.exp(-friction * step_size)
    expected = stationary(
        np.diag([1.0, decay]) @ step_matrix(step_size, precision),
        np.diag([0.0, 1 - decay**2]),
    )[0, 0]
    law = laws.thermostat_variance(precision, step_size)
    assert law == pytest.approx(expected, abs=1e-12)
    assert law == pytest.approx(0.4775, abs=1e-12)


def langevin(friction):
    return np.array([[0.0, 1.0], [-1.0, -friction]])


@pytest.mark.parametrize("noise_friction", [0.05, 0.5, 1.6])
@pytest.mark.parametrize("angle", [0.6, 1.5, 4.0])
def test_amplification_with_full_refreshes_solves_the_chain(
    noise_friction, angle
):
    generator = langevin(noise_friction)
    matrix = linalg.expm(angle * generator)
    share = 1.7
    # Covariance that the noise builds up between two refreshes.
    source = np.diag([0.0, 2 * noise_friction * share])
    end = linalg.solve_continuous_lyapunov(generator, -source)
    built_up = end - matrix @ end @ matrix.T
    variance = matrix[0, 1] ** 2 + built_up[0, 0]
    variance /= 1 - matrix[0, 0] ** 2
    factor = laws.amplification(noise_friction, angle=angle)
    assert 1 + (share - 1) * factor == pytest.approx(variance, rel=1e-12)


def test_temperature_solves_the_langevin_equation():
    share, noise_friction, refresh_friction = 3.0, 0.8, 0.5
    source = 2 * (noise_friction * share + refresh_friction)
    covariance = linalg.solve_continuous_lyapunov(
        langevin(noise_friction + refresh_friction), -np.diag([0.0, source])
    )
    law = laws.temperature(share, noise_friction, refresh_friction)
    np.testing.assert_allclose(covariance, law * np.eye(2), atol=1e-12)
    assert law == pytest.approx(29 / 13, abs=1e-12)


@pytest.mark.parametrize("friction", [0.3, 1.0, 2.0, 3.5])
def test_autocorrelation_times_equal_the_integrals(friction):
    def correlation(time):
        return linalg.expm(time * langevin(friction))[0, 0]

    first = 2 * integrate.quad(correlation, 0, 90, limit=400)[0]
    second = (
        2 * integrate.quad(lambda t: correlation(t) ** 2, 0, 90, limit=400)[0]
    )
    times = laws.autocorrelation_times(friction)
    assert times == pytest.approx((first, second), rel=1e-5)
    if friction == 2:
        assert times == (4, 2.5)


def test_refresh_angle_is_the_first_zero_of_the_correlation():
    assert laws.refresh_angle(0) == pytest.approx(math.pi / 2, abs=1e-15)
    for friction in (0.1, 0.638045048285237717, 1.0, 1.9):
        angle = laws.refresh_angle(friction)
        grid = np.linspace(0, 1, 60)[:-1] * angle
        before = [linalg.expm(t * langevin(friction))[0, 0] for t in grid]
        assert min(before) > 0
        end = linalg.expm(angle * langevin(friction))[0, 0]
        assert abs(end) < 1e-13


def mean_cosine(strength, dim):
    """Mean cosine of the angle between u and u + nu xi with a normal xi.

    It is E[a / (a^2 + nu^2 q)^(1/2)], where a = 1 + nu z has a standard normal
    z, and q has the chi-squared law with D - 1 degrees of freedom.
    """
    nodes, weights = np.polynomial.hermite_e.hermegauss(160)
    points, lengths = np.polynomial.legendre.leggauss(400)
    along = 1 + strength * nodes[:, None]
    across = strength**2 * stats.chi2.ppf((points + 1) / 2, dim - 1)
    cosines = along / np.sqrt(along**2 + across)
    return weights / weights.sum() @ cosines @ lengths / 2


@pytest.mark.parametrize("dim", [10, 30, 100, 1_000, 10_000])
@pytest.mark.parametrize("step_size", [1e-3, 1e-2, 0.05, 0.245])
def test_refresh_strength_supplies_the_friction_that_the_noise_lacks(
    dim, step_size
):
    for noise_friction in (0.64, 0.7, 0.8, 0.9, 0.99):
        strength = laws.refresh_strength(1 - noise_friction, step_size, dim)
        lost = (1 - mean_cosine(strength, dim)) / step_size
        assert abs(noise_friction + lost - 1) < 1 / dim + 1.5 * step_size


def test_crossover_equals_the_root_to_15_digits_and_makes_the_costs_equal():
    # Root of refresh_angle = 2, computed with 40 digits.
    assert laws.CROSSOVER == pytest.approx(0.638045048285237717, abs=2e-15)
    partial = laws.sampling_cost(laws.CROSSOVER, "partial")
    full = laws.sampling_cost(laws.CROSSOVER, "full")
    assert partial == pytest.approx(full, rel=1e-13)
    assert laws.sampling_cost(0.5, "full") < laws.sampling_cost(0.5, "partial")
    assert laws.sampling_cost(0.8, "full") > laws.sampling_cost(0.8, "partial")


@pytest.mark.parametrize("noise_friction", [0.2, 0.7, 1.0, 1.8])
def test_sampling_cost_equals_steps_per_effective_sample_times_the_batch(
    noise_friction,
):
    # One step of length h costs B gradients, and B / h = 1 / (2 gamma_n) in
    # units of the noise variance of one datum.
    per_time = 1 / (2 * noise_friction)
    slowest = max(laws.autocorrelation_times(noise_friction))
    assert laws.sampling_cost(noise_friction, "none") == pytest.approx(
        slowest * per_time
    )
    if noise_friction <= 1:
        slowest = max(laws.autocorrelation_times(1.0))
        assert laws.sampling_cost(noise_friction, "partial") == pytest.approx(
            slowest * per_time
        )
    angle = laws.refresh_angle(noise_friction)
    assert laws.sampling_cost(noise_friction, "full") == pytest.approx(
        angle * per_time
    )


@pytest.mark.parametrize(
    ("options", "low_factor", "high_factor"),
    [({}, 0.513, 1.468), ({"from_warm_up": False}, 0.707, 1.361)],
)
def test_cost_bounds_equal_the_formula_along_eigenvectors(
    options, low_factor, high_factor
):
    rng = np.random.default_rng(2)
    axes = linalg.qr(rng.standard_normal((4, 4)))[0]
    curvature = np.array([1.0, 3.0, 10.0, 40.0])
    noise = np.array([5.0, 90.0, 20.0, 300.0])
    step_size, friction, batch_size = 0.02, 0.7, 16
    level = 4 * 16 * math.tanh(0.007) / 0.02**2
    for index in range(4):
        low, high = laws.cost_bounds(
            -2 * axes[:, index],
            axes @ np.diag(curvature) @ axes.T,
            axes @ np.diag(noise) @ axes.T,
            step_size=step_size,
            friction=friction,
            batch_size=batch_size,
            **options,
        )
        unit = curvature[index]
        assert low == pytest.approx(
            (noise[index] + low_factor * level) / unit, rel=1e-10
        )
        assert high == pytest.approx(
            (high_factor * noise[index] + level) / unit, rel=1e-10
        )


def test_cost_bounds_contain_the_cost_in_the_langevin_limit():
    noise_variance, batch_size, step_size, friction = 5_000.0, 16, 1e-3, 0.7
    noise_friction = noise_variance * step_size / (2 * batch_size)
    exact = noise_variance * (noise_friction + friction) / noise_friction
    for from_warm_up in (True, False):
        low, high = laws.cost_bounds(
            [1.0, 0.0],
            np.eye(2),
            noise_variance * np.eye(2),
            step_size=step_size,
            friction=friction,
            batch_size=batch_size,
            from_warm_up=from_warm_up,
        )
        assert low < exact < high < 2 * exact


@pytest.mark.parametrize(
    ("call", "message"),
    [
        (lambda: laws.energy_variance(2.0, 3), "step_size=2.0"),
        (lambda: laws.energy_profile(1.0, "hmc"), "dynamics='hmc'"),
        (lambda: laws.ray_variance(math.nan), "step_size=nan"),
        (lambda: laws.ray_variance(0.1, -1.0), "noise_variance"),
        (lambda: laws.sghmc_variance(0.1, 0.0, 1.0, 1.0), "friction=0.0"),
        (lambda: laws.sgnht_variance(0.1, 1.0, 0.0), "diffusion=0.0"),
        (lambda: laws.thermostat_variance(5.0, 1.0), "precision=5.0"),
        (lambda: laws.amplification(0.0), "noise_friction=0.0"),
        (lambda: laws.amplification(0.5, 0.5, 1.0), "refresh_friction=0.5"),
        (lambda: laws.refresh_angle(2.0), "noise_friction=2.0"),
        (lambda: laws.sampling_cost(1.2, "partial"), "refresh='partial'"),
        (lambda: laws.sampling_cost(1.2, "half"), "refresh='half'"),
    ],
)
def test_wrong_arguments_raise_an_error_that_names_them(call, message):
    with pytest.raises(ValueError, match=message):
        call()
