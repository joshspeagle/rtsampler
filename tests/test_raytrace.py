# SPDX-License-Identifier: MIT
import math

import counted
import jax
import jax.numpy as jnp
import numpy as np
import pytest

from rtsampler import core
from rtsampler import diagnostics
from rtsampler import directional
from rtsampler import laws
from rtsampler import raytrace
from rtsampler import steps
from rtsampler import whitening
from rtsampler.models import gaussian
from rtsampler.models import hierarchical
from rtsampler.models import regression


def exact_model(curvatures, n_data=1):
    """Normal posterior with exact scores from every datum."""
    curvatures = jnp.asarray(curvatures)

    def datum_loss(x, _):
        return (curvatures * x**2).sum() / (2 * n_data)

    return core.from_losses(curvatures.size, n_data, datum_loss)


def small_regression(n_data, dim):
    rng = np.random.default_rng(4)
    features = rng.standard_normal((n_data, dim))
    responses = features @ rng.standard_normal(dim)
    return features, responses + rng.standard_normal(n_data)


def by_hand(model, settings, batch_size, n_chains, start=None):
    """Build a warm-up result in the original coordinates."""
    if start is None:
        start = jax.random.normal(jax.random.key(9), (n_chains, model.dim))
    return raytrace.WarmUp(
        model=model,
        coordinates=whitening.Coordinates(
            jnp.zeros(model.dim), jnp.ones(model.dim)
        ),
        starts=start,
        settings=settings,
        pilot=None,
        batch_size=batch_size,
        cost=0,
        obstacle="",
    )


# --- Step size and refresh ---------------------------------------------------


@pytest.mark.parametrize(
    ("noise_variance", "batch_size", "curvature", "step_size", "friction"),
    [
        # 2 B / s is the smallest limit, so the noise is all the friction.
        (1000, 20, 1, 0.04, 1.0),
        (1000, 30, 1, 0.06, 1.0),
        (1000, 20, 24, 0.04, 1.0),
        # (12 epsilon B / s)^(1/2) is the smallest limit.
        (1000, 50, 1, 0.006**0.5, 10 * 0.006**0.5),
        (1000, 100, 1, 0.012**0.5, 5 * 0.012**0.5),
        # 2 epsilon_0^(1/2) / omega is the smallest limit.
        (1000, 1000, 1, 0.2, 0.1),
        (1000, 100, 4, 0.1, 0.5),
        (1000, 20, 100, 0.02, 0.5),
        (0, 2, 1, 0.2, 0.0),
        (0, 2, 512, 0.2 / 512**0.5, 0.0),
    ],
)
def test_settings_follow_the_step_rule_at_budgets_of_one_percent(
    noise_variance, batch_size, curvature, step_size, friction
):
    """The step obeys three limits, and refreshes fill the friction up to 1.

    Version 0.2.0 had the third limit (6 epsilon_0)^(1/2), which is wrong if a
    direction is narrow. Below a noise friction of 0.638 it recommended full
    refreshes after a fixed time. A narrow direction can then be back at plus or
    minus its start at every refresh.
    """
    found = raytrace.choose_settings(
        noise_variance,
        dim=8,
        batch_size=batch_size,
        largest_curvature=curvature,
    )
    assert found.refresh == ("none" if friction == 1 else "partial")
    assert found.n_steps == 1
    assert found.largest_curvature == curvature
    ratio = noise_variance / batch_size
    strength = math.sqrt(2 * (1 - friction) * step_size / 8)
    shift = 8 / 7 * ratio * step_size**2 / 12
    numbers = found[:2] + (found.strength, found.shift)
    expected = (step_size, friction, strength, shift)
    np.testing.assert_allclose(numbers, expected, rtol=1e-13)


@pytest.mark.parametrize("batch_size", [20, 50, 100, 1000])
def test_guard_allows_what_changes_a_variance_by_the_budget(batch_size):
    """An anisotropy a changes a variance by gamma_n a, if the friction is 1.

    In version 0.2.0 full refreshes had a formula of their own. The warm-up does
    not choose them any more.
    """
    found = raytrace.choose_settings(1000, dim=8, batch_size=batch_size)
    excess = raytrace._allowed_excess(found, 0.01, 0.0)
    assert excess == pytest.approx(0.01 / found.noise_friction, rel=1e-13)
    # An excess a in a covariance appears as (1 + a) (1 + c / a) - 1.
    diluted = raytrace._allowed_excess(found, 0.01, 1e-4)
    spike = (1 + excess) * (1 + 1e-4 / excess) - 1
    assert diluted == pytest.approx(spike, rel=1e-12)


# --- Pilot run and guard -----------------------------------------------------


@pytest.mark.parametrize("noise_budget", [0.01, 0.1])
def test_guard_accepts_noise_with_the_same_covariance_everywhere(noise_budget):
    # Whitening makes such noise exactly isotropic with the variance N. With
    # the larger budget the pilot run uses a sample instead of all data.
    variances = 1000 * np.linspace(0.5, 1.5, 20)
    errors = gaussian.score_errors(jax.random.key(0), 1000, variances)
    model = gaussian.gaussian(np.ones(20), errors)
    found = raytrace.warm_up(
        model, jax.random.key(1), batch_size=10, noise_budget=noise_budget
    )
    pilot = found.pilot
    assert not found.obstacle
    assert pilot.is_exact == (noise_budget == 0.01)
    if pilot.is_exact:
        assert pilot.noise_variance == pytest.approx(1000, rel=1e-10)
        assert pilot.largest_excess < 1e-9
        assert pilot.allowed_excess == pytest.approx(0.01)
        # The search starts at the mode. J needs one more pass, and a product
        # with the Hessian two.
        n_products, rest = divmod(found.cost - 552 * 1000, 2 * 1000)
        assert rest == 0
        assert 1 < n_products <= 20
    # The variances of the noise become 1000, those of the posterior shrink by
    # the same factors.
    curvature = found.settings.largest_curvature
    assert curvature == pytest.approx(1000 / variances.min(), rel=1e-3)
    assert found.starts.shape == (4, 20)


def test_noise_that_depends_on_the_direction_switches_the_sampler():
    features, responses = small_regression(24, 8)
    model = regression.linear(features, responses)
    result = raytrace.sample(
        model, jax.random.key(2), n_steps=10_000, batch_size=2
    )
    assert isinstance(result, directional.Result)
    assert result.warm_up.batch_size == 4
    text = str(result)
    assert "not used, because the noise is not isotropic" in text
    # The cost of the warm-up contains both of them. The first one has 550
    # passes for the pilot run and one for J, some for the search of the mode,
    # and two for each of at most eight products with the Hessian. The second
    # one starts at positions of the pilot run, without a descent.
    assert result.cost == result.warm_up.cost + 4 * 4 * 10_000
    first_cost = result.warm_up.cost - (4 * 4 * 6 * 1000 + 60 * 24)
    n_passes, rest = divmod(first_cost, 24)
    assert rest == 0
    assert 551 < n_passes < 600 + 2 * 8

    # The draws belong to the original coordinates.
    mean, covariance = regression.linear_posterior(features, responses)
    root = np.linalg.inv(np.linalg.cholesky(covariance)).T
    check = diagnostics.summary(((result.draws - mean) @ root) ** 2)
    assert (check.mean > 0.716 - 4 * check.error).all()
    assert (check.mean < 1.267 + 4 * check.error).all()


def test_chains_start_at_positions_spread_over_the_pilot_run():
    model = regression.linear(*small_regression(40, 3))
    settings = raytrace.choose_settings(40, dim=3, batch_size=2)
    starts = {}
    for n_chains in (4, 50):
        found = by_hand(model, settings, 2, n_chains, jnp.zeros((n_chains, 3)))
        found = raytrace._with_pilot(found, jax.random.key(4), 0.5, 0.01)
        starts[n_chains] = found.starts
    # The pilot run keeps 50 positions.
    np.testing.assert_array_equal(
        starts[4], starts[50][np.array([0, 16, 33, 49])]
    )


def test_fewer_data_than_parameters_are_an_obstacle():
    model = regression.linear(*small_regression(6, 8))
    found = raytrace.warm_up(model, jax.random.key(3), batch_size=4)
    assert found.obstacle == (
        "the gradients of the 6 data do not span all 8 directions"
    )
    assert found.model is model
    assert found.cost == 0
    assert found.starts.shape == (4, 8)


def unused_feature():
    features, responses = small_regression(200, 4)
    return regression.linear(features * [1, 0, 1, 1], responses)


def two_levels():
    """A shift of the population mean against all effects changes no label."""
    rng = np.random.default_rng(1)
    features = np.column_stack([np.ones(100), rng.standard_normal(100)])
    labels = rng.random(100) < 0.7
    return hierarchical.logistic(features, np.arange(100) % 4, labels)


@pytest.mark.parametrize("build", [unused_feature, two_levels])
def test_without_new_coordinates_the_run_is_that_of_the_thermostat(build):
    """The chains descend to the bulk, as in a direct call.

    Version 0.2.0 passed draws from the prior as `start`, which switched the
    descent off.
    """
    model, key = build(), jax.random.key(3)
    options = {"n_steps": 200, "n_chains": 2}
    result = raytrace.sample(model, key, batch_size=2, **options)
    assert "do not span all" in result.note
    direct = directional.sample(
        model, jax.random.split(key)[1], batch_size=4, **options
    )
    np.testing.assert_array_equal(result.draws, direct.draws)
    loss = jax.vmap(model.loss)
    np.testing.assert_array_equal(
        loss(result.states.position), loss(direct.states.position)
    )
    # The search for the mode is the only difference in the costs.
    search = result.warm_up.cost - direct.warm_up.cost
    assert search >= 0
    assert result.cost - direct.cost == search
    # The advice to repeat the run with half the step works here too.
    again = directional.run(
        model, key, result.warm_up, n_steps=200, step_factor=0.5
    )
    assert np.isfinite(again.draws).all()
    found, used = result.warm_up.params, again.warm_up.params
    assert used.step_size == found.step_size / 2


# --- Runs with batches -------------------------------------------------------


def test_variances_are_right_if_the_prior_determines_a_direction():
    """One feature has values that are 1,000 times smaller than the others.

    In the new coordinates its direction has the variance 1/512. Version 0.2.0
    assumed standard deviations of 1. Its step was unstable there, the variances
    were wrong by factors of 0.3 and 2.4, and all checks were passed.
    """
    rng = np.random.default_rng(0)
    features = rng.normal(size=(2000, 5)) * [1, 1, 1, 1, 0.001]
    responses = features @ [1, -1, 0.5, 0, 0.2] + rng.normal(size=2000)
    mean, covariance = regression.linear_posterior(features, responses)
    result = raytrace.sample(
        regression.linear(features, responses),
        jax.random.key(1),
        n_steps=80_000,
        batch_size=200,
        thin=4,
    )
    text = str(result)
    assert "All checks were passed" in text
    assert "at most 1.00% from the step size" in text
    omega = math.sqrt(result.warm_up.settings.largest_curvature)
    assert omega**2 == pytest.approx(512, rel=0.01)
    assert result.warm_up.settings.step_size == pytest.approx(0.2 / omega)

    scaled = (result.draws - mean) / np.sqrt(np.diag(covariance))
    ratio = diagnostics.summary(scaled**2)
    assert (ratio.error < 0.05).all()
    # The noise and the step size may change a variance by 1% each.
    assert (abs(ratio.mean - 1) < 0.02 + 4 * ratio.error).all()


def test_starts_are_near_the_mode_along_a_narrow_direction():
    """A draw from N(0, I) would be about 1,000 standard deviations away."""
    features, responses = small_regression(500, 4)
    model = regression.linear(features * [1, 1, 1, 1e-4], responses)
    options = {"batch_size": 2, "n_chains": 200, "pilot": False}
    found = raytrace.warm_up(model, jax.random.key(4), **options)
    omega = math.sqrt(found.settings.largest_curvature)
    assert omega > 100
    assert found.starts.std() * omega == pytest.approx(4, rel=0.1)
    hessian = jax.hessian(found.model.loss)(jnp.zeros(4))
    squares = jnp.einsum("ci,ij,cj->c", found.starts, hessian, found.starts)
    assert jnp.sqrt(squares).max() < 4 * 5


def test_full_refreshes_record_the_ends_of_the_trajectories():
    # Without noise a trajectory from the mode is a straight line.
    model = exact_model(np.ones(6))
    settings = raytrace.Settings(0.1, 0.0, "full", 0.0, 7, 0.0)
    found = by_hand(model, settings, 2, 3, start=jnp.zeros((3, 6)))
    result = raytrace.run(jax.random.key(4), found, n_steps=30, thin=3)
    assert result.draws.shape == (3, 5, 6)
    assert result.cost == 3 * 5 * 7 * 2
    first, second = result.draws[:, 0], result.draws[:, 1]
    lengths = np.linalg.norm(first, axis=1)
    np.testing.assert_allclose(lengths, 0.7 * math.sqrt(6), rtol=1e-12)
    # The next one starts there, in a new direction.
    cosines = (first * (second - first)).sum(1) / lengths**2
    assert (abs(cosines) < 0.99).all()


def report_the_index(state, params, indices, key):
    """Stay in place, and use the first index as the thermometer."""
    heat = jnp.where(indices[0] > 0, 1.0 * indices[0], jnp.nan)
    return state, core.Info(state.position, 5, heat)


def test_full_refreshes_add_the_costs_and_average_the_thermometer():
    kernel = raytrace._refreshed(report_the_index)
    state = steps.RayState(jnp.zeros(3), jnp.array([1.0, 0.0, 0.0]))
    batches = jnp.array([[1], [0], [2], [6]])
    info = kernel(state, None, batches, jax.random.key(5))[1]
    assert info.cost == 4 * 5
    assert info.thermometer == (1 + 2 + 6) / 3


def test_partial_refreshes_turn_the_direction_in_every_step():
    # On a flat loss only the refreshes turn the path.
    settings = raytrace.Settings(0.1, 0.0, "partial", 0.1, 1, 0.0)
    model = exact_model(np.full(100, 1e-12))
    found = by_hand(model, settings, 2, 3)
    result = raytrace.run(jax.random.key(6), found, n_steps=400)
    moves = np.diff(result.draws, axis=1)
    moves /= np.linalg.norm(moves, axis=2, keepdims=True)
    cosines = (moves[:, 1:] * moves[:, :-1]).sum(2)
    expected = 1 / math.sqrt(1 + 0.1**2 * 99)
    assert cosines.mean() == pytest.approx(expected, abs=0.01)


@pytest.fixture(scope="module")
def tall():
    """A regression with 400 data and 5 parameters, and its warm-up."""
    features, responses = small_regression(400, 5)
    features = features * [1, 2, 0.5, 1, 3]
    model = regression.linear(features, responses)
    found = raytrace.warm_up(
        model,
        jax.random.key(5),
        batch_size=40,
        n_chains=8,
        noise_budget=0.1,
        step_budget=0.1,
    )
    mean, covariance = regression.linear_posterior(features, responses)
    return found, mean, np.linalg.inv(np.linalg.cholesky(covariance)).T


@pytest.mark.parametrize(
    ("batch_size", "refresh"),
    [(40, "none"), (200, "partial"), (400, "partial"), (400, "full")],
)
def test_bias_stays_within_the_budgets(tall, batch_size, refresh):
    """The full refreshes are those that version 0.2.0 chose for this batch.

    They are right here, because the standard deviations are similar. Now
    `choose_settings` recommends partial refreshes for every noise friction.
    """
    found, mean, root = tall
    settings = raytrace.choose_settings(
        found.pilot.noise_variance,
        dim=5,
        batch_size=batch_size,
        noise_budget=0.1,
        step_budget=0.1,
        largest_curvature=found.settings.largest_curvature,
    )
    if refresh == "full":
        step_size = math.sqrt(6 * 0.1)
        friction = found.pilot.noise_variance / batch_size * step_size / 2
        n_steps = round(laws.refresh_angle(friction) / step_size)
        settings = raytrace.Settings(
            step_size, friction, "full", 0.0, n_steps, shift=0.0
        )
    assert settings.refresh == refresh
    assert not found.obstacle
    found = found._replace(settings=settings, batch_size=batch_size)
    result = raytrace.run(jax.random.key(batch_size), found, n_steps=20_000)
    scaled = (result.draws - mean) @ root
    pooled = np.stack([(scaled**2).mean(2), scaled.mean(2)], axis=2)
    check = diagnostics.summary(pooled)
    assert check.error[0] < 0.01
    assert check.mean[0] < 1 + 5 / 4 * 0.1 + 4 * check.error[0]
    assert check.mean[0] > 1 - 0.1 - 4 * check.error[0]
    assert abs(check.mean[1]) < 0.05
    assert "All checks were passed" in str(result)


def test_cost_equals_the_gradients_that_the_model_evaluates():
    model, count = counted.count_gradients(
        regression.linear(*small_regression(60, 3))
    )
    options = {"noise_budget": 0.5, "n_chains": 3}
    found = raytrace.warm_up(model, jax.random.key(6), batch_size=2, **options)
    assert found.cost == count[0]
    assert not found.obstacle
    assert found.settings.n_steps == 1
    # Full refreshes round the number of steps up to whole trajectories.
    settings = raytrace.Settings(0.2, 0.0, "full", 0.0, 6, 0.0)
    refreshed = found._replace(settings=settings)
    for part, n_steps in ((found, 20), (refreshed, 24)):
        before = count[0]
        result = raytrace.run(jax.random.key(7), part, n_steps=20)
        assert count[0] - before == 3 * 2 * n_steps
        assert result.cost == found.cost + 3 * 2 * n_steps


def test_run_without_a_pilot_assumes_the_variance_n():
    features, responses = small_regression(100, 3)
    model = regression.linear(features, responses)
    mode = regression.linear_posterior(features, responses)[0]
    options = {"batch_size": 2, "pilot": False, "mode": mode}
    key = jax.random.key(7)
    result = raytrace.sample(model, key, n_steps=40, thin=4, **options)
    assert result.draws.shape == (4, 10, 3)
    # `sample` is the warm-up followed by the run.
    first, second = jax.random.split(key)
    found = raytrace.warm_up(model, first, **options)
    assert found.settings.step_size == pytest.approx(0.04, rel=1e-12)
    assert found.pilot is None
    # One pass for J, and two for each product with the Hessian.
    assert found.cost in {(1 + 2 * n_products) * 100 for n_products in (2, 3)}
    again = raytrace.run(second, found, n_steps=40, observe=lambda x: x[1])
    np.testing.assert_array_equal(again.draws[:, 3::4], result.draws[..., 1])
    assert again.cost == result.cost


@pytest.mark.parametrize(
    ("heat", "passed"),
    [(0.84, False), (0.86, True), (1.14, True), (1.16, False)],
)
def test_thermometer_may_deviate_by_five_percent_and_four_errors(heat, passed):
    # The standard error of 3,200 readings is 0.025.
    result = raytrace.Result(
        draws=(),
        cost=6_400,
        warm_up=by_hand(exact_model([1.0, 1.0]), None, 2, 1),
        states=None,
        thermometer=np.array([[heat - 0.5, heat + 0.5]]),
        diverged=np.zeros(1, dtype=bool),
    )
    finding = result.findings()[0]
    assert finding.value == f"{heat:.3f}, allowed 0.850 to 1.150"
    assert finding.passed == passed


@pytest.mark.parametrize(("rank", "reading"), [(20, 1.0), (4, 5.0)])
def test_thermometer_shows_noise_of_low_rank(rank, reading):
    # The velocity moves into the k directions with noise, where its square per
    # direction is D / k (proposition "Temperatures of the coordinates" of the
    # ray tracer paper, without refreshes).
    variances = np.where(np.arange(20) < rank, 200.0 * 20 / rank, 0.0)
    errors = gaussian.score_errors(jax.random.key(1), 100, variances)
    settings = raytrace.choose_settings(200, dim=20, batch_size=2)
    found = by_hand(gaussian.gaussian(np.ones(20), errors), settings, 2, 4)
    result = raytrace.run(jax.random.key(8), found, n_steps=20_000)
    heat = result.thermometer[:, 5:].mean()
    assert heat == pytest.approx(reading, rel=0.05)
    finding = result.findings()[-1]
    assert finding.name == "thermometer"
    assert finding.passed == (rank == 20)


# --- Exact gradients with a Metropolis test ----------------------------------


def test_tested_run_from_the_mode_reaches_the_shell_in_1000_dimensions():
    dim = 1000
    result = raytrace.sample_tested(
        exact_model(np.ones(dim)),
        jax.random.key(10),
        n_steps=100,
        start=jnp.zeros(dim),
        observe=lambda x: jnp.linalg.norm(x) / math.sqrt(dim),
    )
    assert abs(result.draws - 1).max() < 0.12
    assert abs(result.draws[:, -1] - 1).max() < 0.1
    assert result.acceptance.min() > math.exp(-1)
    np.testing.assert_allclose(result.step_size, math.sqrt(0.06))
    assert result.warm_up_cost == 4 * 50 * 6


def err_by_twice_the_step(count, params, inputs, key):
    """Count the trajectories, with large errors in the first two of four."""
    error = jnp.where(count % 4 < 2, 1e3, -2 * params.step_size)
    return count + 1, core.Info((), 3, diagnostic=error)


def test_warm_up_halves_the_step_until_the_mean_error_is_one():
    counts, step_size, cost = raytrace._halve_step(
        err_by_twice_the_step,
        jnp.zeros(2, int),
        1.0,
        0.0,
        4,
        jax.random.key(11),
    )
    assert step_size == 0.5
    # Two phases with four trajectories for each of the two chains.
    np.testing.assert_array_equal(counts, 8)
    assert cost == 2 * 2 * 4 * 3


def test_warm_up_halves_the_step_for_narrow_posteriors():
    # A coordinate with the standard deviation 1/9 makes nine quarter turns.
    result = raytrace.sample_tested(
        exact_model(np.full(100, 81.0)),
        jax.random.key(11),
        n_steps=4000,
        scheme="kdk",
        jitter=0.75,
        observe=lambda x: 81 * (x**2).mean(),
    )
    halvings = math.log2(math.sqrt(0.06) / result.step_size[0])
    assert halvings == pytest.approx(round(halvings), abs=1e-12)
    assert 1 <= halvings <= 3
    assert result.acceptance.min() > math.exp(-1)
    ratio = diagnostics.summary(result.draws)
    assert ratio.error[0] < 0.01
    assert abs(ratio.mean[0] - 1) < 4 * ratio.error[0]
    assert "All checks were passed" in str(result)


@pytest.mark.parametrize("scheme", ["dkd", "kdk"])
def test_cost_of_a_tested_chain_equals_its_gradients(scheme):
    model, count = counted.count_gradients(
        exact_model(np.full(5, 81.0), n_data=7)
    )
    result = raytrace.sample_tested(
        model,
        jax.random.key(12),
        n_steps=20,
        n_chains=1,
        scheme=scheme,
        jitter=0.5,
        phase_length=4,
    )
    assert result.cost == count[0]
    assert result.cost > result.warm_up_cost > 0
    # The lengths of the trajectories are random after the warm-up too.
    assert result.mean_steps != round(math.pi / 2 / result.step_size[0])


@pytest.mark.parametrize(
    ("jitter", "least", "most"), [(0.0, 6, 6), (0.75, 2, 10), (0.1, 6, 6)]
)
def test_quarter_turns_have_a_symmetric_window(jitter, least, most):
    draw = raytrace.quarter_turns(math.sqrt(0.06), jitter)
    lengths = draw(jax.random.key(12), 9000).n_steps
    counts = np.bincount(lengths, minlength=most + 1)
    assert counts[:least].sum() == 0
    assert len(counts) == most + 1
    share = 9000 / (most - least + 1)
    assert abs(counts[least:] - share).max() <= 4 * math.sqrt(share)


# --- Arguments ---------------------------------------------------------------


@pytest.mark.parametrize(
    ("options", "message"),
    [
        ({"batch_size": 3}, "batch_size=3"),
        ({"batch_size": 0}, "batch_size=0"),
        ({"n_steps": 10, "thin": 3}, "thin=3"),
        ({"n_chains": 0}, "n_chains=0"),
        ({"noise_budget": 0.0}, "noise_budget=0.0"),
        ({"step_budget": 0.7}, "step_budget=0.7"),
        ({"noise_budget": 1.0}, "noise_budget=1.0"),
        ({"mode": np.ones(3)}, "mode is not a mode"),
        ({"mode": np.ones(2)}, "mode must have the shape"),
    ],
)
def test_wrong_arguments_of_sample_raise(options, message):
    model = regression.linear(*small_regression(20, 3))
    options = {"n_steps": 10, "batch_size": 2, **options}
    with pytest.raises(ValueError, match=message):
        raytrace.sample(model, jax.random.key(0), **options)


@pytest.mark.parametrize(
    ("options", "message"),
    [
        ({"jitter": 1.0}, "jitter=1.0"),
        ({"phase_length": 5}, "phase_length=5"),
        ({"scheme": "kdkdk"}, "scheme='kdkdk'"),
        ({"step_budget": 0.0}, "step_budget=0.0"),
        ({"thin": 4}, "thin=4"),
        ({"start": np.ones(2)}, "start must have the shape"),
    ],
)
def test_wrong_arguments_of_sample_tested_raise(options, message):
    with pytest.raises(ValueError, match=message):
        raytrace.sample_tested(
            exact_model(np.ones(3)), jax.random.key(0), n_steps=10, **options
        )


def test_tested_version_needs_64_bit_numbers():
    with (
        jax.enable_x64(False),
        pytest.raises(RuntimeError, match="jax_enable_x64"),
    ):
        raytrace.sample_tested(
            exact_model([1.0, 1.0]),
            jax.random.key(0),
            n_steps=2,
            phase_length=2,
        )


@pytest.mark.parametrize(
    ("changes", "message"),
    [
        ({"noise_variance": -1.0}, "noise_variance=-1.0"),
        ({"noise_variance": math.inf}, "noise_variance=inf"),
        ({"largest_curvature": 0.0}, "largest_curvature=0.0"),
        ({"largest_curvature": math.nan}, "largest_curvature=nan"),
    ],
)
def test_wrong_measurements_raise(changes, message):
    options = {"noise_variance": 1.0, "dim": 3, "batch_size": 2, **changes}
    with pytest.raises(ValueError, match=message):
        raytrace.choose_settings(**options)


def test_model_with_one_parameter_raises():
    model = regression.linear(*small_regression(20, 1))
    with pytest.raises(ValueError, match="dim=1"):
        raytrace.sample(model, jax.random.key(0), n_steps=10, batch_size=2)
    with pytest.raises(ValueError, match="dim=1"):
        raytrace.sample_tested(model, jax.random.key(0), n_steps=10)


def test_posterior_that_no_step_resolves_raises():
    # The first trajectories have 641 steps, and those after a halving would
    # have more than 1023.
    with pytest.raises(RuntimeError, match="Rescale the parameters"):
        raytrace.sample_tested(
            exact_model(np.full(3, 1e12)),
            jax.random.key(13),
            n_steps=10,
            n_chains=1,
            step_budget=1e-6,
            phase_length=2,
        )
