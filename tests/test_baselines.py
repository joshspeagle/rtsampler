# SPDX-License-Identifier: MIT
"""Tests of the published samplers with which the papers compare."""

import itertools

import jax
import jax.numpy as jnp
import linear_chains
import logistic
import numpy as np
import pytest
import reference

from rtsampler import baselines
from rtsampler import core
from rtsampler import steps

KEY = jax.random.key(9)
INDICES = np.array([3, 0, 11, 5, 5, 8, 2])
POSITION, VELOCITY = np.random.default_rng(13).normal(size=(2, logistic.DIM))


def _rows_at(x: np.ndarray) -> np.ndarray:
    """Return the score estimates of the test batch, which has an odd size."""
    return logistic.rows(x, INDICES)


def _normal(key: jax.Array) -> np.ndarray:
    """Draw the normal vector that a kernel draws from a key."""
    return np.asarray(jax.random.normal(key, (logistic.DIM,)))


def _reading(step_size: float) -> float:
    """Return the thermometer of a step whose batch is at the midpoint."""
    rows = _rows_at(POSITION + step_size / 2 * VELOCITY)
    return reference.thermometer(VELOCITY, rows)


def test_sgld_step_matches_its_formula() -> None:
    step = baselines.sgld(logistic.model())
    params = baselines.OverdampedParams(0.3)

    end, info = step(jnp.asarray(POSITION), params, INDICES, KEY)

    expected = reference.sgld_step(POSITION, 0.3, _rows_at, _normal(KEY))
    np.testing.assert_allclose(end, expected, atol=1e-13)
    np.testing.assert_array_equal(info.record, end)


@pytest.mark.parametrize("noise_friction", [0.0, 0.5, 1.4])
def test_sghmc_step_matches_its_formula(noise_friction: float) -> None:
    step = baselines.sghmc(logistic.model())
    state = steps.ThermostatState(jnp.asarray(POSITION), jnp.asarray(VELOCITY))
    params = baselines.SghmcParams(0.3, 1.4, noise_friction)

    end, info = step(state, params, INDICES, KEY)

    position, velocity = reference.sghmc_step(
        POSITION, VELOCITY, 0.3, 1.4, noise_friction, _rows_at, _normal(KEY)
    )
    np.testing.assert_allclose(end.position, position, atol=1e-13)
    np.testing.assert_allclose(end.velocity, velocity, atol=1e-13)
    np.testing.assert_array_equal(info.record, end.position)
    assert info.thermometer == pytest.approx(_reading(0.3), rel=1e-12)


@pytest.mark.parametrize("friction", [1.2, -0.4])
def test_sgnht_step_matches_its_formula(friction: float) -> None:
    step = baselines.sgnht(logistic.model())
    state = baselines.NoseHooverState(
        jnp.asarray(POSITION), jnp.asarray(VELOCITY), jnp.asarray(friction)
    )

    end, info = step(state, baselines.NoseHooverParams(0.2, 1.5), INDICES, KEY)

    expected = reference.sgnht_step(
        POSITION, VELOCITY, friction, 0.2, 1.5, _rows_at, _normal(KEY)
    )
    for value, target in zip(end, expected, strict=True):
        np.testing.assert_allclose(value, target, atol=1e-13)
    np.testing.assert_array_equal(info.record, end.position)


@pytest.mark.parametrize("friction", [1.2, 0.0])
def test_mccadl_step_matches_its_formula(friction: float) -> None:
    """At the friction 0 the added noise has its limit 2 A h."""
    step = baselines.mccadl(logistic.model())
    state = baselines.NoseHooverState(
        jnp.asarray(POSITION), jnp.asarray(VELOCITY), jnp.asarray(friction)
    )

    end, info = step(state, baselines.NoseHooverParams(0.2, 1.5), INDICES, KEY)

    noise = np.stack([_normal(key) for key in jax.random.split(KEY)])
    expected = reference.mccadl_step(
        POSITION, VELOCITY, friction, 0.2, 1.5, _rows_at, noise
    )
    for value, target in zip(end, expected, strict=True):
        np.testing.assert_allclose(value, target, atol=1e-13)
    np.testing.assert_array_equal(info.record, end.position)


def test_nogin_step_matches_its_formula() -> None:
    step = baselines.nogin(logistic.model())
    state = steps.ThermostatState(jnp.asarray(POSITION), jnp.asarray(VELOCITY))

    end, info = step(state, steps.ThermostatParams(0.3, 0.7), INDICES, KEY)

    position, velocity = reference.nogin_step(
        POSITION, VELOCITY, 0.3, 0.7, _rows_at, _normal(KEY)
    )
    np.testing.assert_allclose(end.position, position, atol=1e-13)
    np.testing.assert_allclose(end.velocity, velocity, atol=1e-13)
    np.testing.assert_array_equal(info.record, end.position)
    assert info.thermometer == pytest.approx(_reading(0.3), rel=1e-12)


@pytest.mark.parametrize("step_size", [0.1, 0.5])
def test_nc_sglm_step_matches_its_formula(step_size: float) -> None:
    """The corrector is cut at zero at the larger step."""
    step = baselines.nc_sglm(logistic.model())
    params = baselines.OverdampedParams(step_size)

    end, info = step(jnp.asarray(POSITION), params, INDICES, KEY)

    expected, record = reference.nc_sglm_step(
        POSITION, step_size, _rows_at, _normal(KEY)
    )
    np.testing.assert_allclose(end, expected, atol=1e-13)
    np.testing.assert_allclose(info.record, record, atol=1e-13)
    covariance = reference.batch_covariance(_rows_at(POSITION))
    largest = step_size**2 / 4 * np.linalg.eigvalsh(covariance)[-1]
    assert (largest > 1) == (step_size == 0.5)


# Exact stationary laws, by enumeration of all batches.


def _errors(dim: int) -> np.ndarray:
    """Return four score errors with the sum zero."""
    errors = np.random.default_rng(14).normal(size=(4, dim)) * 3
    return errors - errors.mean(0)


def _all_batches(n_data: int, size: int) -> np.ndarray:
    """Enumerate the independent draws of a batch, shape (N^B, B)."""
    return np.array(list(itertools.product(range(n_data), repeat=size)))


def _noise_of_the_mean(errors: np.ndarray, batches: np.ndarray) -> np.ndarray:
    """Return the covariance V of the mean score, shape (D, D)."""
    means = errors[batches].mean(1)
    return means.T @ means / len(means)


def test_sgld_variance_equals_its_closed_form() -> None:
    errors, batches, step_size = _errors(2), _all_batches(4, 3), 0.5
    model = linear_chains.gaussian_model(np.eye(2), errors)

    maps = linear_chains.affine_maps(
        baselines.sgld(model),
        jnp.zeros(2),
        baselines.OverdampedParams(step_size),
        batches,
        n_draws=1,
    )

    _, variance = linear_chains.stationary_moments(maps)
    noise = _noise_of_the_mean(errors, batches)
    expected = (4 * np.eye(2) + noise * step_size**2) / (4 - step_size**2)
    np.testing.assert_allclose(variance, expected, rtol=0, atol=1e-11)


@pytest.mark.parametrize("noise_friction", [0.0, 0.3, 1.5])
def test_sghmc_variance_equals_its_closed_form(noise_friction: float) -> None:
    """The cases are full, partial and no added noise."""
    errors, batches = _errors(2), _all_batches(4, 3)
    step_size, friction = 0.4, 1.5
    model = linear_chains.gaussian_model(np.eye(2), errors)

    maps = linear_chains.affine_maps(
        baselines.sghmc(model),
        steps.ThermostatState(jnp.zeros(2), jnp.zeros(2)),
        baselines.SghmcParams(step_size, friction, noise_friction),
        batches,
        n_draws=1,
    )

    _, variance = linear_chains.stationary_moments(maps)
    noise = _noise_of_the_mean(errors, batches)
    # Every direction has the variance (Q + h^2 V) / (2 gamma h).
    expected = (1 - noise_friction / friction) * np.eye(2)
    expected += noise * step_size / (2 * friction)
    np.testing.assert_allclose(variance, expected, rtol=0, atol=1e-12)


def _frozen(kernel: core.Step, friction: float) -> core.Step:
    """Run a sampler with adaptive friction at a constant friction."""

    def step(
        state: steps.ThermostatState,
        params: baselines.NoseHooverParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[steps.ThermostatState, core.Info]:
        full = baselines.NoseHooverState(*state, jnp.asarray(friction))
        end, info = kernel(full, params, indices, key)
        return steps.ThermostatState(end.position, end.velocity), info

    return step


def test_sgnht_variance_equals_its_closed_form(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    """For many parameters the friction is constant, and the chain is linear.

    The thermostat holds the average of v^2 before and after the friction at 1.
    This fixes the added friction A for a given friction xi. The moments are
    linear in A, so two values of A determine it.
    """
    monkeypatch.setattr(baselines, "_heat", lambda *_: 0.0)
    errors, batches = _errors(1), _all_batches(4, 3)
    step_size, friction = 0.4, 1.7
    noise = _noise_of_the_mean(errors, batches)[0, 0]
    model = linear_chains.gaussian_model(np.eye(1), errors)
    kernel = _frozen(baselines.sgnht(model), friction)
    template = steps.ThermostatState(jnp.zeros(1), jnp.zeros(1))

    def moments(added: float) -> np.ndarray:
        params = baselines.NoseHooverParams(step_size, added)
        maps = linear_chains.affine_maps(kernel, template, params, batches, 1)
        return linear_chains.stationary_moments(maps)[0]

    def temperature(moment: np.ndarray) -> float:
        kick = np.array([-step_size, 1.0])
        before = kick @ moment @ kick + step_size**2 * noise
        return (before + moment[1, 1]) / 2

    low, high = (temperature(moments(added)) for added in (1.0, 2.0))
    added = 1 + (1 - low) / (high - low)
    variance = moments(added)[0, 0]

    kept = np.exp(-friction * step_size)
    heat = added * (1 - kept**2) / friction
    noise = noise * step_size**2
    expected = 1 - noise * (1 - kept) ** 2 / (
        (4 - step_size**2) * heat + 2 * noise * (1 + kept**2)
    )
    np.testing.assert_allclose(variance, expected, rtol=0, atol=1e-12)
    assert expected < 0.99


def test_sgnht_with_adaptive_friction_has_the_law_for_many_parameters() -> None:
    """At D = 64, h = 0.4 and unit noise and friction the variance is 0.98999.

    A kernel with the explicit update of the velocity diverges here.
    """
    dim, size, n_chains, n_steps = 64, 4, 48, 2000
    model = linear_chains.gaussian_model(
        np.eye(dim), linear_chains.isotropic_errors(dim, size, 1.0)
    )

    def average(key: jax.Array) -> jax.Array:
        keys = jax.random.split(key, 4)
        _, info = core.run(
            baselines.sgnht(model),
            baselines.NoseHooverState(
                jax.random.normal(keys[0], (dim,)),
                jax.random.normal(keys[1], (dim,)),
                jnp.ones(()),
            ),
            baselines.NoseHooverParams(0.4, 1.0),
            core.independent_batches(keys[2], n_steps, model.n_data, size),
            keys[3],
            observe=lambda x: x @ x / dim,
        )
        return info.record[n_steps // 4 :].mean()

    keys = jax.random.split(KEY, n_chains)
    variances = np.asarray(jax.jit(jax.vmap(average))(keys))

    error = variances.std(ddof=1) / np.sqrt(n_chains)
    assert abs(variances.mean() - 0.98999) < 4 * error
    assert error < 2e-3


@pytest.mark.parametrize("name", ["sgnht", "mccadl"])
def test_covariance_correction_leaves_a_bias_of_third_order(
    name: str, monkeypatch: pytest.MonkeyPatch
) -> None:
    """The friction gamma is constant, and the score noise has a known V.

    The leading terms are the expansions of the stationary covariance of each
    scheme in h: h V / (2 gamma) without the correction, and
    h^3 V (gamma + 1 / gamma) / 8 with it.
    """
    monkeypatch.setattr(baselines, "_heat", lambda *_: 0.0)
    errors, batches = linear_chains.known_noise(_errors(1), repeats=1)
    noise = _noise_of_the_mean(errors, batches)[0, 0]
    model = linear_chains.gaussian_model(np.eye(1), errors)
    step_size, friction = 0.01, 0.8

    maps = linear_chains.affine_maps(
        _frozen(getattr(baselines, name)(model), friction),
        steps.ThermostatState(jnp.zeros(1), jnp.zeros(1)),
        baselines.NoseHooverParams(step_size, friction),
        batches,
        n_draws=1 + (name == "mccadl"),
    )

    _, variance = linear_chains.stationary_moments(maps)
    expected = step_size * noise / (2 * friction)
    if name == "mccadl":
        expected = step_size**3 * noise * (friction + 1 / friction) / 8
    assert variance[0, 0] - 1 == pytest.approx(expected, rel=0.02)


def test_nogin_with_known_noise_has_the_exact_covariance() -> None:
    spread = _errors(3)
    errors, batches = linear_chains.known_noise(spread, repeats=1)
    root = np.random.default_rng(15).normal(size=(3, 3))
    precision = root @ root.T / 3 + 0.3 * np.eye(3)
    step_size = 0.6
    model = linear_chains.gaussian_model(precision, errors)

    maps = linear_chains.affine_maps(
        baselines.nogin(model),
        steps.ThermostatState(jnp.zeros(3), jnp.zeros(3)),
        steps.ThermostatParams(step_size, 0.7),
        batches,
        n_draws=1,
    )

    moments, record = linear_chains.stationary_moments(maps)
    velocity = np.linalg.inv(np.eye(3) - step_size**2 * precision / 4)
    np.testing.assert_allclose(record, np.linalg.inv(precision), atol=1e-12)
    np.testing.assert_allclose(moments[:3, 3:], np.zeros((3, 3)), atol=1e-12)
    np.testing.assert_allclose(moments[3:, 3:], velocity, atol=1e-12)


def test_nc_sglm_variance_with_known_noise_equals_its_closed_form() -> None:
    """Time step 0.1 and noise variance 5 on a standard normal target."""
    spread = np.sqrt(5) * np.array([[1.0], [-1.0]])
    errors, batches = linear_chains.known_noise(spread, repeats=1)
    model = linear_chains.gaussian_model(np.eye(1), errors)

    maps = linear_chains.affine_maps(
        baselines.nc_sglm(model),
        jnp.zeros(1),
        baselines.OverdampedParams(np.sqrt(0.2)),
        batches,
        n_draws=1,
    )

    _, variance = linear_chains.stationary_moments(maps)
    assert variance[0, 0] == pytest.approx(1.014102589075, abs=1e-11)


# States far from the origin.


@pytest.mark.parametrize("name", ["sghmc", "sgnht"])
def test_run_around_a_distant_mode_equals_the_shifted_run(name: str) -> None:
    """A clipped state would not follow the shift of the target."""
    centered = linear_chains.gaussian_model(np.eye(5), np.zeros((4, 5)))
    shifted = centered._replace(
        batch=lambda x, indices: centered.batch(x - 150.0, indices)
    )
    records = []

    for model, center in ((centered, 0.0), (shifted, 150.0)):
        kernel, state, params = _thermostat(name, model, center, 0.1)
        inputs = jnp.zeros((500, 4), int)
        _, info = core.run(kernel, state, params, inputs, KEY)
        records.append(info.record)

    np.testing.assert_allclose(records[1] - 150.0, records[0], atol=1e-10)
    assert np.std(records[0]) > 0.5


@pytest.mark.parametrize("name", ["sghmc", "sgnht"])
def test_unstable_step_ends_at_a_nonfinite_state(name: str) -> None:
    model = linear_chains.gaussian_model(np.eye(5), np.zeros((4, 5)))
    kernel, state, params = _thermostat(name, model, 0.0, 2.5)

    end, _ = core.run(kernel, state, params, jnp.zeros((3000, 4), int), KEY)

    assert not jnp.isfinite(end.position).any()


def _thermostat(
    name: str, model: core.Model, center: float, step_size: float
) -> tuple[core.Step, object, object]:
    """Return a kernel, a state at the center and the parameters."""
    position, velocity = jnp.full(model.dim, center), jnp.ones(model.dim)
    if name == "sghmc":
        state = steps.ThermostatState(position, velocity)
        params = baselines.SghmcParams(step_size, 1.0, 0.0)
        return baselines.sghmc(model), state, params
    state = baselines.NoseHooverState(position, velocity, jnp.asarray(1.0))
    params = baselines.NoseHooverParams(step_size, 1.0)
    return baselines.sgnht(model), state, params


def test_corrected_kernels_with_one_datum_raise() -> None:
    model = logistic.model()
    position = jnp.asarray(POSITION)
    state = steps.ThermostatState(position, position)

    with pytest.raises(ValueError, match="batch_size"):
        baselines.nogin(model)(
            state, steps.ThermostatParams(0.1, 0.7), INDICES[:1], KEY
        )
    with pytest.raises(ValueError, match="batch_size"):
        baselines.nc_sglm(model)(
            position, baselines.OverdampedParams(0.1), INDICES[:1], KEY
        )
