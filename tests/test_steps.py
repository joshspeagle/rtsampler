# SPDX-License-Identifier: MIT
"""Tests of the kernels of the ray tracer and of the directional thermostat."""

import itertools

import jax
import jax.numpy as jnp
import linear_chains
import logistic
import numpy as np
import pytest
import reference

from rtsampler import core
from rtsampler import kicks
from rtsampler import steps

KEY = jax.random.key(7)
INDICES = np.array([3, 0, 11, 5, 5, 8])
POSITION, VELOCITY = np.random.default_rng(12).normal(size=(2, logistic.DIM))
DIRECTION = VELOCITY / np.linalg.norm(VELOCITY)


# The ray tracer.


@pytest.mark.parametrize(("size", "refresh"), [(6, 0.3), (5, 0.0)])
def test_ray_step_matches_the_formulas_of_the_paper(
    size: int, refresh: float
) -> None:
    step = steps.ray(logistic.model())
    state = steps.RayState(jnp.asarray(POSITION), jnp.asarray(DIRECTION))
    indices = INDICES[:size]

    end, info = step(state, steps.RayParams(0.4, refresh), indices, KEY)

    noise = np.asarray(jax.random.normal(KEY, (logistic.DIM,)))
    position, direction, reading = reference.ray_step(
        POSITION,
        DIRECTION,
        0.4,
        refresh,
        lambda x: logistic.rows(x, indices),
        noise,
    )
    np.testing.assert_allclose(end.position, position, atol=1e-13)
    np.testing.assert_allclose(end.direction, direction, atol=1e-13)
    np.testing.assert_allclose(info.thermometer, reading, rtol=1e-12)
    np.testing.assert_array_equal(info.record, end.position)


def test_bias_of_the_ray_tracer_matches_its_expansion() -> None:
    """The mean of |x|^2 / D is 1 - h^2 / 6 + D / (D - 1) V h^2 / 12.

    The target is standard normal with D = 64, the step is h = 0.4, and the
    score has the noise variance V = 1 per coordinate. The next terms are about
    0.01 h^4, less than one standard error. The thermometer reads 1 on average.
    """
    dim, step_size, size, n_chains, n_steps = 64, 0.4, 4, 64, 3000
    model = linear_chains.gaussian_model(
        np.eye(dim), linear_chains.isotropic_errors(dim, size, 1.0)
    )
    params = steps.RayParams(step_size, 0.0)

    def average(key: jax.Array) -> tuple[jax.Array, jax.Array]:
        keys = jax.random.split(key, 4)
        position = jax.random.normal(keys[0], (dim,))
        direction = kicks.unit(jax.random.normal(keys[1], (dim,)))
        _, info = core.run(
            steps.ray(model),
            steps.RayState(position, direction),
            params,
            core.independent_batches(keys[2], n_steps, model.n_data, size),
            keys[3],
            observe=lambda x: x @ x / dim,
        )
        kept = slice(n_steps // 5, None)
        return info.record[kept].mean(), jnp.nanmean(info.thermometer[kept])

    keys = jax.random.split(KEY, n_chains)
    variances, readings = jax.jit(jax.vmap(average))(keys)

    shift = dim / (dim - 1) * step_size**2 / 12
    for values, expected, precision in (
        (np.asarray(variances), 1 - step_size**2 / 6 + shift, 1e-3),
        (np.asarray(readings), 1.0, 1e-2),
    ):
        error = values.std(ddof=1) / np.sqrt(n_chains)
        assert abs(values.mean() - expected) < 4 * error
        assert error < precision


# Trajectories.


@pytest.mark.parametrize("dynamics", ["constant_speed", "hamiltonian"])
@pytest.mark.parametrize("scheme", ["dkd", "kdk"])
def test_trajectory_matches_separate_steps(dynamics: str, scheme: str) -> None:
    model = logistic.model()
    step = steps.trajectory(model, dynamics=dynamics, scheme=scheme, test=False)
    params, inputs = steps.TrajectoryParams(0.3), steps.TrajectoryInputs(4)

    _, info = step(_trajectory_state(model, scheme), params, inputs, KEY)

    position, _, error = reference.trajectory(
        POSITION,
        _start_velocity(dynamics),
        0.3,
        4,
        lambda x, _: logistic.score(x),
        logistic.loss,
        dynamics,
        scheme,
    )
    np.testing.assert_allclose(info.record, position, atol=1e-13)
    np.testing.assert_allclose(info.diagnostic, error, atol=1e-12)


def _trajectory_state(model: core.Model, scheme: str) -> object:
    """Return the test position as a state of the scheme."""
    position = jnp.asarray(POSITION)
    if scheme == "dkd":
        return position
    return steps.score_position(model, position)


@pytest.mark.parametrize("dynamics", ["constant_speed", "hamiltonian"])
def test_stored_score_belongs_to_the_position_after_both_decisions(
    dynamics: str,
) -> None:
    model = logistic.model()
    step = steps.trajectory(model, dynamics=dynamics, scheme="kdk")
    n_steps = jnp.arange(60) % 4 + 1

    def keep(state: steps.ScoredPosition, one: tuple) -> tuple:
        inputs, key = one
        params = steps.TrajectoryParams(0.6)
        new, info = step(state, params, steps.TrajectoryInputs(inputs), key)
        return new, (state, new, info.record)

    start = steps.score_position(model, jnp.asarray(POSITION))
    _, (old, new, record) = jax.lax.scan(
        keep, start, (n_steps, jax.random.split(KEY, 60))
    )

    stayed = np.all(old.position == new.position, axis=1)
    assert 10 < stayed.sum() < 50
    np.testing.assert_array_equal(old.score[stayed], new.score[stayed])
    np.testing.assert_array_equal(record, new.position)
    expected = [logistic.score(x) for x in np.asarray(new.position)]
    np.testing.assert_allclose(new.score, expected, atol=1e-12)


def _start_velocity(dynamics: str) -> np.ndarray:
    """Return the velocity that the kernel draws from the test key."""
    velocity_key, _ = jax.random.split(KEY)
    normal = np.asarray(jax.random.normal(velocity_key, (logistic.DIM,)))
    if dynamics == "hamiltonian":
        return normal
    return normal * np.sqrt(logistic.DIM / np.sum(normal**2))


@pytest.mark.parametrize("dynamics", ["constant_speed", "hamiltonian"])
def test_trajectory_with_batches_uses_batch_k_in_step_k(dynamics: str) -> None:
    batches = np.array([[1, 2, 3], [4, 4, 9], [0, 7, 10], [11, 11, 11]])
    step = steps.trajectory(
        logistic.model(), dynamics=dynamics, full_gradient=False
    )
    params, inputs = (
        steps.TrajectoryParams(0.1),
        steps.TrajectoryInputs(3, batches),
    )

    end, info = step(jnp.asarray(POSITION), params, inputs, KEY)

    position, _, error = reference.trajectory(
        POSITION,
        _start_velocity(dynamics),
        0.1,
        3,
        lambda x, index: logistic.rows(x, batches[index]).mean(0),
        logistic.loss,
        dynamics,
        "dkd",
    )
    np.testing.assert_allclose(info.diagnostic, error, atol=1e-12)
    _, test_key = jax.random.split(KEY)
    accepted = error < float(jax.random.exponential(test_key))
    np.testing.assert_allclose(
        end, position if accepted else POSITION, atol=1e-13
    )
    assert info.cost == 9


def test_trajectory_is_accepted_if_w_is_below_an_exponential_number() -> None:
    """The number has its own key, so it does not depend on the velocity."""
    keys = jax.random.split(KEY, 200)
    step = steps.trajectory(logistic.model())

    ends, infos = jax.jit(jax.vmap(step, (None, None, None, 0)))(
        jnp.asarray(POSITION),
        steps.TrajectoryParams(0.25),
        steps.TrajectoryInputs(3),
        keys,
    )

    moved = np.any(np.asarray(ends) != POSITION, axis=1)
    test_keys = jax.vmap(jax.random.split)(keys)[:, 1]
    limits = jax.vmap(jax.random.exponential)(test_keys)
    np.testing.assert_array_equal(moved, infos.diagnostic < limits)
    assert 50 < moved.sum() < 150


def test_energy_variance_of_hmc_equals_its_closed_form() -> None:
    """W is a quadratic form in the start (x, v) on a standard normal target."""
    model = linear_chains.gaussian_model(np.eye(1), np.zeros((1, 1)))
    step = steps.trajectory(model, dynamics="hamiltonian", test=False)

    def energy_error(position: float, velocity: float) -> float:
        with pytest.MonkeyPatch.context() as patch:
            draw = jnp.array([velocity])
            patch.setattr(jax.random, "normal", lambda *_, **__: draw)
            _, info = step(
                jnp.array([position]),
                steps.TrajectoryParams(0.3),
                steps.TrajectoryInputs(5),
                KEY,
            )
        return float(info.diagnostic)

    of_position, of_velocity = energy_error(1.0, 0.0), energy_error(0.0, 1.0)
    mixed = energy_error(1.0, 1.0) - of_position - of_velocity
    variance = 2 * of_position**2 + 2 * of_velocity**2 + mixed**2
    assert variance == pytest.approx(5.1584309885e-4, abs=1e-12)


def test_one_kdk_step_of_hmc_has_the_acceptance_ratio_of_mala() -> None:
    model = logistic.model()
    step = steps.trajectory(
        model, dynamics="hamiltonian", scheme="kdk", test=False
    )
    step_size = 0.4

    _, info = step(
        steps.score_position(model, jnp.asarray(POSITION)),
        steps.TrajectoryParams(step_size),
        steps.TrajectoryInputs(1),
        KEY,
    )

    def log_joint(start: np.ndarray, end: np.ndarray) -> float:
        """Density of the start times that of the Langevin proposal."""
        drift = start + step_size**2 / 2 * logistic.score(start)
        distance = np.sum((end - drift) ** 2) / (2 * step_size**2)
        return -logistic.loss(start) - distance

    end = np.asarray(info.record)
    log_ratio = log_joint(end, POSITION) - log_joint(POSITION, end)
    assert info.diagnostic == pytest.approx(-log_ratio, abs=1e-13)


@pytest.mark.parametrize("dynamics", ["constant_speed", "hamiltonian"])
def test_mean_exponential_of_the_energy_error_is_one(dynamics: str) -> None:
    dim, n_chains = 10, 20_000
    model = linear_chains.gaussian_model(np.eye(dim), np.zeros((1, dim)))
    step = steps.trajectory(model, dynamics=dynamics, test=False)
    start_key, key = jax.random.split(KEY)
    starts = jax.random.normal(start_key, (n_chains, dim))

    _, info = jax.jit(jax.vmap(step, (0, None, None, 0)))(
        starts,
        steps.TrajectoryParams(0.5),
        steps.TrajectoryInputs(3),
        jax.random.split(key, n_chains),
    )

    weights = np.exp(-np.asarray(info.diagnostic))
    error = weights.std() / np.sqrt(n_chains)
    assert abs(weights.mean() - 1) < 4 * error
    assert error < 2e-3


@pytest.mark.parametrize(
    ("dynamics", "scheme", "full_gradient"),
    [
        ("constant_speed", "dkd", True),
        ("constant_speed", "kdk", True),
        ("constant_speed", "dkd", False),
        ("hamiltonian", "kdk", True),
    ],
)
def test_metropolis_test_preserves_a_quartic_target(
    dynamics: str, scheme: str, full_gradient: bool
) -> None:
    """The starts are exact draws, so no expectation may change.

    The observable is bounded, because untested trajectories can move very far.
    They change its mean by many standard errors.
    """
    dim, n_chains, n_data = 3, 20_000, 4
    model = _quartic_model(n_data, dim)
    keys = jax.random.split(KEY, 4)
    size = 4 * jax.random.gamma(keys[0], 0.25, (n_chains, dim))
    signs = jax.random.rademacher(keys[1], (n_chains, dim))
    starts = signs * size**0.25
    states = starts
    if scheme == "kdk":
        states = jax.vmap(steps.score_position, (None, 0))(model, starts)
    indices = jax.random.randint(keys[2], (n_chains, 3, 2), 0, n_data)
    inputs = steps.TrajectoryInputs(
        jnp.full(n_chains, 3), None if full_gradient else indices
    )
    scores = {}

    for test in (True, False):
        step = steps.trajectory(
            model,
            dynamics=dynamics,
            scheme=scheme,
            test=test,
            full_gradient=full_gradient,
        )
        _, info = jax.jit(jax.vmap(step, (0, None, 0, 0)))(
            states,
            steps.TrajectoryParams(0.8),
            inputs,
            jax.random.split(keys[3], n_chains),
        )
        change = jnp.cos(2 * info.record) - jnp.cos(2 * starts)
        change = np.asarray(change.sum(1))
        scores[test] = change.mean() / change.std() * np.sqrt(n_chains)
        if test:
            moved = np.mean(np.any(info.record != starts, axis=1))

    assert abs(scores[True]) < 4
    assert abs(scores[False]) > 10
    assert 0.2 < moved < 0.9


def _quartic_model(n_data: int, dim: int) -> core.Model:
    """Build the loss sum_d x_d^4 / 4 with data that differ by linear terms."""
    errors = np.random.default_rng(16).normal(size=(n_data, dim))
    errors = jnp.asarray(errors - errors.mean(0))

    def datum_loss(x: jax.Array, index: jax.Array) -> jax.Array:
        return (jnp.sum(x**4) / 4 - errors[index] @ x) / n_data

    return core.from_losses(dim, n_data, datum_loss)


def test_trajectory_longer_than_its_batches_ends_at_nan() -> None:
    step = steps.trajectory(logistic.model(), full_gradient=False)
    batches = np.zeros((3, 2), int)
    position, params = jnp.asarray(POSITION), steps.TrajectoryParams(0.1)

    enough, _ = step(position, params, steps.TrajectoryInputs(3, batches), KEY)
    end, _ = step(position, params, steps.TrajectoryInputs(4, batches), KEY)

    assert jnp.isfinite(enough).all()
    assert jnp.isnan(end).all()


def test_free_trajectory_with_batches_has_no_energy_error() -> None:
    """W needs the loss of all data, which these trajectories do not use."""
    step = steps.trajectory(logistic.model(), test=False, full_gradient=False)
    inputs = steps.TrajectoryInputs(1, np.zeros((1, 2), int))

    _, info = step(
        jnp.asarray(POSITION), steps.TrajectoryParams(0.1), inputs, KEY
    )

    assert jnp.isnan(info.diagnostic)
    assert jnp.isfinite(info.record).all()


def test_metropolis_test_without_64_bits_raises() -> None:
    step = steps.trajectory(logistic.model())

    with (
        jax.enable_x64(False),
        pytest.raises(RuntimeError, match="jax_enable_x64"),
    ):
        step(
            jnp.zeros(logistic.DIM),
            steps.TrajectoryParams(0.1),
            steps.TrajectoryInputs(1),
            KEY,
        )


@pytest.mark.parametrize(
    ("options", "message"),
    [
        ({"scheme": "kkd"}, "scheme"),
        ({"dynamics": "constant"}, "dynamics"),
        ({"scheme": "kdk", "full_gradient": False}, "full_gradient"),
    ],
)
def test_unknown_trajectory_options_raise(options: dict, message: str) -> None:
    with pytest.raises(ValueError, match=message):
        steps.trajectory(logistic.model(), **options)


def test_wrong_trajectory_arguments_raise() -> None:
    model = logistic.model()
    position, params = jnp.asarray(POSITION), steps.TrajectoryParams(0.1)
    inputs = steps.TrajectoryInputs(2)

    with pytest.raises(TypeError, match="scheme"):
        steps.trajectory(model, scheme="kdk")(position, params, inputs, KEY)
    with pytest.raises(TypeError, match="scheme"):
        steps.trajectory(model)(
            steps.score_position(model, position), params, inputs, KEY
        )
    with pytest.raises(ValueError, match="indices"):
        steps.trajectory(model, full_gradient=False)(
            position, params, inputs, KEY
        )


@pytest.mark.parametrize("build", [steps.ray, steps.trajectory])
def test_rays_in_one_dimension_raise(build: object) -> None:
    model = linear_chains.gaussian_model(np.eye(1), np.zeros((4, 1)))

    with pytest.raises(ValueError, match="dim=1"):
        build(model)


# The directional thermostat.


@pytest.mark.parametrize(
    ("step_size", "damped", "size"),
    [(0.05, True, 6), (0.4, True, 6), (0.4, False, 5)],
)
def test_directional_step_matches_its_definition_with_dense_matrices(
    step_size: float, damped: bool, size: int
) -> None:
    """The cap acts at the larger step. Only the damping needs an even size."""
    step = steps.directional(
        logistic.model(), damped=damped, variance_factor=0.75
    )
    state = steps.ThermostatState(jnp.asarray(POSITION), jnp.asarray(VELOCITY))
    params = steps.ThermostatParams(step_size, 0.7)
    indices = INDICES[:size]

    end, info = step(state, params, indices, KEY)

    noise = np.asarray(jax.random.normal(KEY, (logistic.DIM,)))
    position, velocity, reading, excess = reference.directional_step(
        POSITION,
        VELOCITY,
        step_size,
        0.7,
        lambda x: logistic.rows(x, indices),
        noise,
        0.75,
        damped,
    )
    np.testing.assert_allclose(end.position, position, atol=1e-13)
    np.testing.assert_allclose(end.velocity, velocity, atol=1e-13)
    np.testing.assert_allclose(info.thermometer, reading, rtol=1e-12)
    np.testing.assert_allclose(info.diagnostic, excess, rtol=0, atol=1e-13)
    np.testing.assert_array_equal(info.record, end.position)
    assert (excess > 0) == (damped and step_size == 0.4)


def _zero_state(dim: int) -> steps.ThermostatState:
    """Return the state (0, 0), a template for the exact laws."""
    return steps.ThermostatState(jnp.zeros(dim), jnp.zeros(dim))


def test_variance_with_exact_gradients_equals_its_closed_form() -> None:
    """The variance is 1 / m - h^2 / 4 for the curvature m = 2, h = 0.3."""
    model = linear_chains.gaussian_model(2 * np.eye(2), np.zeros((4, 2)))

    maps = linear_chains.affine_maps(
        steps.directional(model),
        _zero_state(2),
        steps.ThermostatParams(0.3, 0.7),
        np.zeros((1, 4), int),
        n_draws=1,
    )

    _, variance = linear_chains.stationary_moments(maps)
    np.testing.assert_allclose(variance, 0.4775 * np.eye(2), atol=1e-12)


def test_step_with_known_noise_has_the_exact_position_covariance() -> None:
    """Both halves of every batch have the same scatter, and gamma is 0."""
    rng = np.random.default_rng(17)
    spread = 2.5 * rng.normal(size=(4, 3))
    spread -= spread.mean(0)
    errors, batches = linear_chains.known_noise(spread, repeats=2)
    root = rng.normal(size=(3, 3))
    precision = root @ root.T / 3 + 0.3 * np.eye(3)
    step_size = 0.7
    model = linear_chains.gaussian_model(precision, errors)

    maps = linear_chains.affine_maps(
        steps.directional(model),
        _zero_state(3),
        steps.ThermostatParams(step_size, 0.0),
        batches,
        n_draws=1,
    )

    means = errors[batches].mean(1)
    noise = step_size**2 * means.T @ means / len(means)
    assert 0.5 < np.linalg.eigvalsh(noise)[-1] < 1.5
    moments, record = linear_chains.stationary_moments(maps)
    velocity = np.linalg.inv(np.eye(3) - (noise + step_size**2 * precision) / 4)
    np.testing.assert_allclose(record, np.linalg.inv(precision), atol=1e-12)
    np.testing.assert_allclose(moments[:3, 3:], np.zeros((3, 3)), atol=1e-12)
    np.testing.assert_allclose(moments[3:, 3:], velocity, atol=1e-12)


@pytest.mark.parametrize(
    ("errors", "precision"),
    [
        ([[1, 0], [-1, 0], [0, 1], [0, -1]], [1.0, 1.0]),
        ([[2, 0], [-1, 1], [-1, -1]], [1.0, 0.2]),
    ],
    ids=["symmetric", "skewed"],
)
def test_law_at_the_largest_admissible_step_is_in_the_window(
    errors: list, precision: list
) -> None:
    """The theorem "Step rule" of the thermostat paper bounds the covariance.

    The step is the largest one with h^2 lambda_max(H) <= 0.16, a mean largest
    eigenvalue of (Z_1 + Z_2) / 2 of at most 0.4, and a mean excess over 3/2
    of at most 0.41 tanh(gamma h / 2). All batches of B = 4 data are enumerated.
    """
    errors, precision = 30.0 * np.array(errors), np.diag(precision)
    friction = 0.7
    batches = np.array(list(itertools.product(range(len(errors)), repeat=4)))
    pairs = [reference.half_covariances(errors[b], 1.0) for b in batches]
    halves = np.array([np.linalg.eigvalsh(pair[0])[-1] for pair in pairs])
    means = [np.linalg.eigvalsh(sum(pair) / 2)[-1] for pair in pairs]

    def admissible(step_size: float) -> bool:
        excess = np.maximum(step_size**2 * halves - 1.5, 0).mean()
        return (
            step_size**2 * precision.max() <= 0.16
            and step_size**2 * np.mean(means) <= 0.4
            and excess <= 0.41 * np.tanh(friction * step_size / 2)
        )

    low, high = 0.0, 1.0
    for _ in range(50):
        middle = (low + high) / 2
        low, high = (middle, high) if admissible(middle) else (low, middle)
    maps = linear_chains.affine_maps(
        steps.directional(linear_chains.gaussian_model(precision, errors)),
        _zero_state(2),
        steps.ThermostatParams(low, friction),
        batches,
        n_draws=1,
    )

    moments, record = linear_chains.stationary_moments(maps)
    spectrum = linear_chains.spectrum_relative_to(record, precision)
    assert 0.841 <= spectrum[0] <= spectrum[-1] <= 1.146
    velocities = np.linalg.eigvalsh(moments[2:, 2:])
    assert 0.841 <= velocities[0] <= velocities[-1] <= 1.363
    # The noise is not small, so the window is not met trivially.
    assert _largest_noise(errors, batches, low) > 0.1


def _largest_noise(
    errors: np.ndarray, batches: np.ndarray, step_size: float
) -> float:
    """Return the largest eigenvalue of h^2 Cov g."""
    means = errors[batches].mean(1)
    covariance = means.T @ means / len(means)
    return float(step_size**2 * np.linalg.eigvalsh(covariance)[-1])


def _all_epochs(kind: str) -> np.ndarray:
    """Enumerate the ways to draw batches of 4 out of 8 data.

    The order within a half does not matter, so it is not enumerated for halves
    without repeated data.

    Args:
        kind: "independent" for independent draws, "halves" for two independent
            halves without repeated data, "shuffled" for two consecutive
            batches that contain every datum once.

    Returns:
        Indices, shape (n_epochs, n_steps, 4) with two steps for "shuffled" and
        one step otherwise.
    """
    if kind == "independent":
        draws = list(itertools.product(range(8), repeat=4))
        return np.array(draws)[:, None]
    pairs = list(itertools.combinations(range(8), 2))
    if kind == "halves":
        draws = [[a + b] for a, b in itertools.product(pairs, repeat=2)]
        return np.array(draws)
    return np.array(
        [
            [a + b, c + d]
            for a, b, c, d in itertools.product(pairs, repeat=4)
            if len({*a, *b, *c, *d}) == 8
        ]
    )


@pytest.mark.parametrize(
    ("kind", "damped", "factor", "slope"),
    [
        ("independent", True, 1.0, 0.0),
        ("independent", False, 1.0, 0.859375),
        ("halves", True, 0.75, 0.0),
        ("shuffled", True, 1.0, -0.982143),
        ("shuffled", False, 1.0, 0.0),
    ],
)
def test_bias_of_first_order_vanishes_if_the_damping_fits_the_batches(
    kind: str, damped: bool, factor: float, slope: float
) -> None:
    """Slope in h of the variance of x after an epoch (N = 8, B = 4).

    With the variance S = 4.8125 of the score of one datum, the noise of
    independent batches adds S / B / (2 gamma), and the damping removes it. The
    factor for halves without repeated data is 1 - B / (2 N). The noise of a
    shuffled epoch cancels to first order, and the proposition "Shuffled epochs"
    of the thermostat paper gives the slope -N / (N - 1) S / B / (2 gamma) if
    the kernel damps nevertheless.
    """
    errors = np.array([3.0, -1.0, 2.0, -2.5, 0.5, 1.0, -4.0, 1.0])[:, None]
    model = linear_chains.gaussian_model(np.eye(1), errors)
    step = steps.directional(model, damped=damped, variance_factor=factor)
    epochs = _all_epochs(kind)

    def bias_per_step(step_size: float) -> float:
        maps = linear_chains.affine_maps(
            step,
            _zero_state(1),
            steps.ThermostatParams(step_size, 0.7),
            epochs.reshape(-1, 4),
            n_draws=1,
        )
        epoch = linear_chains.compose(maps, epochs.shape[1])
        _, variance = linear_chains.stationary_moments(epoch)
        return (variance[0, 0] - 1) / step_size

    # The extrapolation to h = 0 removes the term of second order.
    found = 2 * bias_per_step(5e-4) - bias_per_step(1e-3)
    assert found == pytest.approx(slope, abs=1e-5)


def test_directional_step_does_not_depend_on_the_unit_of_length() -> None:
    """The step from 3 x with 3 h and gamma / 3 is three times the step."""
    model = logistic.model()
    scaled = core.Model(
        model.dim,
        model.n_data,
        lambda x: model.loss(x / 3),
        lambda x, indices: _scale_rows(model.batch(x / 3, indices), 1 / 3),
    )
    position, velocity = jnp.asarray(POSITION), jnp.asarray(VELOCITY)

    end, info = steps.directional(model)(
        steps.ThermostatState(position, velocity),
        steps.ThermostatParams(0.3, 0.7),
        INDICES,
        KEY,
    )
    far, far_info = steps.directional(scaled)(
        steps.ThermostatState(3 * position, velocity),
        steps.ThermostatParams(0.9, 0.7 / 3),
        INDICES,
        KEY,
    )

    np.testing.assert_allclose(far.position / 3, end.position, atol=1e-13)
    np.testing.assert_allclose(far.velocity, end.velocity, atol=1e-13)
    np.testing.assert_allclose(
        [far_info.thermometer, far_info.diagnostic],
        [info.thermometer, info.diagnostic],
        rtol=1e-12,
    )


def _scale_rows(batch: core.Batch, factor: float) -> core.Batch:
    """Multiply all score estimates by a number."""
    return core.Batch(
        factor**2 * batch.gram,
        lambda vector: factor * batch.mv(vector),
        lambda weights: factor * batch.rmv(weights),
    )


# The rules for runs that move far away.


@pytest.mark.parametrize(
    ("step_size", "below", "above"),
    [(0.4, 3.508, 3.509), (0.1, 13.975, 13.977)],
)
def test_check_acts_above_its_bound(
    step_size: float, below: float, above: float
) -> None:
    """For the level 4 D the bound over D is 3.5084 and 13.976."""
    dim = 5
    check = steps.Check(4.0 * dim, _zero_state(dim))
    velocity = jnp.zeros(dim).at[0].set(jnp.sqrt(dim))

    for size, expected in ((below, False), (above, True)):
        position = jnp.zeros(dim).at[1].set(jnp.sqrt((size - 1) * dim))
        state = steps.ThermostatState(position, velocity)
        assert steps.check_acts(check, state, step_size) == expected


def test_step_after_the_check_acts_equals_the_step_from_home() -> None:
    model = logistic.model()
    home = steps.ThermostatState(jnp.asarray(POSITION), jnp.asarray(VELOCITY))
    state = steps.ThermostatState(home.position + 0.1, home.velocity)
    params = steps.ThermostatParams(0.3, 0.7)
    plain = steps.directional(model)
    size = state.position @ state.position + state.velocity @ state.velocity

    for factor, start in ((1.01, state), (0.99, home)):
        level = factor * size / jnp.log(1 / 0.3) ** 1.5
        checked = steps.directional(model, check=steps.Check(level, home))
        end, _ = checked(state, params, INDICES, KEY)
        expected, _ = plain(start, params, INDICES, KEY)
        np.testing.assert_array_equal(end.position, expected.position)
        np.testing.assert_array_equal(end.velocity, expected.velocity)


def test_safeguard_acts_if_this_midpoint_or_the_next_one_is_outside() -> None:
    model = logistic.model()
    state = steps.ThermostatState(jnp.asarray(POSITION), jnp.asarray(VELOCITY))
    params = steps.ThermostatParams(0.3, 0.7)
    free, _ = steps.directional(model)(state, params, INDICES, KEY)
    middle = POSITION + 0.15 * VELOCITY
    following = np.asarray(free.position + 0.15 * free.velocity)
    apart = np.linalg.norm(middle - following)
    along = (middle - following) / apart

    # Centers on the line through both midpoints, at a distance from the first.
    for offset, radius, acts in (
        (0.0, 0.99 * apart, True),  # only the next midpoint is outside
        (0.0, 1.01 * apart, False),
        (-apart, 0.99 * apart, True),  # only this midpoint is outside
        (-apart, 1.01 * apart, False),
    ):
        center = jnp.asarray(middle + offset * along)
        guarded = steps.directional(
            model, safeguard=steps.Safeguard(center, radius)
        )
        end, info = guarded(state, params, INDICES, KEY)
        expected = free
        if acts:
            expected = steps.ThermostatState(center, jnp.zeros(logistic.DIM))
        np.testing.assert_array_equal(end.position, expected.position)
        np.testing.assert_array_equal(end.velocity, expected.velocity)
        np.testing.assert_array_equal(info.record, end.position)


def test_rules_do_not_hide_a_state_with_nan() -> None:
    model = logistic.model()
    home = _zero_state(logistic.DIM)
    state = home._replace(position=jnp.full(logistic.DIM, jnp.nan))
    step = steps.directional(
        model,
        check=steps.Check(1.0, home),
        safeguard=steps.Safeguard(home.position, 1.0),
    )

    end, _ = step(state, steps.ThermostatParams(0.3, 0.7), INDICES, KEY)

    assert jnp.isnan(end.position).all()


def test_batch_without_two_halves_raises() -> None:
    model = logistic.model()
    position, params = jnp.asarray(POSITION), steps.ThermostatParams(0.1, 0.0)
    ray_state = steps.RayState(position, jnp.asarray(DIRECTION))
    state = steps.ThermostatState(position, position)
    free = steps.directional(model, damped=False)

    with pytest.raises(ValueError, match="batch_size=1"):
        steps.ray(model)(ray_state, params, INDICES[:1], KEY)
    with pytest.raises(ValueError, match="batch_size=1"):
        free(state, params, INDICES[:1], KEY)
    with pytest.raises(ValueError, match="batch_size=5"):
        steps.directional(model)(state, params, INDICES[:5], KEY)
