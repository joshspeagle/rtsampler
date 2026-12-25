# SPDX-License-Identifier: MIT
import functools
import itertools
import math

import jax
import jax.numpy as jnp
import numpy as np
import pytest
from scipy import linalg

from rtsampler import chains
from rtsampler import core
from rtsampler import diagnostics
from rtsampler import directional
from rtsampler import steps
from rtsampler import whitening
from rtsampler.models import networks
from rtsampler.models import regression as fast_regression


def quadratic(precision, errors):
    """Normal target with score errors that do not depend on the position."""
    precision, errors = jnp.asarray(precision), jnp.asarray(errors)
    n_data, dim = errors.shape

    def datum_loss(x, index):
        return (x @ precision @ x / 2 - errors[index] @ x) / n_data

    return core.from_losses(dim, n_data, datum_loss)


def regression(rng, dim, n_data, information):
    """Linear regression, with the precision and the mean of its posterior."""
    features = rng.standard_normal((n_data, dim))
    features *= math.sqrt(information / n_data)
    responses = features @ rng.standard_normal(dim)
    responses += rng.standard_normal(n_data)
    precision = features.T @ features + np.eye(dim)
    mean = np.linalg.solve(precision, features.T @ responses)
    rows, targets = jnp.asarray(features), jnp.asarray(responses)

    def datum_loss(x, index):
        residual = targets[index] - rows[index] @ x
        return residual**2 / 2 + x @ x / (2 * n_data)

    return core.from_losses(dim, n_data, datum_loss), precision, mean


def counting(model):
    """Record the indices of all batches, and count the full losses."""
    batches, losses = [], []

    def loss(x):
        jax.debug.callback(losses.append, x[0])
        return model.loss(x)

    def batch(x, indices):
        jax.debug.callback(
            lambda chosen: batches.append(tuple(chosen.tolist())), indices
        )
        return model.batch(x, indices)

    return model._replace(loss=loss, batch=batch), batches, losses


# --- Pieces of the warm-up ---------------------------------------------------


@pytest.mark.parametrize("seed", range(4))
def test_curvature_equals_the_ratio_of_norms_and_is_never_too_large(seed):
    rng = np.random.default_rng(seed)
    axes = linalg.qr(rng.standard_normal((6, 6)))[0]
    # The eigenvalue of largest absolute value is negative for even seeds.
    values = np.array([1.0, 2.0, 5.0, 11.0, 17.0, 20.0 * (-1) ** (seed + 1)])
    hessian = (axes * values) @ axes.T
    model = core.Model(6, 1, lambda x: x @ jnp.asarray(hessian) @ x / 2, None)
    key = jax.random.key(seed)
    direction = np.asarray(jax.random.normal(key, (6,)))
    high = np.linalg.matrix_power(hessian, 11) @ direction
    low = np.linalg.matrix_power(hessian, 10) @ direction
    estimate = directional.curvature(model, jnp.ones(6), key)
    expected = np.linalg.norm(high) / np.linalg.norm(low)
    assert estimate == pytest.approx(expected, rel=1e-12)
    assert 0.8 * 20 < estimate <= 20 * (1 + 1e-12)


def test_phases_continue_the_power_iteration_and_the_run_starts_a_new_one():
    # Without noise every step is 0.4 / sqrt(ratio of norms). In two dimensions
    # the first ratio determines the direction and so all later ratios.
    large = 1.1
    found = directional.warm_up(
        quadratic(np.diag([1.0, large]), np.zeros((4, 2))),
        jax.random.key(1),
        batch_size=4,
        n_phases=3,
        phase_length=1,
    )
    ratios = 0.16 / np.square(found.step_sizes)
    square = ratios[0] ** 2
    weight = (square - 1) / (large**20 * (large**2 - square))
    powers = 1 + weight * large ** (2 * np.arange(18))
    expected = np.sqrt(powers[1:] / powers[:-1])  # After 1, 2, ... products.
    np.testing.assert_allclose(ratios[:3], expected[[10, 12, 14]], rtol=1e-9)
    assert abs(ratios[3] / expected[16] - 1) > 1e-3


@pytest.mark.parametrize("n_data", [40, 250, 620])
def test_gradient_from_a_part_with_all_data_is_the_exact_gradient(n_data):
    rng = np.random.default_rng(n_data)
    rows = jnp.asarray(rng.standard_normal((n_data, 3)))

    def datum_loss(x, index):
        return jax.nn.softplus(rows[index] @ x) + (x**4).sum() / n_data

    model = core.from_losses(3, n_data, datum_loss)
    order = jnp.asarray(rng.permutation(n_data))
    position = jnp.array([0.3, -1.2, 0.8])
    gradient = jax.jit(directional._gradient_from_part(model, order))
    np.testing.assert_allclose(
        gradient(position), jax.grad(model.loss)(position), rtol=1e-12
    )


def test_curvature_from_a_part_of_the_data_is_close_to_that_of_all_data():
    # The prior and the likelihood have equal parts in the largest curvature.
    # The direction is fixed, because the error for a random one is that of the
    # power iteration, with all data as well as with a part.
    rng = np.random.default_rng(6)
    features = rng.standard_normal((40_000, 5)) * [1.0, 0.8, 0.6, 0.4, 0.2]
    model = fast_regression.linear(features, np.zeros(40_000), noise_scale=200)
    hessian = np.eye(5) + features.T @ features / 40_000
    exact = np.linalg.eigvalsh(hessian)[-1]
    assert exact == pytest.approx(2, rel=0.02)

    @jax.jit
    @jax.vmap
    def estimate(key):
        part = directional._choose_part(key, model, 10_000)
        gradient = directional._gradient_from_part(model, part)
        return directional._power_iteration(
            gradient, jnp.ones(5), jnp.ones(5), 11
        )[0]

    estimates = estimate(jax.random.split(jax.random.key(14), 20))
    np.testing.assert_allclose(estimates, exact, rtol=0.1)
    assert estimates.std() > 1e-3 * exact


def scores_near_a_point():
    rows = jnp.asarray(np.random.default_rng(8).standard_normal((600, 3)))
    model = core.from_losses(3, 600, lambda x, i: (rows[i] @ x - 1) ** 2)
    return core.with_reference_point(model, jnp.ones(3))


def new_coordinates():
    rows = np.random.default_rng(9).standard_normal((600, 3))
    model = fast_regression.logistic(rows, rows[:, 0] > 0)
    factor = jnp.eye(3, dtype="float32") + 0.5
    new = whitening.Coordinates(jnp.zeros(3, "float32"), factor)
    return whitening.transformed(model, new)


def small_network():
    rows = np.random.default_rng(10).standard_normal((600, 2))
    return networks.dense(rows, rows[:, 0], widths=(3, 1))


@pytest.mark.parametrize(
    "build", [scores_near_a_point, new_coordinates, small_network]
)
def test_products_from_a_part_are_precise_and_need_no_gram_matrix(build):
    model = build()
    iterate = functools.partial(
        directional._power_iteration,
        directional._gradient_from_part(model, jnp.arange(501)),
        n_products=3,
    )
    vector = jnp.ones(model.dim, "float32")
    traced = jax.jit(iterate).lower(vector, vector)
    products = [
        line for line in traced.as_text().splitlines() if "dot_general" in line
    ]
    assert products
    assert all("[HIGHEST, HIGHEST]" in line for line in products)
    program = traced.compile()
    ratio, direction = program(vector, vector)
    assert ratio.dtype == direction.dtype == jnp.float32
    if build is not scores_near_a_point:  # It multiplies with unit vectors.
        assert "[250,250]" not in program.as_text()
        gram = jax.jit(lambda x: model.batch(x, jnp.arange(250)).gram)
        assert "[250,250]" in gram.lower(vector).compile().as_text()


@pytest.mark.parametrize("variance_factor", [1.0, 0.7])
def test_noise_eigenvalues_equal_those_of_the_full_matrices(variance_factor):
    rows = np.random.default_rng(1).standard_normal((10, 4)) * [9, 3, 1, 1]
    halves = []
    for half in (rows[:5], rows[5:]):
        centered = half - half.mean(0)
        halves.append(variance_factor * 2 / 80 * centered.T @ centered)
    expected = [
        np.linalg.eigvalsh(matrix)[-1]
        for matrix in (*halves, (halves[0] + halves[1]) / 2)
    ]
    values = directional.noise_eigenvalues(
        core.dense_batch(jnp.asarray(rows)), variance_factor
    )
    np.testing.assert_allclose(values, expected, rtol=1e-12)


def test_largest_step_is_limited_by_the_curvature_or_the_noise():
    small = np.full((10, 3), 1e-3)
    assert directional.largest_step(4.0, small, 0.7) == (0.2, "curvature")
    assert directional.largest_step(4.0, 0 * small, 0.7) == (0.2, "curvature")
    values = np.array([[20.0, 40.0, 25.0], [40.0, 20.0, 55.0]])
    step_size, limit = directional.largest_step(4.0, values, 0.7)
    assert limit == "noise"
    assert step_size == pytest.approx(0.1, rel=1e-15)


@pytest.mark.parametrize("friction", [0.1, 0.7, 3.0])
def test_largest_step_is_limited_by_the_cut(friction):
    # One half batch in 50 has the eigenvalue 400, all others have none.
    values = np.zeros((25, 3))
    values[3] = [0.0, 400.0, 200.0]
    step_size, limit = directional.largest_step(1e-4, values, friction)
    excess = (400 * step_size**2 - 1.5) / 50
    assert limit == "cut"
    assert excess == pytest.approx(
        0.41 * math.tanh(friction * step_size / 2), rel=1e-11
    )
    rescaled = directional.largest_step(1e-4 / 9, values / 9, friction / 3)
    assert rescaled[0] == pytest.approx(3 * step_size, rel=1e-13)


@pytest.mark.parametrize(
    ("largest_curvature", "value"),
    [(math.nan, 1.0), (0.0, 1.0), (math.inf, 1.0), (1.0, math.nan)],
)
def test_largest_step_refuses_values_that_are_not_finite(
    largest_curvature, value
):
    with pytest.raises(FloatingPointError, match="largest_curvature="):
        directional.largest_step(largest_curvature, np.full((5, 3), value), 0.7)


def test_noise_without_repeated_data_is_the_variance_over_all_halves():
    # With one parameter, the largest eigenvalue is the variance itself.
    scores = np.array([0.0, 0.0, 0.0, 60.0, 60.0, 60.0])
    found = directional.warm_up(
        quadratic(np.eye(1), scores[:, None]),
        KEY,
        batch_size=4,
        replace=False,
        start=np.zeros(1),
        n_phases=0,
        phase_length=2_500,
    )
    halves = np.array(list(itertools.combinations(scores, 2)))
    expected = halves.mean(1).var() / 2
    assert found.limit == "noise"
    # Four standard errors for 10,000 batches. The value of a batch has the
    # standard deviation 0.58 times its mean.
    assert 0.4 / found.params.step_size**2 == pytest.approx(expected, rel=0.023)


def test_halves_without_repeated_data_contain_all_data_if_they_can():
    model, batches, _ = counting(quadratic(np.eye(2), 90 * np.eye(2)))
    result = directional.sample(
        model,
        KEY,
        n_steps=20,
        batch_size=4,
        n_chains=2,
        start=np.zeros(2),
        n_phases=1,
        phase_length=10,
        replace=False,
    )
    jax.effects_barrier()
    assert len(batches) == 2 * (10 + 10 + 20)
    halves = np.array(batches).reshape(-1, 2)
    np.testing.assert_array_equal(np.sort(halves), np.tile([0, 1], (160, 1)))
    # The gradient of every half is exact, so there is no noise.
    assert result.warm_up.limit == "curvature"
    assert "the batches have no noise" in str(result)


# --- The step rule, with all batches enumerated ------------------------------


def second_moments(step, dim, batches, step_size, friction):
    """Solve for the stationary E[z z'] of a kernel that is affine in z.

    The kernel is called without friction, where it has no refresh noise. The
    refresh is then applied exactly.
    """
    params = steps.ThermostatParams(step_size, 0.0)
    starts = jnp.concatenate([jnp.zeros((1, 2 * dim)), jnp.eye(2 * dim)])

    def move(start, indices):
        state = steps.ThermostatState(start[:dim], start[dim:])
        return jnp.concatenate(
            step(state, params, indices, jax.random.key(0))[0]
        )

    moves = jax.vmap(jax.vmap(move, (0, None)), (None, 0))
    images = np.asarray(jax.jit(moves)(starts, batches))
    shifts, images = images[:, 0], images[:, 1:]
    decay = math.exp(-friction * step_size)
    refresh = np.diag([1.0] * dim + [decay] * dim)
    maps = refresh @ np.swapaxes(images - shifts[:, None], 1, 2)
    shifts = shifts @ refresh
    noise = np.diag([0.0] * dim + [1 - decay**2] * dim)
    noise += shifts.T @ shifts / len(shifts)
    size = (2 * dim) ** 2
    transport = np.einsum("nij,nkl->ikjl", maps, maps) / len(maps)
    transport = transport.reshape(size, size)
    assert abs(np.linalg.eigvals(transport)).max() < 1
    moments = np.linalg.solve(np.eye(size) - transport, noise.ravel())
    return moments.reshape(2 * dim, 2 * dim)


AXES = 30 * np.array([[1.0, 0], [-1, 0], [0, 1], [0, -1]])
SKEWED = 30 * np.array([[2.0, 0], [-1, 1], [-1, -1]])
RARE = 20 * np.array([[9.0, 0]] + 9 * [[-1.0, 0]])


@pytest.mark.parametrize(
    ("errors", "curvatures", "replace"),
    [
        (AXES, [1.0, 1.0], True),
        (SKEWED, [1.0, 0.2], True),
        (RARE, [1.0, 1.0], True),
        (SKEWED, [1.0, 0.2], False),
    ],
)
def test_step_rule_keeps_every_variance_in_the_band_of_the_theorem(
    errors, curvatures, replace
):
    n_data, friction = len(errors), 0.7
    model = quadratic(np.diag(curvatures), errors)
    batches = np.array(list(itertools.product(range(n_data), repeat=4)))
    factor = 1.0
    if not replace:
        batches = batches[
            (batches[:, 0] != batches[:, 1]) & (batches[:, 2] != batches[:, 3])
        ]
        factor = 1 - 4 / (2 * n_data)
    measure = jax.vmap(
        lambda indices: directional.noise_eigenvalues(
            model.batch(jnp.zeros(2), indices), factor
        )
    )
    eigenvalues = jax.jit(measure)(batches)
    step_size, _ = directional.largest_step(
        max(curvatures), eigenvalues, friction
    )
    kernel = steps.directional(model, variance_factor=factor)
    moments = second_moments(kernel, 2, batches, step_size, friction)
    root = np.diag(np.sqrt(curvatures))
    ratios = np.linalg.eigvalsh(root @ moments[:2, :2] @ root)
    heats = np.linalg.eigvalsh(moments[2:, 2:])
    assert 0.841 <= ratios[0] <= ratios[1] <= 1.146
    assert 0.841 <= heats[0] <= heats[1] <= 1.363


# --- The start ---------------------------------------------------------------

KEY = jax.random.key(3)


@pytest.mark.parametrize(
    ("n_data", "is_default_start", "phase_length", "n_descent", "expected"),
    [
        (10_010, True, None, None, (1252, 5008)),
        (40, True, None, None, (1000, 4000)),
        (10_010, False, None, None, (1252, 0)),
        (40, True, 30, None, (30, 120)),
        (40, True, 30, 0, (30, 0)),
        (40, False, None, 7, (1000, 7)),
    ],
)
def test_lengths_left_open_follow_from_the_number_of_data(
    n_data, is_default_start, phase_length, n_descent, expected
):
    lengths = directional._lengths(
        n_data, 4, is_default_start, phase_length, n_descent
    )
    assert lengths == expected


def test_chains_start_near_the_center_of_the_prior_or_where_the_user_wants():
    model = quadratic(np.eye(3), np.zeros((4, 3)))
    options = {"batch_size": 4, "n_phases": 0, "phase_length": 1}
    own = np.arange(6.0).reshape(2, 3)
    found = directional.warm_up(model, KEY, n_chains=2, start=own, **options)
    np.testing.assert_array_equal(found.states.position, own)
    found = directional.warm_up(
        model, KEY, n_chains=2000, n_descent=0, **options
    )
    # The standard error is 0.9% of the value.
    assert found.states.position.std() == pytest.approx(0.1, rel=0.036)


def standardized(rng, n_data, dim):
    rows = rng.standard_normal((n_data, dim))
    return (rows - rows.mean(0)) / rows.std(0)


def log_link():
    """Poisson regression whose rates vary by several orders of magnitude."""
    rng = np.random.default_rng(15)
    rows = standardized(rng, 20_000, 10)
    counts = rng.poisson(np.exp(rows @ rng.standard_normal(10) / 2))
    return fast_regression.poisson(rows, counts)


def straight_line():
    rng = np.random.default_rng(16)
    rows = standardized(rng, 20_000, 10)
    responses = rows @ rng.standard_normal(10) + rng.standard_normal(20_000)
    return fast_regression.linear(rows, responses)


def rare_features():
    """Logistic regression on three categories with 100 levels each."""
    rng = np.random.default_rng(17)
    levels = rng.integers(100, size=(20_000, 3)) + [0, 100, 200]
    effects = 1 + rng.standard_normal(300) / 2
    rows = np.zeros((20_000, 300))
    np.put_along_axis(rows, levels, 1.0, 1)
    chances = 1 / (1 + np.exp(-effects[levels].sum(1)))
    labels = rng.random(20_000) < chances
    return fast_regression.logistic(rows, labels)


def laplace(model):
    """Find the mode, and the matrix that measures distances from it.

    The matrix maps a difference of positions to its components along the
    principal axes of the posterior, in posterior standard deviations.
    """
    gradient = jax.jit(jax.grad(model.loss))
    hessian = jax.jit(jax.hessian(model.loss))
    mode = np.zeros(model.dim)
    for _ in range(50):
        change = np.linalg.solve(hessian(mode), gradient(mode))
        mode -= change / max(1, abs(change).max())
    assert abs(change).max() < 1e-12
    curvatures, axes = np.linalg.eigh(hessian(mode))
    return mode, axes * np.sqrt(curvatures)


def test_descent_reaches_the_bulk_with_rare_features():
    # With a short memory of the squared scores every rare feature would move
    # by the sign of its score, and the chains would end 50 deviations away.
    model = rare_features()
    mode, scale = laplace(model)
    key = jax.random.key(20)
    start = chains.start_positions(model, key, 4, scale=0.1)
    assert (abs((start - mode) @ scale).max(1) > 60).all()
    last = chains.descend(model, key, start, batch_size=16, n_steps=4000)
    assert (abs((last - mode) @ scale).max(1) < 12).all()


@pytest.mark.parametrize(
    ("build", "tolerance"), [(log_link, 0.25), (straight_line, 0.1)]
)
def test_default_warm_up_finds_the_step_and_the_bulk(build, tolerance):
    model = build()
    mode, scale = laplace(model)
    key, options = jax.random.key(20), {"batch_size": 16, "n_chains": 12}
    descended = directional.warm_up(
        model, key, n_phases=0, phase_length=1, n_descent=4000, **options
    )
    distances = abs((descended.states.position - mode) @ scale).max(1)
    assert (distances < 12).all()
    found = directional.warm_up(model, key, **options)
    distances = abs((found.states.position - mode) @ scale).max(1)
    assert (distances < 5).all()
    best = directional.warm_up(model, key, start=mode, **options)
    assert found.params.step_size == pytest.approx(
        best.params.step_size, rel=tolerance
    )


def many_parameters():
    """Poisson regression with 300 parameters and a predictor of variance 1."""
    rng = np.random.default_rng(0)
    rows = rng.normal(size=(2000, 300))
    effects = rng.normal(size=300) / np.sqrt(300)
    counts = rng.poisson(np.exp(rows @ effects))
    return fast_regression.poisson(rows, counts)


def test_descent_with_short_steps_brings_lost_chains_to_the_bulk():
    """A step of 0.03 per coordinate changes the predictor by several units.

    With an exponential link some chains then get lost.
    """
    model = many_parameters()
    options = {"batch_size": 32, "n_phases": 0, "phase_length": 16}
    found = directional.warm_up(model, KEY, n_descent=4000, **options)
    assert found.n_lost[0] > 0
    assert found.n_lost[1:] == (0,)
    # Two descents, the batches at rest and eleven products with the Hessian.
    assert found.cost == 4 * 32 * (2 * 4000 + 16) + 2 * 11 * 2000
    # In the bulk twice the loss above its minimum has the mean 300 and the
    # standard deviation (2 * 300)^(1/2) if the posterior is nearly normal.
    mode, _ = laplace(model)
    heights = jax.vmap(model.loss)(found.states.position) - model.loss(mode)
    assert (heights < 300 / 2 + 4 * math.sqrt(300 / 2)).all()
    result = directional.run(model, KEY, found, n_steps=16)
    lost = f"repeated, because {found.n_lost[0]} of 4 chains got lost"
    assert lost in str(result)
    assert "descent" not in [finding.name for finding in result.findings()]


def test_warm_up_without_lost_chains_makes_one_descent():
    """The positions are those of `chains.descend`, as in version 0.2.0."""
    model = straight_line()
    options = {"batch_size": 16, "n_phases": 0, "phase_length": 1}
    found = directional.warm_up(model, KEY, n_descent=500, **options)
    assert found.n_lost == (0,)
    keys = jax.random.split(KEY, 4)
    start = chains.start_positions(model, keys[0], 4, scale=0.1)
    key = jax.random.fold_in(KEY, 5)
    last = chains.descend(model, key, start, batch_size=16, n_steps=500)
    np.testing.assert_array_equal(found.states.position, last)
    own = directional.warm_up(model, KEY, start=start, **options)
    assert not own.n_lost


@pytest.mark.parametrize(
    ("first", "last", "lost"),
    [
        # With 10 parameters and 100 data the ends may differ by 45.
        ([100, 100, 100], [50, 95, 95.1], [False, False, True]),
        # A quarter of the way from the best start may be more.
        ([1000, 1200, 1100], [0, 250, 251], [False, False, True]),
        # All chains can get lost, and values can be undefined.
        ([100, 120], [146, 1e9], [True, True]),
        ([100, 120], [math.nan, 100], [True, False]),
        ([math.nan, math.nan], [math.nan, math.nan], [True, True]),
    ],
)
def test_chains_are_lost_if_they_end_far_above_the_best_one(first, last, lost):
    first, last = np.array(first, float), np.array(last, float)
    found = directional._find_lost(first, last, dim=10, n_data=100)
    np.testing.assert_array_equal(found, lost)


def two_wells(x, index):
    """Its wells are near 1 and -1, and the second one is 0.4 higher."""
    noise = 0.1 * (index - 49.5) / 100 * x[0]
    return (x[0] ** 2 - 1) ** 2 - 0.2 * x[0] + noise


def test_chains_that_get_lost_twice_give_a_warning_and_fail_a_check():
    model = core.from_losses(1, 100, two_wells)
    options = {"batch_size": 4, "n_phases": 1, "phase_length": 100}
    # The loss has a maximum at -0.05. Chains to the left of it go to the higher
    # well, which is 40 above the other one. Allowed are a quarter of the way
    # of 120, and 27.
    keys = jax.random.split(KEY, 6)
    start = chains.start_positions(model, keys[0], 8, scale=0.1)
    n_lost = int((start < -0.05).sum())
    assert 0 < n_lost < 8
    text = f"{n_lost} of 8 chains got lost"
    with pytest.warns(RuntimeWarning, match=rf"{text} .*\(n_descent\)"):
        found = directional.warm_up(model, KEY, n_chains=8, **options)
    assert found.n_lost == (n_lost, n_lost)
    result = directional.run(model, KEY, found, n_steps=100)
    finding = result.findings()[-1]
    assert finding[:3] == ("descent", text, False)
    assert "Chains got lost in the warm-up." in str(result)


# --- Whole runs --------------------------------------------------------------

SMALL = {"batch_size": 4, "n_chains": 3, "n_phases": 2, "phase_length": 100}


@pytest.fixture(scope="module")
def small():
    """A small regression and its warm-up, with the key that `sample` uses."""
    model = regression(np.random.default_rng(5), 3, 20, 5.0)[0]
    return model, directional.warm_up(model, jax.random.split(KEY)[0], **SMALL)


@pytest.mark.parametrize("curvature_data", [9, 6])
def test_cost_equals_the_gradients_that_a_counting_model_sees(curvature_data):
    model, batches, losses = counting(
        regression(np.random.default_rng(2), 3, 9, 5.0)[0]
    )
    result = directional.sample(
        model,
        KEY,
        n_steps=20,
        batch_size=4,
        n_chains=2,
        n_phases=4,
        phase_length=10,
        replace=False,
        curvature_data=curvature_data,
    )
    jax.effects_barrier()
    parts = [chosen for chosen in batches if len(chosen) != 4]
    n_batches = len(batches) - len(parts)
    # The descent has four times the length of a phase.
    assert n_batches == 2 * (4 * 10 + 5 * 10 + 20)
    # Each product with the Hessian differentiates a loss once and counts as two
    # gradients of its data. The comparison after the descent takes the loss of
    # both chains at the start and at the end. Values of the loss do not count.
    n_products, n_values = 11 + 3 * 2 + 11, 2 * 2
    if curvature_data == 9:
        assert (len(losses), len(parts)) == (n_values + n_products, 0)
    else:
        assert (len(losses), len(parts)) == (n_values, n_products)
        assert len(set(parts)) == 1
        assert len(set(parts[0])) == 6
    counted = 4 * n_batches + 2 * curvature_data * n_products
    assert result.cost == counted
    assert result.warm_up.cost == counted - 4 * 2 * 20


def test_all_chains_and_phases_draw_batches_of_their_own():
    model, batches, _ = counting(quadratic(np.eye(1), np.zeros((1_000, 1))))
    directional.sample(
        model,
        KEY,
        n_steps=5,
        batch_size=4,
        n_chains=2,
        start=np.zeros(1),
        n_phases=2,
        phase_length=5,
    )
    jax.effects_barrier()
    # Two equal ones among 40 independent batches have the probability 1e-9.
    assert len(batches) == 2 * (5 + 2 * 5 + 5)
    assert len(set(batches)) == len(batches)


def test_sample_equals_the_warm_up_followed_by_the_run(small):
    model, found = small
    options = {"n_steps": 300, "observe": lambda x: x[0], "thin": 5}
    result = directional.sample(model, KEY, **SMALL, **options)
    again = directional.run(model, jax.random.split(KEY)[1], found, n_steps=300)
    assert again.draws.shape == (3, 300, 3)
    np.testing.assert_array_equal(result.draws, again.draws[:, 4::5, 0])
    np.testing.assert_array_equal(result.states.position, again.draws[:, -1])
    assert result.cost == again.cost
    assert found.step_sizes[-1] == found.params.step_size
    assert len(found.step_sizes) == 3


@pytest.mark.parametrize(("n_phases", "n_products"), [(0, 11), (2, 24)])
def test_level_of_the_check_is_ten_times_the_largest_size(n_phases, n_products):
    model = regression(np.random.default_rng(4), 3, 20, 5.0)[0]
    # The last phase has a single step, so its largest size is the final one.
    found = directional.warm_up(
        model,
        jax.random.key(5),
        batch_size=4,
        n_phases=n_phases,
        phase_length=1,
    )
    position, velocity = found.states
    largest = (position**2 + velocity**2).sum(1).max()
    threshold = found.check.level * math.log(1 / found.params.step_size) ** 1.5
    assert threshold == pytest.approx(10 * largest, rel=1e-12)
    np.testing.assert_array_equal(found.check.home.position, position)
    np.testing.assert_array_equal(found.check.home.velocity, velocity)
    assert found.cost == 2 * n_products * 20 + 4 * (4 + n_phases + 1) * 4


def test_a_chain_from_far_away_is_restarted_and_reported(small):
    model, found = small
    far = found.states.position.at[2].add(1e3)
    moved = found._replace(states=found.states._replace(position=far))
    result = directional.run(model, jax.random.key(7), moved, n_steps=200)
    np.testing.assert_array_equal(result.restarts, [0, 0, 1])
    distance = abs(result.draws[2, 0] - found.states.position[2])
    assert distance.max() < 1
    assert "A chain has left the region of the warm-up" in str(result)
    unchecked = directional.run(
        model, jax.random.key(7), moved._replace(check=None), n_steps=200
    )
    np.testing.assert_array_equal(unchecked.restarts, 0)
    assert abs(unchecked.draws[2, 0]).max() > 500


def finished_run(n_lost=(0,), **changes):
    """A result without draws whose checks can be looked at one by one."""
    found = directional.WarmUp(
        states=None,
        params=steps.ThermostatParams(0.1, 0.7),
        check=None,
        batch_size=16,
        replace=True,
        cost=1,
        step_sizes=(0.1,),
        limit="cut",
        n_lost=n_lost,
    )
    return directional.Result(
        draws=(),
        cost=1,
        warm_up=found,
        states=None,
        thermometer=np.ones((1, 1)),
        excess=np.zeros((1, 1)),
        excess_limit=1.0,
        restarts=np.zeros(1, dtype=int),
        diverged=np.zeros(1, dtype=bool),
    )._replace(**changes)


@pytest.mark.parametrize(
    ("heat", "passed"),
    [(0.71, False), (0.72, True), (1.76, True), (1.77, False)],
)
def test_thermometer_fails_outside_the_band_of_the_theorem(heat, passed):
    result = finished_run(thermometer=np.array([[heat - 0.5, heat + 0.5]]))
    finding = result.findings()[0]
    assert (finding.name, finding.passed) == ("thermometer", passed)
    assert finding.value == f"{heat:.3f}, allowed 0.716 to 1.767"


def test_missing_thermometer_means_no_noise_unless_a_chain_has_diverged():
    result = finished_run(thermometer=np.full((1, 1), np.nan))
    finding = result.findings()[0]
    assert finding.value == "the batches have no noise"
    assert finding.passed
    result = result._replace(diverged=np.ones(1, dtype=bool))
    finding = result.findings()[0]
    assert finding.value == "nan, allowed 0.716 to 1.767"
    assert not finding.passed


@pytest.mark.parametrize(
    ("excess", "limit", "value", "verdict"),
    [
        # Mean 3, standard error (2/3)^(1/2) = 0.8165.
        ([[1.0, 3.0], [3.0, 5.0]], 3.0, "3 +- 0.8, limit 3", "ok"),
        ([[1.0, 3.0], [3.0, 5.0]], 2.99, "3 +- 0.8, limit 3", "not clear"),
        ([[1.0, 3.0], [3.0, 5.0]], 1e-3, "3 +- 0.8, limit 0.001", "not clear"),
        ([[3.0]], 3.1, "3 +- nan, limit 3.1", "ok"),
        ([[3.0]], 2.9, "3 +- nan, limit 2.9", "not clear"),
        ([[math.nan, 0.0]], 1.0, "nan +- nan, limit 1", "FAILED"),
        ([[math.inf]], 1.0, "inf +- nan, limit 1", "FAILED"),
    ],
)
def test_excess_above_its_limit_is_not_clear_and_fails_only_if_not_finite(
    excess, limit, value, verdict
):
    """The limit is a cautious one, so a larger mean can be harmless."""
    result = finished_run(excess=np.array(excess), excess_limit=limit)
    finding = result.findings()[1]
    assert finding[:2] == ("excess noise", value)
    assert (finding.passed, finding.is_clear) == {
        "ok": (True, True),
        "not clear": (True, False),
        "FAILED": (False, True),
    }[verdict]
    line = next(text for text in str(result).split("\n") if value in text)
    assert line.endswith(verdict)
    advice = "Repeat the run with half the step: directional.run("
    assert (advice in str(result)) == (verdict != "ok")


@pytest.mark.parametrize("factor", [1, 3])
def test_excess_is_not_clear_if_the_step_is_three_times_too_large(
    small, factor
):
    model, found = small
    params = found.params._replace(step_size=factor * found.params.step_size)
    result = directional.run(
        model, jax.random.key(8), found._replace(params=params), n_steps=2_000
    )
    assert result.excess_limit == pytest.approx(
        4 / 3 * 0.41 * math.tanh(0.35 * params.step_size), rel=1e-12
    )
    finding = next(f for f in result.findings() if f.name == "excess noise")
    assert finding.passed
    assert finding.is_clear == (factor == 1)
    assert ("3 times that of the warm-up" in str(result)) == (factor == 3)


def test_run_with_a_step_factor_uses_this_part_of_the_step(small):
    model, found = small
    params = found.params._replace(step_size=found.params.step_size / 2)
    expected = directional.run(
        model, jax.random.key(9), found._replace(params=params), n_steps=300
    )
    result = directional.run(
        model, jax.random.key(9), found, n_steps=300, step_factor=0.5
    )
    np.testing.assert_array_equal(result.draws, expected.draws)
    assert result.warm_up.params == params
    assert result.excess_limit == expected.excess_limit
    assert result.cost == expected.cost
    assert f"{params.step_size:.4g}, 0.5 times that of the" in str(result)


@pytest.mark.parametrize("factor", [0.0, 1.5, math.nan])
def test_a_wrong_step_factor_raises_an_error_that_names_it(small, factor):
    model, found = small
    with pytest.raises(ValueError, match=f"step_factor={factor}"):
        directional.run(model, KEY, found, n_steps=300, step_factor=factor)


def logistic_from_afar():
    """Its curvature is 18 at the start and about 900 near the mode."""
    rng = np.random.default_rng(0)
    rows = 8 * rng.standard_normal((60, 3))
    chances = 1 / (1 + np.exp(-rows @ rng.standard_normal(3) / 8))
    rows *= np.where(rng.random(60) < chances, -1, 1)[:, None]

    def datum_loss(x, index):
        return jax.nn.softplus(jnp.asarray(rows)[index] @ x) + x @ x / 120

    return core.from_losses(3, 60, datum_loss), np.full(3, 40.0)


def small_residuals():
    """The likelihood assumes ten times the errors that the responses have.

    The noise of the batches is then small, and the curvature is constant.
    """
    rng = np.random.default_rng(1)
    rows = 5 * rng.standard_normal((60, 5))
    targets = rows @ rng.standard_normal(5) + rng.standard_normal(60)

    def datum_loss(x, index):
        residual = jnp.asarray(targets)[index] - jnp.asarray(rows)[index] @ x
        return residual**2 / 200 + x @ x / 120

    return core.from_losses(5, 60, datum_loss), np.zeros(5)


@pytest.mark.parametrize("build", [logistic_from_afar, small_residuals])
def test_last_step_obeys_the_curvature_at_the_present_position(build):
    model, start = build()
    found = directional.warm_up(
        model, jax.random.key(12), batch_size=60, start=start, phase_length=300
    )
    hessian = jax.jit(jax.hessian(model.loss))
    curvatures = [
        np.linalg.eigvalsh(hessian(position))[-1]
        for position in (start, found.states.position[0])
    ]
    growth = curvatures[1] / curvatures[0]
    if build is logistic_from_afar:
        # With the step for the curvature at the start the motion is unstable.
        assert growth > 25
    else:
        assert growth == pytest.approx(1, rel=1e-12)
    assert found.limit == "curvature"
    # The power iteration never gives more than the largest curvature.
    turn = found.params.step_size * math.sqrt(curvatures[1])
    assert 0.4 * (1 - 1e-12) <= turn < 0.41
    result = directional.run(model, jax.random.key(13), found, n_steps=2_000)
    assert not result.diverged.any()
    assert not result.restarts.any()
    assert np.isfinite(result.draws).all()
    assert all(finding.passed for finding in result.findings()[3:])


def undefined_beyond_five(x, index):
    return (x @ x / 20 + 0.01 * index * x[0]) * jnp.where(x[0] < 5, 1, jnp.nan)


def test_an_undefined_loss_stops_the_warm_up_or_flags_the_chain():
    model = core.from_losses(2, 10, undefined_beyond_five)
    start = jnp.zeros((3, 2))
    options = {"batch_size": 4, "n_phases": 0, "phase_length": 20}
    with pytest.raises(FloatingPointError, match="finite noise in 67%"):
        directional.warm_up(
            model,
            jax.random.key(8),
            n_chains=3,
            start=start.at[1, 0].set(6.0),
            **options,
        )
    found = directional.warm_up(
        model, jax.random.key(8), n_chains=3, start=start, **options
    )
    bad = found.states.velocity.at[1, 0].set(jnp.nan)
    found = found._replace(states=found.states._replace(velocity=bad))
    result = directional.run(model, jax.random.key(9), found, n_steps=100)
    np.testing.assert_array_equal(result.diverged, [False, True, False])
    text = str(result)
    assert "2 of 3 chains" in text
    assert "Chains have diverged" in text
    assert "All checks were passed" not in text


def test_warm_up_can_be_used_by_another_sampler(small):
    model, found = small
    undamped = steps.directional(model, damped=False)
    _, trace = chains.run_chains(
        undamped,
        found.states,
        found.params,
        chains.batch_indices(model, found.batch_size),
        jax.random.key(11),
        2_000,
    )
    assert trace.cost == 3 * 4 * 2_000
    # Without the damping the noise heats the chain.
    assert trace.thermometer.mean() > 1.3


@pytest.mark.parametrize(
    ("options", "message"),
    [
        ({"batch_size": 5}, "batch_size=5"),
        ({"batch_size": 2}, "batch_size=2"),
        ({"friction": 0.0}, "friction=0.0"),
        ({"friction": math.nan}, "friction=nan"),
        ({"n_chains": 0}, "n_chains=0"),
        ({"n_descent": -1}, "n_descent=-1"),
        ({"n_phases": -1}, "n_phases=-1"),
        ({"phase_length": 0}, "phase_length=0"),
        ({"curvature_data": 0}, "curvature_data=0"),
        ({"start": np.zeros((3, 3))}, r"start .*\(4, 3\)"),
        ({"n_steps": 0}, "n_steps=0"),
        ({"thin": 7}, "thin=7"),
        ({"batch_size": 50, "replace": False}, "batch_size=50"),
    ],
)
def test_wrong_arguments_raise_an_error_that_names_them(options, message):
    model = regression(np.random.default_rng(7), 3, 20, 5.0)[0]
    options = {"n_steps": 300, **SMALL, "n_chains": 4, **options}
    with pytest.raises(ValueError, match=message):
        directional.sample(model, KEY, **options)


def test_a_step_above_one_has_no_restart_rule_and_gives_exact_variances():
    """Posterior standard deviations of 10 lead to the step 4.

    Version 0.2.0 raised an error after the warm-up. The rule that restarts a
    chain is not defined for such a step, but the motion does not need it.
    """
    model = quadratic(np.eye(2) / 100, np.zeros((4, 2)))
    options = {"batch_size": 4, "n_phases": 0, "phase_length": 1}
    result = directional.sample(
        model, KEY, n_steps=20_000, friction=0.07, **options
    )
    assert result.warm_up.params.step_size == pytest.approx(4)
    assert result.warm_up.limit == "curvature"
    assert result.warm_up.check is None
    text = str(result)
    assert "restart rule    none, it needs a step size below 1" in text
    assert "the batches have no noise" in text
    assert "All checks were passed" in text
    # A step without noise keeps x^2 / 100 + (1 - w^2 / 4) v^2 for w = 4 / 10,
    # and the refresh keeps E v^2 = 1. So E x^2 = 100 (1 - 0.4^2 / 4).
    squares = diagnostics.summary(result.draws**2)
    assert (abs(squares.mean - 96) < 4 * squares.error).all()
    assert (squares.error < 1.5).all()


@pytest.mark.parametrize(
    ("dim", "n_data", "information", "batch_size", "n_steps"),
    [(10, 300, 100.0, 16, 20_000), (30, 15, 8.0, 8, 40_000)],
)
def test_every_posterior_variance_is_in_the_band_from_the_default_start(
    dim, n_data, information, batch_size, n_steps
):
    model, precision, mean = regression(
        np.random.default_rng(0), dim, n_data, information
    )
    result = directional.sample(
        model,
        jax.random.key(1),
        n_steps=n_steps,
        batch_size=batch_size,
    )
    curvatures, axes = np.linalg.eigh(precision)
    scaled = (result.draws - mean) @ axes * np.sqrt(curvatures)
    centers = diagnostics.summary(scaled)
    ratios = diagnostics.summary(scaled**2)
    assert np.isfinite(ratios.error).all()
    assert (abs(centers.mean) < 4 * centers.error).all()
    # Inside of the band, even after four standard errors.
    assert (ratios.mean + 4 * ratios.error < 1.267).all()
    assert (ratios.mean - 4 * ratios.error > 0.716).all()
    text = str(result)
    assert "All checks were passed" in text
    assert "limited by the cut" in text
