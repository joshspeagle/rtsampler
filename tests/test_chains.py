# SPDX-License-Identifier: MIT
import functools

import jax
import jax.numpy as jnp
import numpy as np
import pytest

from rtsampler import chains
from rtsampler import core


def walk(state, params, scale, key):
    """Autoregression whose thermometer has gaps."""
    noise = jax.random.normal(key, state.shape)
    state = 0.9 * state + params * scale * noise
    reading = jnp.where(abs(noise[0]) < 1, state[0], jnp.nan)
    return state, core.Info(state, 3, reading, state[1])


def expensive(state, params, scale, key):
    return state, core.Info(state, 2_000_000_000)


def square_and_both(position):
    return {"square": position @ position, "both": position}


def constant_inputs(key, n_steps):
    return jnp.ones(n_steps)


def random_inputs(key, n_steps):
    return jax.random.uniform(key, (n_steps,))


START = jnp.zeros((3, 2))
KEY = jax.random.key(0)


def test_blocks_do_not_change_a_run_with_the_same_inputs():
    one_block = chains.run_chains(walk, START, 0.5, constant_inputs, KEY, 60)
    many_blocks = chains.run_chains(
        walk, START, 0.5, constant_inputs, KEY, 60, block_length=7
    )
    np.testing.assert_array_equal(one_block[0], many_blocks[0])
    np.testing.assert_array_equal(one_block[1].draws, many_blocks[1].draws)
    assert one_block[1].thermometer.shape == (3, 1)
    assert many_blocks[1].thermometer.shape == (3, 9)


def test_run_equals_core_run_for_every_chain_and_block():
    states, trace = chains.run_chains(
        walk, START, 0.5, random_inputs, KEY, 25, block_length=10
    )
    run = jax.jit(functools.partial(core.run, walk))
    for chain, chain_key in enumerate(jax.random.split(KEY, 3)):
        step_key, input_key = jax.random.split(chain_key)
        state, start = START[chain], 0
        for block, length in enumerate((10, 10, 5)):
            inputs = random_inputs(jax.random.fold_in(input_key, block), length)
            state, info = run(state, 0.5, inputs, step_key, start)
            kept = trace.draws[chain, start : start + length]
            np.testing.assert_array_equal(kept, info.record)
            readings = np.asarray(info.thermometer)
            assert trace.thermometer[chain, block] == pytest.approx(
                readings[~np.isnan(readings)].mean(), rel=1e-14
            )
            assert trace.diagnostic[chain, block] == pytest.approx(
                info.diagnostic.mean(), rel=1e-14
            )
            start += length
        np.testing.assert_array_equal(states[chain], state)
    assert trace.cost == 3 * 3 * 25


def test_thinning_keeps_the_last_value_or_the_average():
    full = chains.run_chains(walk, START, 0.5, constant_inputs, KEY, 60)[1]
    groups = full.draws.reshape(3, 15, 4, 2)
    options = {"thin": 4, "block_length": 10}
    last = chains.run_chains(
        walk, START, 0.5, constant_inputs, KEY, 60, **options
    )[1]
    np.testing.assert_array_equal(last.draws, groups[:, :, -1])
    mean = chains.run_chains(
        walk, START, 0.5, constant_inputs, KEY, 60, average=True, **options
    )[1]
    np.testing.assert_allclose(mean.draws, groups.mean(2), rtol=1e-13)
    assert last.cost == mean.cost == full.cost


def test_observations_can_be_a_dictionary_of_arrays():
    trace = chains.run_chains(
        walk, START, 0.5, constant_inputs, KEY, 12, observe=square_and_both
    )[1]
    assert trace.draws["square"].shape == (3, 12)
    np.testing.assert_allclose(
        trace.draws["square"], (trace.draws["both"] ** 2).sum(-1)
    )


def test_costs_do_not_overflow_without_64_bit_mode():
    with jax.enable_x64(False):
        trace = chains.run_chains(
            expensive,
            jnp.zeros((3, 2)),
            None,
            constant_inputs,
            jax.random.key(0),
            20,
        )[1]
    assert trace.cost == 3 * 20 * 2_000_000_000


@pytest.mark.parametrize("value", [jnp.nan, jnp.inf])
def test_a_chain_that_leaves_the_finite_numbers_is_flagged(value):
    def explode(state, params, scale, key):
        state = state + 1
        return state, core.Info(jnp.where(state == 42, value, state), 1)

    # The last chain has the value in the second of three blocks only.
    start = jnp.array([0.0, 100.0, 25.0])
    trace = chains.run_chains(
        explode, start, None, constant_inputs, KEY, 30, block_length=10
    )[1]
    np.testing.assert_array_equal(trace.diverged, [False, False, True])


def accelerate(state, params, inputs, key):
    """Leave the position as it is, and lose the velocity where x > 3."""
    position, velocity = state
    velocity = jnp.where(position[0] > 3, jnp.inf, velocity)
    return (position, velocity), core.Info(position, 1)


def test_a_chain_is_flagged_if_only_its_state_leaves_the_finite_numbers():
    states = jnp.array([[1.0], [5.0]]), jnp.zeros((2, 1))
    trace = chains.run_chains(
        accelerate, states, None, constant_inputs, KEY, 2, block_length=2
    )[1]
    assert np.isfinite(trace.draws).all()
    np.testing.assert_array_equal(trace.diverged, [False, True])


def test_batch_indices_draw_from_all_data():
    model = core.Model(1, 7, None, None)
    inputs = chains.batch_indices(model, 4)
    drawn = inputs(KEY, 500)
    np.testing.assert_array_equal(
        drawn, core.independent_batches(KEY, 500, 7, 4)
    )
    halves = chains.batch_indices(model, 4, core.split_halves)(KEY, 500)
    assert (halves[:, 0] != halves[:, 1]).all()


@pytest.mark.parametrize(
    "options", [{"thin": 7}, {"thin": 0}, {"block_length": 0}]
)
def test_wrong_lengths_raise_an_error_that_names_them(options):
    with pytest.raises(ValueError, match=r"n_steps=20, thin=.*block_length="):
        chains.run_chains(walk, START, 0.5, constant_inputs, KEY, 20, **options)


def test_start_positions_are_prior_draws_or_those_of_the_user():
    model = core.Model(3, 7, None, None)
    drawn = chains.start_positions(model, KEY, 20_000)
    assert drawn.shape == (20_000, 3)
    np.testing.assert_allclose(jnp.cov(drawn.T), np.eye(3), atol=0.04)
    np.testing.assert_allclose(drawn.mean(0), 0, atol=0.03)
    smaller = chains.start_positions(model, KEY, 20_000, scale=0.25)
    np.testing.assert_allclose(smaller, drawn / 4, rtol=1e-15)
    same = chains.start_positions(model, KEY, 2, [1, 2, 3])
    np.testing.assert_array_equal(same, [[1.0, 2, 3], [1, 2, 3]])
    assert same.dtype == jnp.float64
    own = np.arange(6, dtype=np.float32).reshape(2, 3)
    kept = chains.start_positions(model, KEY, 2, own)
    np.testing.assert_array_equal(kept, own)
    assert kept.dtype == jnp.float32


def test_wrong_start_positions_raise_an_error_that_names_them():
    model = core.Model(3, 7, None, None)
    with pytest.raises(ValueError, match=r"start .* \(2, 3\).*\(3, 2\)"):
        chains.start_positions(model, KEY, 2, np.zeros((3, 2)))
    with pytest.raises(ValueError, match="n_chains=0"):
        chains.start_positions(model, KEY, 0)


def adam(curvatures, position, n_steps, max_length=np.inf):
    """Minimize a quadratic with exact gradients. The optimizer written out."""
    first = second = np.zeros_like(position)
    for k in range(1, n_steps + 1):
        gradient = curvatures * position
        first = 0.9 * first + 0.1 * gradient
        second = 0.999 * second + 0.001 * gradient**2
        size = np.sqrt(second / (1 - 0.999**k)) + 1e-8
        rate = 0.03 * (0.001 / 0.03) ** ((k - 1) / n_steps)
        change = rate * first / (1 - 0.9**k) / size
        change *= min(1, max_length / np.linalg.norm(change))
        position = position - change
    return position


def equal_data(curvatures):
    """Quadratic loss whose data are all the same, so batches have no noise."""
    return core.from_losses(
        len(curvatures), 40, lambda x, _: (curvatures * x**2).sum() / 80
    )


@pytest.mark.parametrize("limit", [None, 0.02, 1.0])
def test_descent_takes_the_steps_of_adam_up_to_the_largest_length(limit):
    # The third gradient is about 1e-8, and the last one is exactly zero.
    curvatures = np.array([1e4, 1.0, 1e-8, 0.0])
    starts = np.array([[0.02, -3.0, 1.0, 2.0], [0.5, 0.01, -2.0, 0.0]])
    last = chains.descend(
        equal_data(curvatures),
        KEY,
        jnp.asarray(starts),
        batch_size=3,
        n_steps=30,
        max_length=limit,
    )
    longest = 0.02 if limit == 0.02 else np.inf
    expected = [adam(curvatures, start, 30, longest) for start in starts]
    np.testing.assert_allclose(last, expected, rtol=1e-12)
    np.testing.assert_array_equal(last[:, 3], [2.0, 0.0])


def test_descent_ends_at_the_minimum_in_single_precision_too():
    curvatures = np.array([1e6, 1e2, 1.0], dtype=np.float32)
    starts = jnp.array([[3.0, -3.0, 3.0], [0.1, 0.0, -1.0]], "float32")
    # This is the shortest descent that `directional.warm_up` makes by default.
    last = chains.descend(
        equal_data(curvatures), KEY, starts, batch_size=4, n_steps=4000
    )
    assert last.dtype == jnp.float32
    np.testing.assert_allclose(last, 0, atol=1e-12)


def test_chains_of_a_descent_have_batches_of_their_own():
    model = core.from_losses(1, 10, lambda x, i: ((x - i) ** 2).sum() / 20)
    last = chains.descend(
        model, KEY, jnp.zeros((3, 1)), batch_size=2, n_steps=100
    )
    assert len(np.unique(last)) == 3
    with pytest.raises(ValueError, match="n_steps=0"):
        chains.descend(model, KEY, jnp.zeros((3, 1)), batch_size=2, n_steps=0)


def pass_key(state, params, inputs, key):
    return key, core.Info(jnp.zeros(2), 1, 1.0, 2.0)


def test_a_run_can_keep_nothing_and_have_a_random_key_as_state():
    keys = jax.random.split(KEY, 3)
    states, trace = chains.run_chains(
        pass_key, keys, None, constant_inputs, KEY, 20, observe=lambda _: ()
    )
    assert not trace.draws
    assert trace.cost == 60
    assert not trace.diverged.any()
    assert states.shape == (3,)
