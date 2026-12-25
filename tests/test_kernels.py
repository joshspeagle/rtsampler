# SPDX-License-Identifier: MIT
"""Properties that every kernel has, whatever it samples.

A kernel reports the number of gradients that it evaluates, its state holds all
that the next step needs, it keeps the floating-point type of its state, and it
does not hide a score that is not finite.
"""

from collections.abc import Callable
import functools
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
import logistic
import numpy as np
import pytest

from rtsampler import baselines
from rtsampler import core
from rtsampler import kicks
from rtsampler import steps

KEY = jax.random.key(21)
BATCH_SIZE = 6
LONGEST = 3
HOME = steps.ThermostatState(np.zeros(logistic.DIM), np.zeros(logistic.DIM))
THERMOSTAT = steps.ThermostatParams(0.1, 0.7)
NOSE_HOOVER = baselines.NoseHooverParams(0.1, 1.0)


class Case(NamedTuple):
    """A kernel with everything that a run needs.

    Attributes:
        build: Maps a model to the kernel.
        start: Maps a model and a position to the state.
        params: Parameters of the kernel.
        inputs: Maps the number of steps to the inputs of a run.
    """

    build: Callable[[core.Model], core.Step]
    start: Callable[[core.Model, jax.Array], Any]
    params: Any
    inputs: Callable[[int], Any]


def _indices(n_steps: int) -> jax.Array:
    """Draw one batch for each step."""
    return core.split_halves(KEY, n_steps, logistic.N_DATA, BATCH_SIZE)


def _lengths(n_steps: int) -> steps.TrajectoryInputs:
    """Draw trajectories of different lengths."""
    lengths = jax.random.randint(KEY, (n_steps,), 1, LONGEST + 1)
    return steps.TrajectoryInputs(lengths)


def _lengths_with_batches(n_steps: int) -> steps.TrajectoryInputs:
    """Draw trajectories of different lengths and their batches."""
    batches = _indices(n_steps * LONGEST).reshape(n_steps, LONGEST, BATCH_SIZE)
    return _lengths(n_steps)._replace(indices=batches)


def _with_direction(_: core.Model, x: jax.Array) -> steps.RayState:
    """Start a ray along the first axis."""
    return steps.RayState(x, jnp.zeros_like(x).at[0].set(1.0))


def _with_velocity(_: core.Model, x: jax.Array) -> steps.ThermostatState:
    """Start with a velocity of ones."""
    return steps.ThermostatState(x, jnp.ones_like(x))


def _with_friction(_: core.Model, x: jax.Array) -> baselines.NoseHooverState:
    """Start with a velocity of ones and the friction 1."""
    return baselines.NoseHooverState(x, jnp.ones_like(x), jnp.ones((), x.dtype))


def _bare(_: core.Model, x: jax.Array) -> jax.Array:
    """Start at a position without a velocity."""
    return x


def _trajectory_case(dynamics: str, test: bool, kind: str) -> Case:
    """Build a case with the full gradient in one of the schemes or batches."""
    build = functools.partial(steps.trajectory, dynamics=dynamics, test=test)
    params = steps.TrajectoryParams(0.1)
    if kind == "batches":
        build = functools.partial(build, full_gradient=False)
        return Case(build, _bare, params, _lengths_with_batches)
    start = steps.score_position if kind == "kdk" else _bare
    return Case(functools.partial(build, scheme=kind), start, params, _lengths)


CASES = {
    "ray": Case(
        steps.ray, _with_direction, steps.RayParams(0.1, 0.2), _indices
    ),
    "directional": Case(
        steps.directional, _with_velocity, THERMOSTAT, _indices
    ),
    "directional-undamped": Case(
        functools.partial(steps.directional, damped=False),
        _with_velocity,
        THERMOSTAT,
        _indices,
    ),
    "directional-with-rules": Case(
        functools.partial(
            steps.directional,
            check=steps.Check(1e3, HOME),
            safeguard=steps.Safeguard(HOME.position, 1e3),
        ),
        _with_velocity,
        THERMOSTAT,
        _indices,
    ),
    "sgld": Case(
        baselines.sgld, _bare, baselines.OverdampedParams(0.1), _indices
    ),
    "sghmc": Case(
        baselines.sghmc,
        _with_velocity,
        baselines.SghmcParams(0.1, 1.0, 0.3),
        _indices,
    ),
    "sgnht": Case(baselines.sgnht, _with_friction, NOSE_HOOVER, _indices),
    "mccadl": Case(baselines.mccadl, _with_friction, NOSE_HOOVER, _indices),
    "nogin": Case(baselines.nogin, _with_velocity, THERMOSTAT, _indices),
    "nc_sglm": Case(
        baselines.nc_sglm, _bare, baselines.OverdampedParams(0.1), _indices
    ),
    "tested-ray-dkd": _trajectory_case("constant_speed", True, "dkd"),
    "tested-ray-kdk": _trajectory_case("constant_speed", True, "kdk"),
    "tested-ray-batches": _trajectory_case("constant_speed", True, "batches"),
    "free-ray-batches": _trajectory_case("constant_speed", False, "batches"),
    "tested-hmc-dkd": _trajectory_case("hamiltonian", True, "dkd"),
    "free-hmc-kdk": _trajectory_case("hamiltonian", False, "kdk"),
}
every_kernel = pytest.mark.parametrize("name", list(CASES))


class _Counter:
    """Adds up the datum-gradients that a model evaluates."""

    def __init__(self) -> None:
        self.total = 0

    def add(self, number: int) -> None:
        """Count more gradients."""
        self.total += int(number)


def _counting_model(counter: _Counter) -> core.Model:
    """Build the logistic model with a counter in every gradient."""
    model = logistic.model()

    @jax.custom_vjp
    def loss(x: jax.Array) -> jax.Array:
        return model.loss(x)

    def forward(x: jax.Array) -> tuple[jax.Array, jax.Array]:
        return model.loss(x), x

    def backward(x: jax.Array, weight: jax.Array) -> tuple[jax.Array]:
        jax.debug.callback(counter.add, model.n_data)
        return (weight * jax.grad(model.loss)(x),)

    def batch(x: jax.Array, indices: jax.Array) -> core.Batch:
        jax.debug.callback(counter.add, indices.size)
        return model.batch(x, indices)

    loss.defvjp(forward, backward)
    return core.Model(model.dim, model.n_data, loss, batch)


def _iterate(
    case: Case, model: core.Model, state: Any, n_steps: int
) -> tuple[Any, list[core.Info]]:
    """Make a few steps one by one, which avoids compiling a loop."""
    step, inputs, infos = case.build(model), case.inputs(n_steps), []
    for index, key in enumerate(jax.random.split(KEY, n_steps)):
        one = jax.tree.map(lambda leaf, index=index: leaf[index], inputs)
        state, info = step(state, case.params, one, key)
        infos.append(info)
    return state, infos


@every_kernel
def test_reported_cost_equals_the_gradients_that_were_evaluated(
    name: str,
) -> None:
    case, counter = CASES[name], _Counter()
    model = _counting_model(counter)
    state = case.start(model, jnp.zeros(logistic.DIM))
    jax.effects_barrier()
    counter.total = 0

    _, infos = _iterate(case, model, state, 3)

    jax.effects_barrier()
    assert counter.total > 0
    assert sum(int(info.cost) for info in infos) == counter.total


@pytest.mark.parametrize("name", ["directional", "tested-ray-kdk", "sgnht"])
def test_run_in_two_parts_equals_the_run_in_one_part(name: str) -> None:
    """The kernels are pure functions, so a few types of states are enough."""
    case, model = CASES[name], logistic.model()
    step, state = case.build(model), case.start(model, jnp.zeros(logistic.DIM))
    inputs = case.inputs(20)
    halves = [
        jax.tree.map(lambda leaf, part=part: leaf[part], inputs)
        for part in (slice(10), slice(10, None))
    ]

    @jax.jit
    def advance(state: Any, inputs: Any, start: int) -> tuple[Any, core.Info]:
        return core.run(step, state, case.params, inputs, KEY, start=start)

    whole_end, whole = advance(state, inputs, 0)
    middle, first = advance(state, halves[0], 0)
    end, second = advance(middle, halves[1], 10)

    jax.tree.map(np.testing.assert_array_equal, end, whole_end)
    np.testing.assert_array_equal(
        jnp.concatenate([first.record, second.record]), whole.record
    )


@every_kernel
def test_float32_state_stays_float32_in_64_bit_mode(name: str) -> None:
    """The parameters and the model have 64 bits. Tracing shows the types."""
    case, model = CASES[name], logistic.model()
    params = jax.tree.map(jnp.float64, case.params)

    def advance(position: jax.Array) -> tuple[Any, core.Info]:
        state = case.start(model, position)
        return core.run(case.build(model), state, params, case.inputs(3), KEY)

    end, info = jax.eval_shape(advance, jnp.zeros(logistic.DIM, jnp.float32))

    assert {leaf.dtype for leaf in jax.tree.leaves(end)} == {np.dtype("f4")}
    assert info.record.dtype == jnp.float32


@every_kernel
def test_score_with_nan_becomes_visible(name: str) -> None:
    case, model = CASES[name], logistic.model()
    state = case.start(model, jnp.zeros(logistic.DIM))
    broken = core.Model(
        model.dim,
        model.n_data,
        lambda x: jnp.nan * model.loss(x),
        lambda x, indices: core.dense_batch(
            jnp.full((indices.size, model.dim), jnp.nan)
        ),
    )

    end, infos = _iterate(case, broken, state, 2)

    if name.startswith("tested"):
        # The Metropolis test rejects the trajectory, and W shows the reason.
        jax.tree.map(np.testing.assert_array_equal, end, state)
        assert all(jnp.isnan(info.diagnostic) for info in infos)
    else:
        assert jnp.isnan(infos[-1].record).all()


def test_step_without_a_score_moves_on_a_straight_line() -> None:
    """Without a force the kick is the identity, and nothing is NaN."""
    dim = 4
    flat = core.Model(
        dim,
        4,
        lambda _: jnp.zeros(()),
        lambda _, indices: core.dense_batch(jnp.zeros((indices.size, dim))),
    )
    direction = kicks.unit(jnp.ones(dim))

    end, info = steps.ray(flat)(
        steps.RayState(jnp.zeros(dim), direction),
        steps.RayParams(0.5, 0.0),
        jnp.zeros(4, int),
        KEY,
    )

    np.testing.assert_allclose(end.position, 0.5 * np.ones(dim), atol=1e-15)
    np.testing.assert_allclose(end.direction, direction, atol=1e-15)
    assert jnp.isnan(info.thermometer)
