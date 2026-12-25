# SPDX-License-Identifier: MIT
"""Kernels: one iteration of the two samplers.

`ray` and `trajectory` move at constant speed. A ray records every step and
gets its randomness from the noise of the batches and from partial refreshes. A
trajectory starts with a fresh velocity, records its end point, and can be
corrected by a Metropolis test. With Hamiltonian dynamics it is HMC.
`directional` has a Gaussian velocity and removes the heat of the batches by a
damping that it estimates from the same batch.

The step size of all kernels is the step h per coordinate. At constant speed
the velocity has the length sqrt(D), so one step has the arc length h sqrt(D).
A run keeps the floating-point type of its initial state.
"""

from collections.abc import Callable
import math
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp

from rtsampler import core
from rtsampler import kicks

Score = Callable[[jax.Array, jax.Array], jax.Array]
Push = Callable[[jax.Array, jax.Array], tuple[jax.Array, jax.Array]]
Integrator = Callable[..., tuple[Any, jax.Array]]


class RayState(NamedTuple):
    """A point that moves along a ray.

    Attributes:
        position: Parameters x, shape (D,).
        direction: Unit vector u, shape (D,).
    """

    position: jax.Array
    direction: jax.Array


class RayParams(NamedTuple):
    """Parameters of `ray`.

    Attributes:
        step_size: Step h per coordinate.
        refresh: Strength nu of the partial refresh after a step, 0 for none.
    """

    step_size: jax.Array | float
    refresh: jax.Array | float


class ScoredPosition(NamedTuple):
    """A position together with the score there.

    A trajectory that begins and ends with a kick needs the score at both ends.
    Its end is the start of the next trajectory, so keeping the score saves one
    gradient per trajectory.

    Attributes:
        position: Parameters x, shape (D,).
        score: The full score -grad L(x), shape (D,).
    """

    position: jax.Array
    score: jax.Array


class TrajectoryParams(NamedTuple):
    """Parameters of `trajectory`.

    Attributes:
        step_size: Step h per coordinate.
    """

    step_size: jax.Array | float


class TrajectoryInputs(NamedTuple):
    """Inputs of one iteration of `trajectory`.

    Attributes:
        n_steps: Number K of steps, an integer scalar.
        indices: Batch of each step, shape (K_max, B) with K_max >= K. None for
            a kernel that uses the full gradient.
    """

    n_steps: jax.Array | int
    indices: jax.Array | None = None


class ThermostatState(NamedTuple):
    """Position and velocity of a sampler with a Gaussian velocity.

    Attributes:
        position: Parameters x, shape (D,).
        velocity: Velocity v, shape (D,), standard normal in equilibrium.
    """

    position: jax.Array
    velocity: jax.Array


class ThermostatParams(NamedTuple):
    """Parameters of `directional`.

    Attributes:
        step_size: Step h per coordinate.
        friction: Friction gamma. A step keeps the part exp(-gamma h) of the
            velocity.
    """

    step_size: jax.Array | float
    friction: jax.Array | float


class Check(NamedTuple):
    """Rule that restarts a run which has moved very far away.

    A step begins at `home` instead of (x, v) if

        |x|^2 + |v|^2 > level * log(1 / h)^(3/2).

    The theorem "Second order for scores with unbounded derivatives" (Online
    Appendix 1 of the thermostat paper) describes the chain with this rule. It
    allows every positive level and every home, for steps h that are small
    enough and in any case below 1.

    Attributes:
        level: Constant in front of the logarithm.
        home: State from which the run continues.
    """

    level: jax.Array | float
    home: ThermostatState


class Safeguard(NamedTuple):
    """Rule that keeps a run in a ball around a point.

    The state after a step is (center, 0) if the midpoint of this step or of
    the next one is farther from the center than the radius. See the
    proposition "Runs of any length" (Online Appendix 2 of the thermostat
    paper).

    Attributes:
        center: Center of the ball, shape (D,).
        radius: Radius of the ball.
    """

    center: jax.Array
    radius: jax.Array | float


def ray(model: core.Model) -> core.Step:
    """Build the ray tracer that records every step.

    One step is half a drift, the exact kick by the score of a batch at the
    midpoint, half a drift, and a partial refresh of the direction. See the
    algorithm "A trajectory of the ray tracer" of the ray tracer paper.
    `raytrace.choose_settings` chooses the parameters.

    Args:
        model: The posterior, with at least two parameters.

    Returns:
        The kernel. Its state is a `RayState`, its parameters are `RayParams`,
        and its inputs are the indices of a batch, shape (B,). The thermometer
        compares two halves of the size B // 2, so the kernel raises a
        ValueError for B = 1.

    Raises:
        ValueError: If the model has fewer than two parameters.
    """
    speed = _speed(model.dim)

    def step(
        state: RayState, params: RayParams, indices: jax.Array, key: jax.Array
    ) -> tuple[RayState, core.Info]:
        batch_size = _batch_size(indices)
        arc = speed * jnp.asarray(params.step_size, state.position.dtype)
        position = state.position + arc / 2 * state.direction
        batch = model.batch(position, indices)
        reading = kicks.thermometer(batch, speed * state.direction)
        impulse = arc / (model.dim - 1) * kicks.mean_score(batch)
        direction, _ = kicks.kick(state.direction, impulse)
        position = position + arc / 2 * direction
        direction = kicks.partial_refresh(key, direction, params.refresh)
        info = core.Info(position, batch_size, reading)
        return RayState(position, direction), info

    return step


def trajectory(
    model: core.Model,
    *,
    dynamics: str = "constant_speed",
    scheme: str = "dkd",
    test: bool = True,
    full_gradient: bool = True,
) -> core.Step:
    """Build a kernel that makes K steps from a fresh velocity.

    With the test the end point x_K is accepted with the probability
    min(1, exp(-W)), and the posterior is exact at every step size (theorem "A
    test with full gradients" of the ray tracer paper). The energy error W is
    L(x_K) - L(x_0) plus the work of the kicks, which is (D - 1) log Z for a
    kick at constant speed and the change of |v|^2 / 2 for Hamiltonian dynamics.
    The test also corrects trajectories with batches, because the batches do not
    depend on the state and are as likely in the reverse order.

    The velocity and W have JAX's default floating-point type, also if the
    model is evaluated in lower precision.

    Args:
        model: The posterior.
        dynamics: "constant_speed" for ray tracing, "hamiltonian" for a
            Gaussian velocity and additive kicks.
        scheme: "dkd" for half a drift, a kick and half a drift, "kdk" for half
            a kick, a drift and half a kick.
        test: Whether to apply the Metropolis test.
        full_gradient: Whether a kick uses all data or a batch of the inputs.

    Returns:
        The kernel. Its state is the position, shape (D,), for "dkd", and a
        `ScoredPosition` for "kdk", which `score_position` creates. Its
        parameters are `TrajectoryParams` and its inputs `TrajectoryInputs`.
        The record is the position after the test, and the diagnostic is W
        before the test. W is NaN for batches without the test, because it
        needs the loss of all data. Both schemes evaluate one score per step.
        The cost counts these gradients, not the values of the loss. The kernel
        raises a RuntimeError if it has a test and JAX is not in 64-bit mode,
        and a TypeError for a state of the other scheme.

    Raises:
        ValueError: If `dynamics` or `scheme` is unknown, if "kdk" is combined
            with batches, or if a ray has fewer than two parameters.
    """
    if scheme not in ("dkd", "kdk"):
        raise ValueError(f"scheme must be 'dkd' or 'kdk': {scheme=}")
    if scheme == "kdk" and not full_gradient:
        raise ValueError(f"'kdk' needs the full gradient: {full_gradient=}")
    draw, push = _dynamics(dynamics, model.dim)
    integrate: Integrator = (
        _drift_kick_drift if scheme == "dkd" else _kick_drift_kick
    )

    def step(
        state: Any,
        params: TrajectoryParams,
        inputs: TrajectoryInputs,
        key: jax.Array,
    ) -> tuple[Any, core.Info]:
        if test:
            _require_64_bits()
        if (scheme == "kdk") != isinstance(state, ScoredPosition):
            raise TypeError(f"wrong state for {scheme=}: {type(state)=}")
        velocity_key, test_key = jax.random.split(key)
        score, cost_per_score = _score(model, inputs, full_gradient)
        step_size = jnp.asarray(params.step_size, float)
        end, work = integrate(
            state, draw(velocity_key), step_size, inputs.n_steps, score, push
        )
        error = jnp.asarray(jnp.nan)
        if test or full_gradient:
            error = work + (_energy(model, end) - _energy(model, state))
        if test:
            # P(error < E) = min(1, exp(-error)) for a standard exponential E.
            accepted = error < jax.random.exponential(test_key)
            end = _replace_if(accepted, end, state)
        if inputs.indices is not None and not full_gradient:
            # An index beyond the last batch would repeat that batch silently.
            enough = inputs.n_steps <= inputs.indices.shape[0]
            end = jnp.where(enough, end, jnp.nan)
        cost = inputs.n_steps * cost_per_score
        return end, core.Info(_position(end), cost, diagnostic=error)

    return step


def score_position(model: core.Model, position: jax.Array) -> ScoredPosition:
    """Create the state of a trajectory that begins with a kick.

    Args:
        model: The posterior. The function evaluates its full gradient once, at
            the cost of N datum-gradients.
        position: Parameters x, shape (D,).

    Returns:
        The position with its score.
    """
    return ScoredPosition(position, -jax.grad(model.loss)(position))


def directional(
    model: core.Model,
    *,
    damped: bool = True,
    variance_factor: float = 1.0,
    check: Check | None = None,
    safeguard: Safeguard | None = None,
) -> core.Step:
    """Build the directional thermostat.

    One step is half a drift, the damping of the velocity and the kick by the
    score of a batch at the midpoint, half a drift, and a refresh of the
    velocity with the friction gamma. The damping removes on average the heat
    that the noise of the batch adds. See the algorithm "One step of the
    directional thermostat" of the thermostat paper and `kicks.damping_weights`.

    Args:
        model: The posterior.
        damped: Whether to damp. Without damping the kick is v + h g, which is
            the right choice for passes through the data in random order if an
            epoch is short (proposition "Shuffled epochs" of the thermostat
            paper).
        variance_factor: Variance of the noise relative to independent draws,
            1 - B / (2 N) for halves without repeated data, see
            `core.split_halves`.
        check: Rule that restarts a run from far away, or None.
        safeguard: Rule that keeps the run in a ball, or None.

    Returns:
        The kernel. Its state is a `ThermostatState`, its parameters are
        `ThermostatParams`, and its inputs are the indices of a batch, shape
        (B,). The diagnostic is the excess over the cap, the mean over the two
        halves of max(largest eigenvalue - 3/2, 0). The kernel raises a
        ValueError for B = 1, and with damping unless B is even and at least 4.
    """

    def step(
        state: ThermostatState,
        params: ThermostatParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[ThermostatState, core.Info]:
        batch_size = _batch_size(indices)
        dtype = state.position.dtype
        step_size = jnp.asarray(params.step_size, dtype)
        if check is not None:
            acts = check_acts(check, state, step_size)
            state = _replace_if(acts, check.home, state)

        midpoint = state.position + step_size / 2 * state.velocity
        batch = model.batch(midpoint, indices)
        weights = jnp.full(batch_size, step_size / batch_size)
        excess = jnp.zeros((), dtype)
        if damped:
            projections = batch.mv(state.velocity)
            reading = kicks.thermometer_from_products(batch, projections)
            damping, tops = kicks.damping_weights(
                batch, projections, step_size, variance_factor
            )
            weights = weights + damping
            excess = jnp.maximum(tops - kicks.CUT, 0.0).mean()
        else:
            reading = kicks.thermometer(batch, state.velocity)
        velocity = state.velocity + batch.rmv(weights).astype(dtype)
        position = midpoint + step_size / 2 * velocity
        velocity = _refresh(key, velocity, step_size * params.friction)
        state = ThermostatState(position, velocity)

        if safeguard is not None:
            acts = _leaves(safeguard, midpoint, state, step_size)
            home = ThermostatState(safeguard.center, jnp.zeros(model.dim))
            state = _replace_if(acts, home, state)
        return state, core.Info(state.position, batch_size, reading, excess)

    return step


def check_acts(
    check: Check, state: ThermostatState, step_size: jax.Array | float
) -> jax.Array:
    """Tell whether the check replaces a state at the beginning of a step.

    Args:
        check: The rule.
        state: State before the step.
        step_size: Step h < 1.

    Returns:
        A boolean scalar. It is False for a state with NaN, which therefore
        stays visible.
    """
    size = state.position @ state.position + state.velocity @ state.velocity
    return size > check.level * jnp.log(1 / step_size) ** 1.5


def _leaves(
    safeguard: Safeguard,
    midpoint: jax.Array,
    state: ThermostatState,
    step_size: jax.Array,
) -> jax.Array:
    """Tell whether this midpoint or the next one is outside of the ball."""
    following = state.position + step_size / 2 * state.velocity
    offsets = jnp.stack([midpoint, following]) - safeguard.center
    return (jnp.linalg.norm(offsets, axis=1) > safeguard.radius).any()


def _replace_if(condition: jax.Array, new: Any, old: Any) -> Any:
    """Choose between two states, in the floating-point type of the old one."""

    def choose(new_leaf: jax.Array, old_leaf: jax.Array) -> jax.Array:
        return jnp.where(
            condition, jnp.asarray(new_leaf, old_leaf.dtype), old_leaf
        )

    return jax.tree.map(choose, new, old)


def _refresh(
    key: jax.Array, velocity: jax.Array, friction_time: jax.Array
) -> jax.Array:
    """Relax a velocity toward the standard normal law, exactly.

    Args:
        key: Random key.
        velocity: Velocity, shape (D,).
        friction_time: The product gamma h.

    Returns:
        exp(-gamma h) v + sqrt(1 - exp(-2 gamma h)) xi, shape (D,).
    """
    dtype = velocity.dtype
    friction_time = jnp.asarray(friction_time, dtype)
    noise = jax.random.normal(key, velocity.shape, dtype)
    spread = jnp.sqrt(-jnp.expm1(-2 * friction_time))
    return jnp.exp(-friction_time) * velocity + spread * noise


def _speed(dim: int) -> float:
    """Return the length sqrt(D) of the velocity at constant speed."""
    if dim < 2:
        raise ValueError(f"a ray needs at least two parameters: {dim=}")
    return math.sqrt(dim)


def _batch_size(indices: jax.Array) -> int:
    """Return the size B of a batch that has two halves of the size B // 2."""
    batch_size = indices.shape[0]
    if batch_size < 2:
        raise ValueError(f"need at least two data: {batch_size=}")
    return batch_size


def _dynamics(
    name: str, dim: int
) -> tuple[Callable[[jax.Array], jax.Array], Push]:
    """Choose the law of the velocity and the kick.

    Args:
        name: "constant_speed" or "hamiltonian".
        dim: Number D of parameters.

    Returns:
        A function that draws a velocity from a key, and a function that maps
        a velocity and an impulse h s to the new velocity and the work.
    """

    def draw_gaussian(key: jax.Array) -> jax.Array:
        return jax.random.normal(key, (dim,))

    if name == "hamiltonian":
        return draw_gaussian, _push_gaussian
    if name != "constant_speed":
        raise ValueError(
            "dynamics must be 'constant_speed' or 'hamiltonian': "
            f"dynamics={name!r}"
        )
    speed = _speed(dim)

    def draw_uniform(key: jax.Array) -> jax.Array:
        return speed * kicks.unit(draw_gaussian(key))

    def push_exactly(
        velocity: jax.Array, impulse: jax.Array
    ) -> tuple[jax.Array, jax.Array]:
        direction, log_z = kicks.kick(
            velocity / speed, speed / (dim - 1) * impulse
        )
        return speed * direction, (dim - 1) * log_z

    return draw_uniform, push_exactly


def _push_gaussian(
    velocity: jax.Array, impulse: jax.Array
) -> tuple[jax.Array, jax.Array]:
    """Add the impulse. The work is the change of |v|^2 / 2."""
    return velocity + impulse, impulse @ (velocity + impulse / 2)


def _score(
    model: core.Model, inputs: TrajectoryInputs, full_gradient: bool
) -> tuple[Score, int]:
    """Choose the score in a step and its cost in datum-gradients."""
    if full_gradient:
        gradient = jax.grad(model.loss)
        return lambda position, _: -gradient(position), model.n_data
    if inputs.indices is None:
        raise ValueError(f"batches need indices: {inputs.indices=}")
    indices = jnp.asarray(inputs.indices)

    def score(position: jax.Array, index: jax.Array) -> jax.Array:
        return kicks.mean_score(model.batch(position, indices[index]))

    return score, indices.shape[1]


def _position(state: Any) -> jax.Array:
    """Return the position of a trajectory with or without a stored score."""
    return state.position if isinstance(state, ScoredPosition) else state


def _energy(model: core.Model, state: Any) -> jax.Array:
    """Evaluate the loss and convert it before two values are subtracted."""
    return jnp.asarray(model.loss(_position(state)), float)


def _require_64_bits() -> None:
    """Raise an error if energies would be rounded to 32 bits."""
    if jnp.result_type(float) != jnp.float64:
        raise RuntimeError(
            "the Metropolis test needs 64-bit mode, call "
            "jax.config.update('jax_enable_x64', True)"
        )


def _drift(
    position: jax.Array, velocity: jax.Array, time: jax.Array
) -> jax.Array:
    """Move on a straight line. The position keeps its type."""
    return (position + time * velocity).astype(position.dtype)


def _drift_kick_drift(
    state: jax.Array,
    velocity: jax.Array,
    step_size: jax.Array,
    n_steps: jax.Array | int,
    score: Score,
    push: Push,
) -> tuple[jax.Array, jax.Array]:
    """Make K steps with one kick each, at their midpoints.

    Args:
        state: Start x_0, shape (D,).
        velocity: Velocity at the start, shape (D,).
        step_size: Step h.
        n_steps: Number K of steps.
        score: Maps a position and the number of the step to the score.
        push: Maps a velocity and an impulse to the new velocity and the work.

    Returns:
        The end point, shape (D,), and the work of all kicks.
    """

    def body(index: jax.Array, carry: Any) -> Any:
        position, velocity, work = carry
        position = _drift(position, velocity, step_size / 2)
        velocity, gain = push(velocity, step_size * score(position, index))
        position = _drift(position, velocity, step_size / 2)
        return position, velocity, work + gain

    start = (state, velocity, jnp.zeros(()))
    position, _, work = jax.lax.fori_loop(0, n_steps, body, start)
    return position, work


def _kick_drift_kick(
    state: ScoredPosition,
    velocity: jax.Array,
    step_size: jax.Array,
    n_steps: jax.Array | int,
    score: Score,
    push: Push,
) -> tuple[ScoredPosition, jax.Array]:
    """Make K steps with half kicks at both ends of each.

    Two half kicks at the same point equal one full kick, so every step
    evaluates one score, at its end. The arguments and the results are those of
    `_drift_kick_drift`, but the state contains the score.
    """

    def body(index: jax.Array, carry: Any) -> Any:
        state, velocity, work = carry
        position = _drift(state.position, velocity, step_size)
        state = ScoredPosition(position, score(position, index))
        part = jnp.where(index == n_steps - 1, 0.5, 1.0)
        velocity, gain = push(velocity, part * step_size * state.score)
        return state, velocity, work + gain

    velocity, work = push(velocity, step_size / 2 * state.score)
    start = (state, velocity, work)
    state, _, work = jax.lax.fori_loop(0, n_steps, body, start)
    return state, work
