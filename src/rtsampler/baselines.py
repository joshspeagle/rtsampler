# SPDX-License-Identifier: MIT
"""Published samplers for mini-batches, with which the papers compare.

The noise of a batch heats a sampler, and these kernels differ in what they do
about it. `sgld` ignores it. `sghmc` removes it by a friction that the user
calibrates, and `sgnht` by a friction that adapts to the mean temperature.
`nogin`, `mccadl` and `nc_sglm` estimate the covariance of the noise from the
batch and correct every direction separately.

The step size of all kernels is the step h per coordinate, for a velocity that
is standard normal in equilibrium. The overdamped samplers `sgld` and `nc_sglm`
therefore move by h^2 / 2 times the score. The inputs of a kernel are the
indices of a batch, shape (B,).
"""

from collections.abc import Callable
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp

from rtsampler import core
from rtsampler import kicks
from rtsampler import steps


class OverdampedParams(NamedTuple):
    """Parameters of `sgld` and `nc_sglm`.

    Attributes:
        step_size: Step h per coordinate. The step of Langevin dynamics in time
            is h^2 / 2.
    """

    step_size: jax.Array | float


class SghmcParams(NamedTuple):
    """Parameters of `sghmc`.

    Attributes:
        step_size: Step h per coordinate.
        friction: Friction gamma. A step keeps the part 1 - gamma h of the
            velocity.
        noise_friction: The part of the friction that balances the noise of the
            batches. It is V h / 2 if one kick contains noise with the variance
            V of the score per coordinate. The kernel adds noise for the rest,
            gamma - noise_friction, which must not be negative.
    """

    step_size: jax.Array | float
    friction: jax.Array | float
    noise_friction: jax.Array | float


class NoseHooverState(NamedTuple):
    """State of the samplers with an adaptive friction.

    Attributes:
        position: Parameters x, shape (D,).
        velocity: Velocity v, shape (D,).
        friction: Friction xi, a scalar. It grows while |v|^2 exceeds D. The
            added friction of the parameters is the usual initial value.
    """

    position: jax.Array
    velocity: jax.Array
    friction: jax.Array


class NoseHooverParams(NamedTuple):
    """Parameters of `sgnht` and `mccadl`.

    Attributes:
        step_size: Step h per coordinate.
        added_friction: Friction A that balances the added noise, whose
            variance is 2 A per unit of time.
    """

    step_size: jax.Array | float
    added_friction: jax.Array | float


def sgld(model: core.Model) -> core.Step:
    """Build stochastic gradient Langevin dynamics (Welling and Teh, 2011).

    x' = x + h^2 / 2 g + h xi with the mean score g of the batch. The variance
    of a standard normal target becomes (4 + V h^2) / (4 - h^2), if V is the
    variance of the noise in g. See `laws.sgld_variance`.

    Args:
        model: The posterior.

    Returns:
        The kernel. Its state is the position, shape (D,), and its parameters
        are `OverdampedParams`.
    """

    def step(
        state: jax.Array,
        params: OverdampedParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[jax.Array, core.Info]:
        step_size = jnp.asarray(params.step_size, state.dtype)
        score = _mean_score(model.batch(state, indices), state)
        noise = jax.random.normal(key, state.shape, state.dtype)
        position = state + step_size**2 / 2 * score + step_size * noise
        return position, core.Info(position, indices.size)

    return step


def sghmc(model: core.Model) -> core.Step:
    """Build stochastic gradient HMC with friction (Chen et al., 2014).

    One step is half a drift, v' = (1 - gamma h) v + h g + noise with the score
    g at the midpoint, and half a drift. The added noise has the variance
    2 (gamma - noise_friction) h per coordinate. With noise_friction = 0 the
    heat of the batches stays in the sampler. The recorded position after the
    second half drift has the exact variance on a normal target if the
    calibration is exact, see `laws.sghmc_variance`.

    Args:
        model: The posterior.

    Returns:
        The kernel. Its state is a `steps.ThermostatState`, and its parameters
        are `SghmcParams`. A noise friction above the friction gives NaN.
    """

    def step(
        state: steps.ThermostatState,
        params: SghmcParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[steps.ThermostatState, core.Info]:
        params = _cast(params, state.position)
        step_size = params.step_size
        midpoint = state.position + step_size / 2 * state.velocity
        batch = model.batch(midpoint, indices)
        variance = 2 * (params.friction - params.noise_friction) * step_size
        noise = jax.random.normal(key, midpoint.shape, midpoint.dtype)
        velocity = (
            (1 - params.friction * step_size) * state.velocity
            + step_size * _mean_score(batch, midpoint)
            + jnp.sqrt(variance) * noise
        )
        position = midpoint + step_size / 2 * velocity
        reading = kicks.thermometer(batch, state.velocity)
        info = core.Info(position, indices.size, reading)
        return steps.ThermostatState(position, velocity), info

    return step


def sgnht(model: core.Model) -> core.Step:
    """Build the stochastic gradient Nose-Hoover thermostat.

    The friction xi follows d xi / dt = |v|^2 / D - 1 (Ding et al., 2014), so
    the mean of |v|^2 / D is 1 for any constant noise that is equal in all
    directions. The kernel uses the symmetric splitting of Leimkuhler and Shang
    (2016), whose bias is of the order h^2. The explicit update of Ding et al.
    has a bias of the order h. One step is

    - a kick v + h g with the score g at the current position,
    - half a drift, and half a step of xi,
    - a full step of friction and added noise, solved exactly,
    - half a step of xi, and half a drift.

    Args:
        model: The posterior.

    Returns:
        The kernel. Its state is a `NoseHooverState`, and its parameters are
        `NoseHooverParams`.
    """

    def step(
        state: NoseHooverState,
        params: NoseHooverParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[NoseHooverState, core.Info]:
        step_size, added = _cast(params, state.position)
        batch = model.batch(state.position, indices)
        score = _mean_score(batch, state.position)
        velocity = state.velocity + step_size * score
        position = state.position + step_size / 2 * velocity
        friction = state.friction + step_size / 2 * _heat(velocity, model.dim)
        velocity = _rub(key, velocity, friction, added, step_size)
        friction = friction + step_size / 2 * _heat(velocity, model.dim)
        position = position + step_size / 2 * velocity
        info = core.Info(position, indices.size)
        return NoseHooverState(position, velocity, friction), info

    return step


def mccadl(model: core.Model) -> core.Step:
    """Build mCCAdL, a thermostat with covariance control (Wei and Shang, 2025).

    This is `sgnht` with a friction that cancels the noise of the batch in each
    direction. The scheme BAODCDOAB of the authors multiplies the velocity in
    the middle of a step by exp(-Z / 2), where Z is the covariance of the noise
    in the kick, estimated from the batch of the last kick. The exponential is
    exact here. The authors approximate it by a Taylor series.

    Args:
        model: The posterior.

    Returns:
        The kernel. Its state is a `NoseHooverState`, and its parameters are
        `NoseHooverParams`. It raises a ValueError for B = 1.
    """

    def step(
        state: NoseHooverState,
        params: NoseHooverParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[NoseHooverState, core.Info]:
        step_size, added = _cast(params, state.position)
        half = step_size / 2
        first_key, second_key = jax.random.split(key)
        batch = model.batch(state.position, indices)
        score = _mean_score(batch, state.position)
        velocity = state.velocity + step_size * score
        position = state.position + half * velocity
        velocity = _rub(first_key, velocity, state.friction, added, half)
        friction = state.friction + half * _heat(velocity, model.dim)
        velocity = _apply_to_covariance(
            batch, velocity, step_size**2, lambda z: jnp.exp(-z / 2)
        )
        friction = friction + half * _heat(velocity, model.dim)
        velocity = _rub(second_key, velocity, friction, added, half)
        position = position + half * velocity
        info = core.Info(position, indices.size)
        return NoseHooverState(position, velocity, friction), info

    return step


def nogin(model: core.Model) -> core.Step:
    """Build the noisy gradient integrator NOGIN (Matthews and Weare, 2018).

    One step is half a drift, a refresh between two half kicks by the same
    score g at the midpoint, and half a drift. With s = tanh(gamma h / 2), a
    standard normal xi, a = h / 2 g + sqrt(s) xi and the covariance Z of the
    noise in h g, the middle part is

        v' = f(Z) (v + a) + a,    f(z) = (1 - s - z / 4) / (1 + s + z / 4).

    Without noise f = exp(-gamma h). The sampler has the exact covariance on a
    normal target if Z is known. This is part (ii) of the theorem "Noise as a
    refresh" (Online Appendix 1 of the thermostat paper) for the covariance
    Z + 4 s, which contains the refresh. The kernel estimates Z from the batch,
    as the authors suggest.

    Args:
        model: The posterior.

    Returns:
        The kernel. Its state is a `steps.ThermostatState`, and its parameters
        are `steps.ThermostatParams`. It raises a ValueError for B = 1.
    """

    def step(
        state: steps.ThermostatState,
        params: steps.ThermostatParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[steps.ThermostatState, core.Info]:
        step_size, friction = _cast(params, state.position)
        midpoint = state.position + step_size / 2 * state.velocity
        batch = model.batch(midpoint, indices)
        added = jnp.tanh(friction * step_size / 2)

        def shrink(z: jax.Array) -> jax.Array:
            return (1 - added - z / 4) / (1 + added + z / 4)

        noise = jax.random.normal(key, midpoint.shape, midpoint.dtype)
        push = step_size / 2 * _mean_score(batch, midpoint)
        push = push + jnp.sqrt(added) * noise
        velocity = push + _apply_to_covariance(
            batch, state.velocity + push, step_size**2, shrink
        )
        position = midpoint + step_size / 2 * velocity
        reading = kicks.thermometer(batch, state.velocity)
        info = core.Info(position, indices.size, reading)
        return steps.ThermostatState(position, velocity), info

    return step


def nc_sglm(model: core.Model) -> core.Step:
    """Build the noise-corrected Leimkuhler-Matthews scheme (Ye et al., 2026).

    With the time step a = h^2 / 2 and one standard normal xi for both lines,

        z = y + sqrt(a / 2) xi,
        y' = y + a g(z) + sqrt(2 a) sqrt((1 - a C / 2)_+) xi.

    Here C is the covariance of the noise in the mean score g, estimated at y,
    so the added noise shrinks by the noise of the batch. This is the "root
    correction", the default of the authors. The sampler records z, and y is
    its state. Every step evaluates the same batch at y and at z.

    Args:
        model: The posterior.

    Returns:
        The kernel. Its state is y, shape (D,), and its parameters are
        `OverdampedParams`. It costs 2 B datum-gradients per step, and it
        raises a ValueError for B = 1.
    """

    def step(
        state: jax.Array,
        params: OverdampedParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[jax.Array, core.Info]:
        time = jnp.asarray(params.step_size, state.dtype) ** 2 / 2
        noise = jax.random.normal(key, state.shape, state.dtype)
        record = state + jnp.sqrt(time / 2) * noise
        reduced = _apply_to_covariance(
            model.batch(state, indices),
            noise,
            time,
            lambda z: jnp.sqrt(jnp.maximum(1 - z / 2, 0.0)),
        )
        score = _mean_score(model.batch(record, indices), state)
        state = state + time * score + jnp.sqrt(2 * time) * reduced
        return state, core.Info(record, 2 * indices.size)

    return step


def _cast(params: Any, like: jax.Array) -> Any:
    """Convert parameters to the floating-point type of the state."""
    return jax.tree.map(lambda value: jnp.asarray(value, like.dtype), params)


def _mean_score(batch: core.Batch, like: jax.Array) -> jax.Array:
    """Average the rows of a batch in the floating-point type of the state."""
    return kicks.mean_score(batch).astype(like.dtype)


def _apply_to_covariance(
    batch: core.Batch,
    vector: jax.Array,
    scale: jax.Array,
    function: Callable[[jax.Array], jax.Array],
) -> jax.Array:
    """Multiply a vector by a function of the covariance of the mean score.

    Args:
        batch: Score estimates of the batch.
        vector: The vector v, shape (D,).
        scale: Factor s of the covariance.
        function: The function f of one eigenvalue.

    Returns:
        f(s C) v, shape (D,), with the unbiased estimate C of the covariance of
        the mean score.

    Raises:
        ValueError: If the batch has one datum, which has no variance.
    """
    batch_size = batch.gram.shape[0]
    if batch_size < 2:
        raise ValueError(f"need at least two data in a batch: {batch_size=}")
    scale = scale / (batch_size * (batch_size - 1))
    weights = kicks.covariance_weights(batch, vector, scale, function)
    unchanged = function(jnp.zeros((), vector.dtype)) * vector
    return unchanged + batch.rmv(weights).astype(vector.dtype)


def _heat(velocity: jax.Array, dim: int) -> jax.Array:
    """Return |v|^2 / D - 1, which drives an adaptive friction."""
    return velocity @ velocity / dim - 1


def _rub(
    key: jax.Array,
    velocity: jax.Array,
    friction: jax.Array,
    added_friction: jax.Array,
    time: jax.Array,
) -> jax.Array:
    """Solve dv = -xi v dt + sqrt(2 A) dW exactly.

    Args:
        key: Random key.
        velocity: Velocity at the start, shape (D,).
        friction: Friction xi of any sign.
        added_friction: Friction A that belongs to the added noise.
        time: Length t of the time interval.

    Returns:
        exp(-xi t) v + sqrt(A (1 - exp(-2 xi t)) / xi) times a standard normal
        vector, shape (D,). The variance is 2 A t at xi = 0.
    """
    exponent = 2 * friction * time
    still = exponent == 0
    # (1 - exp(-c)) / c, which is 1 at c = 0.
    share = -jnp.expm1(-exponent) / jnp.where(still, 1.0, exponent)
    variance = 2 * added_friction * time * jnp.where(still, 1.0, share)
    noise = jax.random.normal(key, velocity.shape, velocity.dtype)
    return jnp.exp(-friction * time) * velocity + jnp.sqrt(variance) * noise
