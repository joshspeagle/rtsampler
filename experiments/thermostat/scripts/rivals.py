"""Samplers of the comparisons that are not part of the package.

`shuffled` is the step without friction for the noise on data in a new random
order in every epoch. `sms_ubu` is the symmetric mini-batch splitting of Paulin,
Whalley, Chada and Leimkuhler (2024): the UBU scheme for the Langevin equation
with batches that are visited in a random order and then in the reverse order.
`sgld_cv` is the overdamped scheme with control variates of Baker, Fearnhead,
Fox and Nemeth (2019).
"""

from __future__ import annotations

from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
from rtsampler import core
from rtsampler import kicks
from rtsampler import steps


def symmetric_epochs(
    key: jax.Array, n_steps: int, n_data: int, batch_size: int
) -> jax.Array:
    """Visit the batches of an epoch in a random order and then backwards.

    The number of steps should be a multiple of two epochs.
    """
    per_epoch = n_data // batch_size

    def pair(pair_key: jax.Array) -> jax.Array:
        order = jax.random.permutation(pair_key, n_data)
        batches = order[: per_epoch * batch_size].reshape(-1, batch_size)
        return jnp.concatenate([batches, batches[::-1]])

    n_pairs = -(-n_steps // (2 * per_epoch))
    batches = jax.vmap(pair)(jax.random.split(key, n_pairs))
    return batches.reshape(-1, batch_size)[:n_steps]


class UbuParams(NamedTuple):
    """Step size h and friction gamma."""

    step_size: Any
    friction: Any


def sms_ubu(model: core.Model) -> core.Step:
    """Build one step U(h/2) B(h) U(h/2) with the gradient of a batch."""

    def half(
        position: jax.Array,
        velocity: jax.Array,
        params: UbuParams,
        key: jax.Array,
    ) -> tuple[jax.Array, jax.Array]:
        """Solve the equation without the force over the time h / 2."""
        first, second = jax.random.normal(key, (2, *position.shape))
        gamma, time = params.friction, params.step_size / 2
        decay = jnp.exp(-gamma * time)
        # The two integrals of the Brownian motion are normal with these
        # variances and correlation. A series replaces the difference that
        # loses its digits when gamma h is small.
        y = gamma * time / 2
        share = jnp.tanh(y) / y
        rest = jnp.where(y < 1e-2, y**2 / 3 - 2 * y**4 / 15, 1 - share)
        brownian = jnp.sqrt(time) * first
        damped = jnp.sqrt(-jnp.expm1(-2 * gamma * time) / (2 * gamma)) * (
            jnp.sqrt(share) * first + jnp.sqrt(rest) * second
        )
        moved = position - jnp.expm1(-gamma * time) / gamma * velocity
        moved = moved + jnp.sqrt(2 / gamma) * (brownian - damped)
        return moved, decay * velocity + jnp.sqrt(2 * gamma) * damped

    def step(
        state: steps.ThermostatState,
        params: UbuParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[steps.ThermostatState, core.Info]:
        before, after = jax.random.split(key)
        x, v = half(state.position, state.velocity, params, before)
        score = kicks.mean_score(model.batch(x, indices))
        x, v = half(x, v + params.step_size * score, params, after)
        return steps.ThermostatState(x, v), core.Info(x, indices.size)

    return step


def sgld_cv(model: core.Model, anchor: jax.Array) -> core.Step:
    """Build the overdamped scheme with control variates at a fixed point.

    The score at x is estimated by the full score at the anchor plus the mean
    difference of the estimates of the batch at x and at the anchor. The
    estimates at the anchor can be stored, so a step costs B datum-gradients.
    """
    full = -jax.grad(model.loss)(anchor)

    def step(
        state: jax.Array, params: Any, indices: jax.Array, key: jax.Array
    ) -> tuple[jax.Array, core.Info]:
        step_size = params.step_size
        here = kicks.mean_score(model.batch(state, indices))
        there = kicks.mean_score(model.batch(anchor, indices))
        noise = jax.random.normal(key, state.shape, state.dtype)
        drift = step_size**2 / 2 * (full + here - there)
        position = state + drift + step_size * noise
        return position, core.Info(position, indices.size)

    return step
