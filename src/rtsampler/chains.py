# SPDX-License-Identifier: MIT
"""Run many chains of any sampler of this package in compiled blocks.

`core.run` iterates one chain and keeps all inputs and outputs in memory. The
function `run_chains` maps it over chains and splits long runs into blocks. The
inputs of a block, such as the indices of its batches, are made inside the
compiled code, and the kept draws are moved to NumPy arrays after each block.
The memory in use therefore grows only with the draws that are kept.
"""

from collections.abc import Callable
import functools
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
import numpy.typing as npt

from rtsampler import core
from rtsampler import kicks

# The constants of the optimizer Adam in `descend`: the decay rates of the
# averages of the score and of its square, and the number that keeps the
# division finite. The length of a step falls from the first to the last rate.
_FIRST_DECAY = 0.9
_SECOND_DECAY = 0.999
_SMALL = 1e-8
_FIRST_RATE = 0.03
_LAST_RATE = 0.001

Inputs = Callable[[jax.Array, int], Any]
Observe = Callable[[jax.Array], Any]


class Trace(NamedTuple):
    """What a run of C chains with T iterations reports.

    Attributes:
        draws: What `observe` returned, a pytree of NumPy arrays with the
            leading axes (C, T // thin).
        cost: Datum-gradients of all chains together.
        thermometer: Averages of the thermometer over the blocks of the run,
            shape (C, n_blocks). NaN if the sampler has none.
        diagnostic: The same averages of `core.Info.diagnostic`.
        diverged: Whether a chain has a state or a draw that is not finite,
            shape (C,).
    """

    draws: Any
    cost: int
    thermometer: npt.NDArray[np.float64]
    diagnostic: npt.NDArray[np.float64]
    diverged: npt.NDArray[np.bool_]


class _Block(NamedTuple):
    """The entries of a `Trace` for one block, with the chains as first axis.

    The costs of the iterations are not added yet, shape (C, n // thin, thin).
    """

    draws: Any
    costs: Any
    thermometer: Any
    diagnostic: Any
    diverged: Any


def start_positions(
    model: core.Model,
    key: jax.Array,
    n_chains: int,
    start: npt.ArrayLike | None = None,
    *,
    scale: float = 1.0,
) -> jax.Array:
    """Create the initial positions of all chains.

    Args:
        model: The posterior, for its number D of parameters.
        key: Random key.
        n_chains: Number C of chains.
        start: Positions of the shape (C, D), or (D,) for all chains. The
            default is `scale` times a draw from the standard normal law for
            each chain, which is the prior of most models of this package.
        scale: Factor of the default draws.

    Returns:
        The positions, shape (C, D). They keep the floating-point type of
        `start`.

    Raises:
        ValueError: If there is no chain, or if `start` has another shape.
    """
    if n_chains < 1:
        raise ValueError(f"need at least one chain: {n_chains=}")
    if start is None:
        return scale * jax.random.normal(key, (n_chains, model.dim))
    positions = jnp.asarray(start)
    if not jnp.issubdtype(positions.dtype, jnp.floating):
        positions = positions.astype(float)
    if positions.shape not in {(model.dim,), (n_chains, model.dim)}:
        raise ValueError(
            f"start must have the shape ({model.dim},) or "
            f"({n_chains}, {model.dim}): {positions.shape=}"
        )
    return jnp.broadcast_to(positions, (n_chains, model.dim))


def descend(
    model: core.Model,
    key: jax.Array,
    positions: jax.Array,
    *,
    batch_size: int,
    n_steps: int,
    max_length: float | None = None,
) -> jax.Array:
    """Move the chains from the center of the prior to the posterior bulk.

    Every chain runs the optimizer Adam (Kingma and Ba, 2015) with its usual
    constants on random batches of its own. A step has about the same length in
    all coordinates, whatever the size of the scores. This length falls
    geometrically from 0.03 to 0.001, which suits coordinates with standard
    normal priors.

    The optimizer remembers the squares of the last thousand scores. If some of
    the first ones are enormous, the steps are too small for a long time. Start
    near the center of the prior and not at a draw from it if the score grows
    fast with the distance, as in a Poisson regression.

    With hundreds of parameters a step of 0.03 in all of them can change a
    linear predictor by several units. With an exponential link some chains then
    get lost far away from the bulk. A limit on the length of the steps prevents
    this.

    Args:
        model: The posterior.
        key: Random key.
        positions: Initial positions, shape (C, D).
        batch_size: Number B of data in a batch.
        n_steps: Number of steps, each of which costs B datum-gradients per
            chain.
        max_length: Largest length |dx| of a step, or None. Longer steps are
            shortened.

    Returns:
        The last positions, shape (C, D).

    Raises:
        ValueError: If the number of steps is not positive.
    """
    zeros = jnp.zeros_like(positions)
    states, _ = run_chains(
        _descent_step(model, n_steps, max_length),
        _Descent(positions, zeros, zeros, jnp.zeros(positions.shape[0], int)),
        None,
        batch_indices(model, batch_size),
        key,
        n_steps,
        observe=lambda _: (),
    )
    return states.position


def batch_indices(
    model: core.Model,
    batch_size: int,
    batches: Callable[
        [jax.Array, int, int, int], jax.Array
    ] = core.independent_batches,
) -> Inputs:
    """Build the inputs of a sampler that uses one batch per iteration.

    Args:
        model: The posterior, for its number of data.
        batch_size: Number B of data in a batch.
        batches: One of the functions of `core` that draw indices. With
            `core.shuffled_epochs` the blocks of a run must consist of whole
            epochs, see `run_chains`.

    Returns:
        A function for the argument `inputs` of `run_chains`.
    """

    def inputs(key: jax.Array, n_steps: int) -> jax.Array:
        return batches(key, n_steps, model.n_data, batch_size)

    return inputs


def check_lengths(n_steps: int, thin: int = 1, block_length: int = 1) -> None:
    """Raise an error if a run cannot have these lengths.

    Args:
        n_steps: Number of iterations.
        thin: Number of iterations per kept value.
        block_length: Number of iterations in a block.

    Raises:
        ValueError: If a number is not positive, or if `thin` does not divide
            `n_steps`.
    """
    if min(n_steps, thin, block_length) < 1 or n_steps % thin:
        raise ValueError(
            "need positive numbers, and n_steps a multiple of thin: "
            f"{n_steps=}, {thin=}, {block_length=}"
        )


def run_chains(
    step: core.Step,
    states: Any,
    params: Any,
    inputs: Inputs,
    key: jax.Array,
    n_steps: int,
    *,
    observe: Observe = lambda record: record,
    thin: int = 1,
    average: bool = False,
    block_length: int = 1000,
) -> tuple[Any, Trace]:
    """Run several independent chains with the same parameters.

    Args:
        step: Kernel of the sampler.
        states: States of the C chains, a pytree of arrays with the leading
            axis C.
        params: Step sizes and frictions, used by all chains.
        inputs: Maps (key, n) to the inputs of n iterations of one chain, for
            example `batch_indices`.
        key: Random key of the whole run.
        n_steps: Number T of iterations, a multiple of `thin`.
        observe: Function of the recorded position whose value is kept.
        thin: Number of iterations per kept value.
        average: Whether to keep the average over `thin` iterations instead of
            the value of the last one.
        block_length: Number of iterations in a block, rounded up to a multiple
            of `thin`. The last block can be shorter. It affects the memory in
            use, and through the inputs also the random numbers.

    Returns:
        The final states and the `Trace` of the run.

    Raises:
        ValueError: If a number of iterations is not positive, or if `thin` does
            not divide `n_steps`.
    """
    check_lengths(n_steps, thin, block_length)
    length = -(-block_length // thin) * thin

    def advance(state: Any, key: jax.Array, block: Any, n_now: int) -> Any:
        step_key, input_key = jax.random.split(key)
        chosen = inputs(jax.random.fold_in(input_key, block), n_now)

        def run(state: Any, part: Any, start: Any) -> tuple[Any, core.Info]:
            return core.run(step, state, params, part, step_key, start, observe)

        return _run_block(run, state, chosen, block * length, thin, average)

    @functools.lru_cache
    def advance_all(n_now: int) -> Callable[..., Any]:
        part = functools.partial(advance, n_now=n_now)
        return core.compiled(jax.vmap(part, (0, 0, None)))

    keys = jax.random.split(key, jax.tree.leaves(states)[0].shape[0])
    blocks = []
    for block, start in enumerate(range(0, n_steps, length)):
        n_now = min(length, n_steps - start)
        states, output = advance_all(n_now)(states, keys, block)
        blocks.append(jax.device_get(output))
    return states, _join(blocks)


class _Descent(NamedTuple):
    """State of the optimizer of `descend` for one chain.

    Attributes:
        position: Parameters x, shape (D,).
        first: Average m of the scores, shape (D,).
        second: Average s of the squared scores, shape (D,).
        n_done: Number of steps so far.
    """

    position: jax.Array
    first: jax.Array
    second: jax.Array
    n_done: jax.Array


def _descent_step(
    model: core.Model, n_steps: int, max_length: float | None
) -> core.Step:
    """Build the kernel of `descend`.

    With the score g of a batch, step k = 1, ..., K is

        m <- 0.9 m + 0.1 g,  s <- 0.999 s + 0.001 g^2,
        x <- x + 0.03 (1/30)^((k - 1) / K) a m / ((b s)^(1/2) + 1e-8),

    where a = 1 / (1 - 0.9^k) and b = 1 / (1 - 0.999^k) correct for the start of
    both averages at zero. If the change of x is longer than `max_length`, it is
    scaled to this length.
    """

    def step(
        state: _Descent, params: Any, indices: jax.Array, key: jax.Array
    ) -> tuple[_Descent, core.Info]:
        del params, key
        position, first, second, n_done = state
        score = kicks.mean_score(model.batch(position, indices))
        first = _FIRST_DECAY * first + (1 - _FIRST_DECAY) * score
        second = _SECOND_DECAY * second + (1 - _SECOND_DECAY) * score**2
        rate = _FIRST_RATE * (_LAST_RATE / _FIRST_RATE) ** (n_done / n_steps)
        n_done += 1
        mean = first / (1 - _FIRST_DECAY**n_done)
        size = jnp.sqrt(second / (1 - _SECOND_DECAY**n_done))
        change = rate * mean / (size + _SMALL)
        if max_length is not None:
            length = jnp.linalg.norm(change)
            change *= jnp.minimum(1.0, max_length / length)
        position += change.astype(position.dtype)
        state = _Descent(position, first, second, n_done)
        return state, core.Info(position, indices.size)

    return step


def _run_block(
    run: Callable[[Any, Any, Any], tuple[Any, core.Info]],
    state: Any,
    inputs: Any,
    start: Any,
    thin: int,
    average: bool,
) -> tuple[Any, _Block]:
    """Advance one chain by one block, and reduce its records on the way.

    Args:
        run: Maps a state, the inputs of some iterations and the number of the
            first one to the new state and the stacked outputs.
        state: State of the chain.
        inputs: Inputs of the block, with the leading axis n.
        start: Number of the first iteration of the block.
        thin: Number of iterations per kept value, a divisor of n.
        average: Whether to keep averages, see `run_chains`.

    Returns:
        The new state, and the output of the block without the axis of chains.
    """

    def keep(records: jax.Array) -> jax.Array:
        return records.mean(0) if average else records[-1]

    def group(state: Any, item: Any) -> Any:
        state, info = run(state, *item)
        finite = _all_finite((state, info.record))
        info = info._replace(record=jax.tree.map(keep, info.record))
        return state, (info, finite)

    groups = jax.tree.map(
        lambda leaf: leaf.reshape(-1, thin, *leaf.shape[1:]), inputs
    )
    n_groups = jax.tree.leaves(groups)[0].shape[0]
    starts = start + thin * jnp.arange(n_groups)
    state, (info, finite) = jax.lax.scan(group, state, (groups, starts))
    return state, _Block(
        draws=info.record,
        costs=info.cost,
        thermometer=jnp.nanmean(jnp.asarray(info.thermometer, float)),
        diagnostic=jnp.mean(jnp.asarray(info.diagnostic, float)),
        diverged=~finite.all(),
    )


def _all_finite(tree: Any) -> jax.Array:
    """Tell whether all floating-point numbers of a pytree are finite."""
    checks = [
        jnp.isfinite(leaf).all()
        for leaf in jax.tree.leaves(tree)
        if jnp.issubdtype(leaf.dtype, jnp.floating)
    ]
    return jnp.stack([jnp.array(True), *checks]).all()


def _join(blocks: list[_Block]) -> Trace:
    """Combine the output of successive blocks.

    The costs are added here, because NumPy has 64-bit integers in every mode of
    JAX.
    """
    draws = [block.draws for block in blocks]
    return Trace(
        draws=jax.tree.map(lambda *parts: np.concatenate(parts, 1), *draws),
        cost=sum(int(block.costs.sum(dtype=np.int64)) for block in blocks),
        thermometer=np.stack([block.thermometer for block in blocks], 1),
        diagnostic=np.stack([block.diagnostic for block in blocks], 1),
        diverged=np.any([block.diverged for block in blocks], axis=0),
    )
