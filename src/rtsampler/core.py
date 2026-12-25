# SPDX-License-Identifier: MIT
"""Models, batches and the driver that all samplers share.

A sampler is a pure function ``step(state, params, inputs, key)`` that returns
the next state and an `Info`. The model supplies gradients, `inputs` holds what
one iteration needs from outside (the indices of its batch, or the number of
steps of a trajectory), and `run` iterates the step. Nothing is stored between
calls, so a run can be split, continued, mapped over chains and compiled.

Notation of the papers: D parameters, N data, the loss L = L_1 + ... + L_N with
the posterior density proportional to exp(-L), and the score -grad L. Every L_i
contains one N-th of the negative log prior.
"""

from collections.abc import Callable
import functools
from typing import Any, NamedTuple, ParamSpec, TypeVar

import jax
import jax.numpy as jnp

Step = Callable[[Any, Any, Any, jax.Array], tuple[Any, "Info"]]

_P = ParamSpec("_P")
_T = TypeVar("_T")


class Batch(NamedTuple):
    """Score estimates of one batch, as operations on their matrix G.

    Row j of G is the estimate -N grad L_i(x) of the full score from the j-th
    datum of the batch, so G has the shape (B, D). Samplers use only the
    operations below. A network supplies them without forming G.

    Attributes:
        gram: The matrix G G', shape (B, B), up to terms that are the same for
            all data. These cancel when the rows are centered.
        mv: Maps v with the shape (D,) to G v with the shape (B,), up to a
            common constant.
        rmv: Maps weights c with the shape (B,) to G'c with the shape (D,). It
            is exact for weights with any sum.
    """

    gram: jax.Array
    mv: Callable[[jax.Array], jax.Array]
    rmv: Callable[[jax.Array], jax.Array]


class Model(NamedTuple):
    """A posterior with N data in D parameters.

    Attributes:
        dim: Number D of parameters.
        n_data: Number N of data.
        loss: Maps x with the shape (D,) to L(x), the negative log posterior
            density up to a constant. One call costs N datum-gradients if it is
            differentiated.
        batch: Maps x and the indices of a batch, shape (B,), to a `Batch`.
    """

    dim: int
    n_data: int
    loss: Callable[[jax.Array], jax.Array]
    batch: Callable[[jax.Array, jax.Array], Batch]


class Info(NamedTuple):
    """What one iteration reports.

    Attributes:
        record: The recorded position, or what `run` observes of it.
        cost: Datum-gradients evaluated in this iteration.
        thermometer: Squared velocity along the difference of the two half
            batches, 1 on average at the correct temperature. NaN if the
            sampler has no thermometer or if both halves agree.
        diagnostic: A number that depends on the sampler: the energy error of a
            trajectory, or the excess over the cap in the directional
            thermostat.
    """

    record: Any
    cost: jax.Array | int
    thermometer: jax.Array | float = jnp.nan
    diagnostic: jax.Array | float = 0.0


def full_precision(function: Callable[_P, _T]) -> Callable[_P, _T]:
    """Make the matrix products of a function as precise as its arrays.

    On some GPUs JAX rounds the factors of a `float32` product to 11 significant
    bits, unless the operation asks for more. A score contains the small
    difference between a prediction and a response, and close to the mode the
    rounding error of the prediction can be larger than this difference. The
    request holds only inside the function, so the settings of JAX do not
    change.

    Args:
        function: Any function of arrays.

    Returns:
        The same function with the precision "highest" in its matrix products.
    """

    @functools.wraps(function)
    def call(*args: _P.args, **kwargs: _P.kwargs) -> _T:
        with jax.default_matmul_precision("highest"):
            return function(*args, **kwargs)

    return call


def dense_batch(rows: jax.Array) -> Batch:
    """Build a `Batch` from the explicit matrix of score estimates.

    Args:
        rows: Score estimates of the batch, shape (B, D).

    Returns:
        The operations on this matrix.
    """
    return Batch(
        gram=full_precision(jnp.matmul)(rows, rows.T),
        mv=full_precision(lambda v: rows @ v),
        rmv=full_precision(lambda c: c @ rows),
    )


def from_losses(
    dim: int,
    n_data: int,
    datum_loss: Callable[[jax.Array, jax.Array], jax.Array],
    prior_loss: Callable[[jax.Array], jax.Array] | None = None,
) -> Model:
    """Build a model from the loss of a single datum by differentiation.

    Args:
        dim: Number D of parameters.
        n_data: Number N of data.
        datum_loss: Maps (x, i) to the negative log likelihood of datum i, a
            scalar. The data that it uses must be JAX arrays, because JAX traces
            the index i. Without `prior_loss` it returns L_i(x), which also
            contains one N-th of the negative log prior density.
        prior_loss: Maps x to the negative log prior density, a scalar. The
            function divides it by N and adds this part to the loss of every
            datum.

    Returns:
        The model. Its batches form the (B, D) matrix of the scores.
    """
    if prior_loss is not None:

        def with_prior(x: jax.Array, index: jax.Array) -> jax.Array:
            return datum_loss(x, index) + prior_loss(x) / n_data

        return from_losses(dim, n_data, with_prior)

    datum_grad = jax.vmap(jax.grad(datum_loss), (None, 0))

    def loss(x: jax.Array) -> jax.Array:
        return jax.vmap(datum_loss, (None, 0))(x, jnp.arange(n_data)).sum()

    def batch(x: jax.Array, indices: jax.Array) -> Batch:
        return dense_batch(-n_data * datum_grad(x, indices))

    return Model(dim, n_data, full_precision(loss), full_precision(batch))


def with_reference_point(model: Model, point: jax.Array) -> Model:
    """Share the loss between the data so that their scores agree near a point.

    The estimate of the score from datum i becomes

        -N grad L_i(x) + N grad L_i(p) - grad L(p)

    with a fixed reference point p, for example the mode. Its average over all
    data is still -grad L(x), and the posterior is the same. The errors of the
    estimates are zero at p and small around it. Such estimates are known as
    control variates with a fixed reference point.

    Two things change for the samplers:

    - A batch now costs 2 B datum-gradients, because every datum is evaluated
      at x and at p. `Info.cost` still counts B of them, so the caller has to
      double the costs of the batches. The call itself costs N.
    - The noise of the batches is no longer there to make the velocity forget
      its direction. This is then the task of the refresh alone. Use a friction
      near 1 over the largest standard deviation of the posterior.

    Args:
        model: The posterior.
        point: The reference point p, shape (D,).

    Returns:
        The model with the same loss and new batches. They form the (B, D)
        matrix of the scores.
    """
    reference = jnp.asarray(point)
    gradient = compiled(jax.grad(model.loss))(reference)

    def rows(x: jax.Array, indices: jax.Array) -> jax.Array:
        weights = jnp.eye(indices.shape[0], dtype=x.dtype)
        return jax.vmap(model.batch(x, indices).rmv)(weights)

    def batch(x: jax.Array, indices: jax.Array) -> Batch:
        change = rows(x, indices) - rows(reference.astype(x.dtype), indices)
        return dense_batch(change - gradient.astype(x.dtype))

    return model._replace(batch=batch)


def independent_batches(
    key: jax.Array, n_steps: int, n_data: int, batch_size: int
) -> jax.Array:
    """Draw every index of every batch independently and uniformly.

    Args:
        key: Random key.
        n_steps: Number of batches.
        n_data: Number N of data.
        batch_size: Number B of data in a batch.

    Returns:
        Indices, shape (n_steps, batch_size).
    """
    return jax.random.randint(key, (n_steps, batch_size), 0, n_data)


def split_halves(
    key: jax.Array, n_steps: int, n_data: int, batch_size: int
) -> jax.Array:
    """Draw two independent halves, each without repeated data.

    The mean of such a batch has the covariance of independent draws times
    1 - (B/2 - 1) / (N - 1). The covariance that the damping estimates from a
    half is N / (N - 1) times that of independent draws on average, so the
    damping needs the ratio of the two factors, which is 1 - B / (2 N).

    Args:
        key: Random key.
        n_steps: Number of batches.
        n_data: Number N of data.
        batch_size: Even number B of data in a batch.

    Returns:
        Indices, shape (n_steps, batch_size). The first B/2 entries of a row
        are the first half.

    Raises:
        ValueError: If the batch size is odd or a half exceeds the data.
    """
    half = batch_size // 2
    if batch_size % 2 or not 0 < half <= n_data:
        raise ValueError(
            f"need an even batch_size <= 2 N: {batch_size=}, {n_data=}"
        )

    def one(half_key: jax.Array) -> jax.Array:
        return jax.random.choice(half_key, n_data, (half,), replace=False)

    draws = jax.vmap(one)(jax.random.split(key, 2 * n_steps))
    return draws.reshape(n_steps, batch_size)


def shuffled_epochs(
    key: jax.Array, n_steps: int, n_data: int, batch_size: int
) -> jax.Array:
    """Pass through the data in a new random order in every epoch.

    An epoch has N // B batches. If B does not divide N, the last N % B data of
    each order are left out of that epoch.

    Args:
        key: Random key.
        n_steps: Number of batches.
        n_data: Number N of data.
        batch_size: Number B of data in a batch.

    Returns:
        Indices, shape (n_steps, batch_size).

    Raises:
        ValueError: If a batch is larger than the data set.
    """
    per_epoch = n_data // batch_size
    if per_epoch == 0:
        raise ValueError(
            f"batch_size exceeds the data: {batch_size=}, {n_data=}"
        )

    def epoch(epoch_key: jax.Array) -> jax.Array:
        order = jax.random.permutation(epoch_key, n_data)
        return order[: per_epoch * batch_size].reshape(per_epoch, batch_size)

    n_epochs = -(-n_steps // per_epoch)
    batches = jax.vmap(epoch)(jax.random.split(key, n_epochs))
    return batches.reshape(-1, batch_size)[:n_steps]


def compiled(function: Callable[..., Any]) -> Callable[..., Any]:
    """Compile a function and pass the arrays that it closes over as arguments.

    `jax.jit` turns closed-over arrays, such as the data of a model, into
    constants of the compiled program, and every program then holds two more
    copies of them. Here all programs use the original arrays.

    Args:
        function: Function of pytrees of arrays that returns a pytree of arrays.

    Returns:
        A function with the same arguments and values. It is compiled once for
        each combination of shapes and types.
    """
    programs: dict[Any, Any] = {}

    def call(*arguments: Any) -> Any:
        leaves, structure = jax.tree.flatten(arguments)
        signature = structure, tuple(jax.typeof(leaf) for leaf in leaves)
        if signature not in programs:
            trace = jax.make_jaxpr(function, return_shape=True)
            closed, shapes = trace(*arguments)
            run = jax.jit(functools.partial(jax.core.eval_jaxpr, closed.jaxpr))
            result = jax.tree.structure(shapes)
            programs[signature] = run, closed.consts, result
        run, constants, result = programs[signature]
        return jax.tree.unflatten(result, run(constants, *leaves))

    return call


def run(
    step: Step,
    state: Any,
    params: Any,
    inputs: Any,
    key: jax.Array,
    start: int = 0,
    observe: Callable[[Any], Any] = lambda record: record,
) -> tuple[Any, Info]:
    """Iterate a sampler along the leading axis of its inputs.

    Iteration t uses the key ``fold_in(key, start + t)``. A run that is split
    into two calls with the same key and a matching `start` therefore equals
    the run in one call bit by bit.

    Args:
        step: Kernel of the sampler.
        state: Initial state.
        params: Step sizes and frictions, passed on to every step.
        inputs: Pytree whose leaves have the number of iterations as leading
            axis.
        key: Random key of the chain.
        start: Number of iterations that came before.
        observe: Function of the recorded position whose value is stored.

    Returns:
        The final state and the `Info` of all iterations, with a leading axis
        of the length of the run.
    """
    n_steps = jax.tree.leaves(inputs)[0].shape[0]

    def body(carry: Any, item: tuple[jax.Array, Any]) -> tuple[Any, Info]:
        iteration, one = item
        step_key = jax.random.fold_in(key, iteration)
        carry, info = step(carry, params, one, step_key)
        return carry, info._replace(record=observe(info.record))

    return jax.lax.scan(body, state, (start + jnp.arange(n_steps), inputs))
