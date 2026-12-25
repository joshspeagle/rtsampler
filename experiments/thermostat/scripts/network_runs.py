"""Runs for the figure "A network". Every call writes one file in `data`.

Usage:
  network_runs.py typical WIDTH
  network_runs.py reference WIDTH CHAIN
  network_runs.py first WIDTH
  network_runs.py second WIDTH
  network_runs.py sampler WIDTH NAME
  network_runs.py timing

`typical` runs a short Hamiltonian chain from a draw of the prior and stores
its last position. The 32 directions of the largest noise there, together with
32 random ones, serve for all samplers.
`reference` runs one chain of Hamiltonian Monte Carlo with full gradients and
a Metropolis test, also from a draw of the prior.
`first` runs the default warm-up of our sampler from the center of the prior,
and `sampler WIDTH settle` a long run of ours with its step size. `second`
repeats the warm-up at the end of this run, where the noise of the batches is
that of the posterior. All mini-batch samplers use the states, the step size and
the friction of this second warm-up.
`sampler` runs ours, sgnht, mccadl or undamped for the same number of steps, or
ours with one estimate of the noise in place of the two halves (`one`).
`timing` measures the time of a step against a plain stochastic gradient step.
"""

from __future__ import annotations

from collections.abc import Callable
import functools
import operator
import pathlib
import sys
import time
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import adjusted
from rtsampler import baselines
from rtsampler import chains
from rtsampler import core
from rtsampler import directional
from rtsampler import kicks
from rtsampler import steps
from rtsampler.models import networks

import network_common
import one_estimate
import rts_compat

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
BATCH_SIZE = 32
N_CHAINS = 8
# Steps between two looks at the predictions, about two passes over the data.
EVERY = 90
# Looks in a block of ten passes. Block averages are the smallest stored unit.
LOOKS = 5
N_BUDGETS = 40
# The descent that `directional.warm_up` makes by default: the start is this
# factor times a draw from the prior, and this is the number of steps.
START_SCALE = 0.1
N_DESCENT = 4000
# Blocks of the run between the two warm-ups, about 1,000 passes.
N_SETTLE = 100
# Mean length of a trajectory of the reference in units of time. A standard
# normal coordinate forgets its start after a quarter of a turn.
QUARTER_TURN = np.pi / 2
SEEDS = {
    "typical": 101,
    "reference": 202,
    "first": 303,
    "settle": 404,
    "second": 505,
    "sampler": 606,
}


class Setting(NamedTuple):
    """Settings of a network, fixed before the final runs.

    Attributes:
        hmc_step: Step size of the reference, for an acceptance near 0.8.
        n_trajectories: Number of kept trajectories of a reference chain.
        n_blocks: Blocks of a mini-batch sampler after the warm-up.
        n_at_once: Number of chains that one compiled call advances. With
            large networks one chain at a time is faster, because the arrays
            of all chains together do not fit into the cache.
    """

    hmc_step: float
    n_trajectories: int
    n_blocks: int
    n_at_once: int


SETTINGS = {
    100: Setting(0.047, 10_000, 300, 8),
    300: Setting(0.05, 2_500, 100, 1),
}


def path(width: int, name: str) -> pathlib.Path:
    """Return the file of a run."""
    return DATA / f"network_w{width}_{name}.npz"


def hamiltonian(
    model: core.Model,
    state: Any,
    step_size: float,
    mean_steps: float,
    n_trajectories: int,
    key: jax.Array,
    observe: Callable[[jax.Array], Any],
    thin: int = 1,
) -> tuple[Any, chains.Trace]:
    """Run Hamiltonian Monte Carlo with full gradients and a Metropolis test.

    Averages over `thin` trajectories are kept.

    Args:
        model: The posterior.
        state: States of the chains, leading axis C.
        step_size: Step size h.
        mean_steps: Mean of the random number of steps of a trajectory.
        n_trajectories: Number of trajectories.
        key: Random key.
        observe: Function of the position whose averages are kept.
        thin: Number of trajectories per average.

    Returns:
        The last states and the trace. Its diagnostic holds acceptance rates.
    """
    return chains.run_chains(
        adjusted.report_acceptance(adjusted.hmc(model)),
        state,
        steps.TrajectoryParams(step_size),
        adjusted.uniform_lengths(mean_steps),
        key,
        n_trajectories,
        observe=observe,
        thin=thin,
        average=True,
        block_length=thin,
    )


def burn_in(
    model: core.Model, position: jax.Array, step_size: float, key: jax.Array
) -> Any:
    """Move a chain from a draw of the prior toward the posterior.

    Sixty trajectories with a quarter of the step size, sixty with half of it
    and 200 with the step size itself, all with the same mean number of steps.

    Args:
        model: The posterior.
        position: Start, shape (1, D).
        step_size: Step size of the reference.
        key: Random key.

    Returns:
        The state of the chain, with the leading axis 1.
    """
    state = jax.vmap(lambda x: steps.score_position(model, x))(position)
    for number, (factor, count) in enumerate(((0.25, 60), (0.5, 60), (1, 200))):
        state, trace = hamiltonian(
            model,
            state,
            factor * step_size,
            QUARTER_TURN / step_size,
            count,
            jax.random.fold_in(key, number),
            lambda x: model.loss(x) - x @ x / 2,
            thin=20,
        )
        print(
            f"  burn-in, step {factor * step_size:.4g}: acceptance "
            f"{trace.diagnostic.mean():.3f}, misfit "
            f"{trace.draws[0, 0]:.1f} to {trace.draws[0, -1]:.1f}",
            flush=True,
        )
    return state


def typical(width: int) -> None:
    """Store a position of the posterior that no other run uses."""
    model = network_common.network(width)
    key, start_key = jax.random.split(jax.random.key(SEEDS["typical"]))
    position = jax.random.normal(start_key, (1, model.dim))
    state = burn_in(model, position, SETTINGS[width].hmc_step, key)
    np.savez(path(width, "typical"), position=np.asarray(state.position[0]))


def observer(
    model: core.Model, width: int
) -> Callable[[jax.Array], dict[str, jax.Array]]:
    """Build the function that looks at a position with full gradients.

    Returns:
        A function of a position, shape (D,). It returns the predictions for
        the test images, shape (360, 10), the products (w . x)(w . grad L(x))
        for the 64 directions w, whose means are 1, the loss without the prior,
        and |x|^2 / D.
    """
    axes = network_common.directions(model, load_typical(width))[1]
    images = jnp.asarray(network_common.digits().test_images)

    def observe(position: jax.Array) -> dict[str, jax.Array]:
        loss, slope = jax.value_and_grad(model.loss)(position)
        size = position @ position
        return {
            "probability": network_common.probabilities(
                position, images, width
            ),
            "identity": (axes @ position) * (axes @ slope),
            "misfit": loss - size / 2,
            "size": size / model.dim,
        }

    return observe


def load_typical(width: int) -> jax.Array:
    """Return the typical position, shape (D,)."""
    with np.load(path(width, "typical")) as file:
        return jnp.asarray(file["position"])


def reference(width: int, chain: int) -> None:
    """Run one chain of the reference and store averages over 50 draws."""
    setting = SETTINGS[width]
    model = network_common.network(width)
    key = jax.random.fold_in(jax.random.key(SEEDS["reference"]), chain)
    start_key, burn_key, run_key = jax.random.split(key, 3)
    position = jax.random.normal(start_key, (1, model.dim))
    begin = time.time()
    state = burn_in(model, position, setting.hmc_step, burn_key)
    middle = time.time()
    _, trace = hamiltonian(
        model,
        state,
        setting.hmc_step,
        QUARTER_TURN / setting.hmc_step,
        setting.n_trajectories,
        run_key,
        observer(model, width),
        thin=50,
    )
    seconds = time.time() - middle
    draws = {name: values[0] for name, values in trace.draws.items()}
    np.savez(
        path(width, f"reference{chain}"),
        **{name: values.astype(np.float32) for name, values in draws.items()},
        acceptance=trace.diagnostic[0],
        step_size=setting.hmc_step,
        n_trajectories=setting.n_trajectories,
        passes=trace.cost / model.n_data,
        seconds=seconds,
        burn_in_seconds=middle - begin,
    )
    print(
        f"reference {chain}, width {width}: acceptance "
        f"{trace.diagnostic.mean():.3f}, misfit {draws['misfit'].mean():.2f}, "
        f"identity {draws['identity'][:, :32].mean():.3f} along the noise and "
        f"{draws['identity'][:, 32:].mean():.3f} elsewhere, "
        f"{trace.cost / model.n_data:.3g} passes, {seconds:.0f} s, finite "
        f"{not trace.diverged.any()}",
        flush=True,
    )


def energies(
    model: core.Model, positions: jax.Array
) -> tuple[np.ndarray, np.ndarray]:
    """Return the loss without the prior and |x|^2 / D of every chain."""
    size = np.asarray((positions**2).sum(1))
    loss = np.asarray(
        core.compiled(lambda x: jax.lax.map(model.loss, x))(positions)
    )
    return loss - size / 2, size / model.dim


def store_warm_up(
    width: int, name: str, start: jax.Array, key: jax.Array, n_before: int
) -> None:
    """Run the warm-up of our sampler from given positions and store it.

    The file holds the last states, the step size and the friction, the step
    sizes of the phases, the condition that limits the last one, the passes per
    chain, and the energies of all chains before and after.

    Args:
        width: Number of units in each hidden layer.
        name: Name of the file.
        start: Positions, shape (C, D).
        key: Random key.
        n_before: Number of steps that led to the start and belong to its cost.
    """
    model = network_common.network(width)
    begin = time.time()
    found = directional.warm_up(
        model, key, batch_size=BATCH_SIZE, n_chains=N_CHAINS, start=start
    )
    seconds = time.time() - begin
    passes = found.cost / N_CHAINS / model.n_data
    passes += n_before * BATCH_SIZE / model.n_data
    before = energies(model, start)
    after = energies(model, found.states.position)
    np.savez(
        path(width, name),
        position=np.asarray(found.states.position),
        velocity=np.asarray(found.states.velocity),
        step_size=float(found.params.step_size),
        friction=float(found.params.friction),
        step_sizes=np.asarray(found.step_sizes),
        limit=found.limit,
        passes=passes,
        misfit=np.stack([before[0], after[0]]),
        size=np.stack([before[1], after[1]]),
        seconds=seconds,
    )
    print(
        f"{name} warm-up, width {width}: step {found.params.step_size:.4g}, "
        f"limited by the {found.limit}, phases "
        f"{' '.join(f'{h:.3g}' for h in found.step_sizes)}, {passes:.1f} "
        f"passes per chain, misfit {before[0].mean():.1f} before and "
        f"{after[0].mean():.1f} after, |x|^2 / D {before[1].mean():.3f} and "
        f"{after[1].mean():.3f}, {seconds:.0f} s",
        flush=True,
    )


def first(width: int) -> None:
    """Run the default warm-up of our sampler with eight chains.

    `directional.warm_up` makes the same descent if it gets no start. It is a
    separate call here, so that the energies after the descent can be stored.
    """
    model = network_common.network(width)
    keys = jax.random.split(jax.random.key(SEEDS["first"]), 3)
    center = chains.start_positions(model, keys[0], N_CHAINS, scale=START_SCALE)
    low = chains.descend(
        model, keys[1], center, batch_size=BATCH_SIZE, n_steps=N_DESCENT
    )
    store_warm_up(width, "first", low, keys[2], N_DESCENT)


def second(width: int) -> None:
    """Repeat the warm-up at the end of the run `settle`, without a descent."""
    with np.load(path(width, "settle")) as file:
        start = jnp.asarray(file["position"])
    store_warm_up(width, "second", start, jax.random.key(SEEDS["second"]), 0)


class Contender(NamedTuple):
    """A mini-batch sampler of the figure.

    Attributes:
        kernel: Maps a model to the kernel.
        adaptive: Whether the state has an adaptive friction.
        start: The warm-up whose states and step size it uses.
    """

    kernel: Callable[[core.Model], core.Step]
    adaptive: bool
    start: str = "second"


CONTENDERS = {
    "settle": Contender(steps.directional, False, "first"),
    "ours": Contender(steps.directional, False),
    "sgnht": Contender(baselines.sgnht, True),
    "mccadl": Contender(baselines.mccadl, True),
    "one": Contender(one_estimate.one_estimate, False),
    "undamped": Contender(
        lambda model: steps.directional(model, damped=False), False
    ),
}


def with_temperatures(
    model: core.Model, make: Callable[[core.Model], core.Step]
) -> core.Step:
    """Let a kernel report two temperatures before its kick.

    Args:
        model: The posterior.
        make: Maps a model to a kernel that evaluates one batch per step. The
            kick of this batch must be the first change of the velocity.

    Returns:
        The kernel. Its record is |v|^2 / D for the velocity before the step.
        The thermometer is (v . n)^2 with the unit vector n along the difference
        of the two half-batch means. Both are 1 on average at the correct
        temperature. The diagnostic is that of the original kernel.
    """
    evaluated: list[core.Batch] = []

    def batch(position: jax.Array, indices: jax.Array) -> core.Batch:
        evaluated.append(model.batch(position, indices))
        return evaluated[-1]

    kernel = make(model._replace(batch=batch))

    def step(
        state: Any, params: Any, indices: jax.Array, key: jax.Array
    ) -> tuple[Any, core.Info]:
        velocity = state.velocity
        state, info = kernel(state, params, indices, key)
        return state, core.Info(
            velocity @ velocity / model.dim,
            info.cost,
            rts_compat.thermometer(evaluated.pop(), velocity),
            info.diagnostic,
        )

    return step


def several(kernel: core.Step, number: int) -> core.Step:
    """Combine consecutive steps into one.

    Its record holds the last position, the last velocity and the mean of the
    records of the steps. The thermometer and the diagnostic are means, too.
    """

    def step(
        state: Any, params: Any, indices: jax.Array, key: jax.Array
    ) -> tuple[Any, core.Info]:
        keys = jax.random.split(key, number)

        def one(carry: Any, xs: Any) -> tuple[Any, core.Info]:
            chosen, step_key = xs
            return kernel(carry, params, chosen, step_key)

        state, info = jax.lax.scan(one, state, (indices, keys))
        return state, core.Info(
            (state.position, state.velocity, info.record.mean()),
            info.cost.sum(),
            info.thermometer.mean(),
            info.diagnostic.mean(),
        )

    return step


def look_at_states(
    model: core.Model, width: int
) -> Callable[[tuple[jax.Array, jax.Array, jax.Array]], dict[str, jax.Array]]:
    """Extend `observer` by the squared velocity along the 64 directions."""
    axes = network_common.directions(model, load_typical(width))[1]
    look = observer(model, width)

    def observe(
        record: tuple[jax.Array, jax.Array, jax.Array],
    ) -> dict[str, jax.Array]:
        position, velocity, average = record
        kinetic = (axes @ velocity) ** 2
        return look(position) | {"kinetic": kinetic, "average": average}

    return observe


def start_of(contender: Contender, width: int) -> tuple[Any, Any]:
    """Return the states and the parameters that a warm-up has found."""
    with np.load(path(width, contender.start)) as file:
        position, velocity = (
            jnp.asarray(file[name]) for name in ("position", "velocity")
        )
        step_size, friction = float(file["step_size"]), float(file["friction"])
    if contender.adaptive:
        adapted = jnp.full(position.shape[0], friction)
        state = baselines.NoseHooverState(position, velocity, adapted)
        return state, baselines.NoseHooverParams(step_size, friction)
    state = steps.ThermostatState(position, velocity)
    return state, steps.ThermostatParams(step_size, friction)


def run_groups(
    kernel: core.Step,
    state: Any,
    params: Any,
    n_data: int,
    key: jax.Array,
    n_blocks: int,
    n_at_once: int,
    observe: Callable[[Any], Any],
) -> tuple[Any, chains.Trace]:
    """Run all chains, a few at a time, and join their traces.

    Args:
        kernel: Kernel that makes `EVERY` steps.
        state: States of the chains, leading axis C.
        params: Parameters of the kernel.
        n_data: Number N of data.
        key: Random key.
        n_blocks: Number of blocks of `LOOKS` calls of the kernel.
        n_at_once: Number of chains that run together.
        observe: Function of the record whose averages are kept.

    Returns:
        The last states and the trace, with a list of the costs of the groups.
    """

    def inputs(key: jax.Array, count: int) -> jax.Array:
        chosen = core.independent_batches(
            key, count * EVERY, n_data, BATCH_SIZE
        )
        return chosen.reshape(count, EVERY, BATCH_SIZE)

    results = []
    begin = time.time()
    for first in range(0, N_CHAINS, n_at_once):
        group = operator.itemgetter(slice(first, first + n_at_once))
        last, trace = chains.run_chains(
            kernel,
            jax.tree.map(group, state),
            params,
            inputs,
            jax.random.fold_in(key, first),
            n_blocks * LOOKS,
            observe=observe,
            thin=LOOKS,
            average=True,
            block_length=LOOKS,
        )
        costs = np.array([trace.cost])
        results.append((jax.device_get(last), trace._replace(cost=costs)))
        print(f"  chains {first} on, {time.time() - begin:.0f} s", flush=True)
    return jax.tree.map(lambda *rows: np.concatenate(rows), *results)


def sampler(width: int, name: str) -> None:
    """Run one mini-batch sampler from the states of a warm-up.

    The file holds, for each chain, averages over blocks of about ten passes of
    the thermometer, of the excess over the cut (our sampler only), of
    |v|^2 / D, of the squared velocity along the 64 directions and of the
    observations with full gradients. It also holds the averages of the
    predictions from the start of the run up to 40 budgets, and the last states.
    """
    contender = CONTENDERS[name]
    model = network_common.network(width)
    state, params = start_of(contender, width)
    n_blocks = N_SETTLE if name == "settle" else SETTINGS[width].n_blocks
    seed = SEEDS["settle" if name == "settle" else "sampler"]
    begin = time.time()
    last, trace = run_groups(
        several(with_temperatures(model, contender.kernel), EVERY),
        state,
        params,
        model.n_data,
        jax.random.key(seed),
        n_blocks,
        SETTINGS[width].n_at_once,
        look_at_states(model, width),
    )
    seconds = time.time() - begin
    draws = dict(trace.draws)
    ends = np.unique(np.geomspace(1, n_blocks, N_BUDGETS).round().astype(int))
    running = np.cumsum(draws.pop("probability"), axis=1)[:, ends - 1]
    running /= ends[:, None, None]
    np.savez(
        path(width, name),
        position=last.position,
        velocity=last.velocity,
        probability=running.astype(np.float32),
        budgets=ends * LOOKS * EVERY * BATCH_SIZE / model.n_data,
        thermometer=trace.thermometer,
        excess=trace.diagnostic,
        **{key: value.astype(np.float32) for key, value in draws.items()},
        diverged=trace.diverged,
        seconds=seconds,
    )
    half = n_blocks // 2
    noisy, random = np.split(draws["identity"][:, half:].mean((0, 1)), 2)
    misfits = draws["misfit"]
    print(
        f"{name}, width {width}: thermometer "
        f"{trace.thermometer[:, half:].mean():.3f}, average "
        f"{draws['average'][:, half:].mean():.4f}, misfit "
        f"{misfits[:, :half].mean():.2f} and {misfits[:, half:].mean():.2f} in "
        f"the two halves, excess {trace.diagnostic.mean():.3g}, identity "
        f"{noisy.mean():.3f} along the noise, {random.mean():.3f} elsewhere, "
        f"diverged {int(trace.diverged.sum())}, {seconds:.0f} s",
        flush=True,
    )


def plain_step(width: int) -> tuple[core.Model, core.Step]:
    """Build the plain stochastic gradient step x - rate * gradient.

    The gradient of the batch is computed by one ordinary backward pass.
    """
    data = network_common.digits()
    model = network_common.network(width)
    images = jnp.asarray(data.train_images)
    labels = jnp.asarray(data.train_labels)

    def loss(position: jax.Array, indices: jax.Array) -> jax.Array:
        named = networks.parameters(
            position, images.shape[1], network_common.layers(width)
        )
        logits = networks.predict(named, images[indices], "tanh")
        chosen = jnp.take_along_axis(logits, labels[indices][:, None], 1)[:, 0]
        misfit = (jax.nn.logsumexp(logits, axis=1) - chosen).mean()
        return model.n_data * misfit + position @ position / 2

    def step(
        state: jax.Array, params: Any, indices: jax.Array, key: jax.Array
    ) -> tuple[jax.Array, core.Info]:
        del key
        state = state - params * jax.grad(loss)(state, indices)
        return state, core.Info((), indices.size)

    return model, step


def timed_calls(width: int, n_chains: int) -> tuple[int, list[Any]]:
    """Compile many steps of ours, of a Langevin step and of the plain step.

    The compiler drops everything that a call does not return. The first call
    returns the mean reading of the thermometer, as all runs do. The second one
    makes the same steps without the thermometer. The third one also leaves out
    the friction for the noise. It is a Langevin step: a gradient step for the
    velocity, a drift, and one normal number for each parameter.

    Returns:
        The number of parameters and four functions of (indices, keys). The
        indices have the shape (C, T, B).
    """
    model, plain = plain_step(width)
    x = jax.random.normal(jax.random.key(0), (n_chains, model.dim))
    moving = steps.ThermostatState(x, x[:, ::-1])
    slow = steps.ThermostatParams(1e-4, 0.7)
    calls = []
    for kernel, state, params, reads in (
        (steps.directional(model), moving, slow, True),
        (steps.directional(model), moving, slow, False),
        (steps.directional(model, damped=False), moving, slow, False),
        (plain, x, 1e-7, False),
    ):
        one = functools.partial(
            core.run, kernel, params=params, observe=lambda _: ()
        )

        def several_chains(
            state: Any,
            indices: jax.Array,
            keys: jax.Array,
            one: Any = one,
            reads: bool = reads,
        ) -> Any:
            state, info = jax.vmap(lambda s, i, k: one(s, inputs=i, key=k))(
                state, indices, keys
            )
            return (state, info.thermometer.mean()) if reads else state

        call = core.compiled(several_chains)
        calls.append(functools.partial(call, state))
    return model.dim, calls


def spent(call: Callable[..., Any], *arguments: Any) -> float:
    """Return the wall time of a call in seconds."""
    begin = time.perf_counter()
    jax.block_until_ready(call(*arguments))
    return time.perf_counter() - begin


def timing() -> None:
    """Measure the time of a step for several sizes of the network and batch.

    One chain, and four chains together as `run_chains` does it, in one thread.
    A timed call of the plain step lasts about 0.15 s. The kinds of calls
    alternate, so a change of the load of the machine affects all of them.
    """
    widths = (12, 30, 55, 100, 180, 300, 550, 1000)
    batch_sizes = (16, 32, 64)
    counts = (1, 4)
    n_repeats = 15
    shape = (len(counts), len(widths), len(batch_sizes), 4, n_repeats)
    result = np.empty(shape)
    dims = np.empty(len(widths), dtype=int)
    key = jax.random.key(0)
    for place in np.ndindex(shape[:3]):
        n_chains, width = counts[place[0]], widths[place[1]]
        batch_size = batch_sizes[place[2]]
        dims[place[1]], calls = timed_calls(width, n_chains)
        keys = jax.random.split(key, n_chains)
        length = 4
        for _ in range(3):
            indices = jax.random.randint(
                key, (n_chains, length, batch_size), 0, network_common.N_TRAIN
            )
            for call in calls:
                spent(call, indices, keys)
            duration = spent(calls[-1], indices, keys)
            if duration > 0.1:
                break
            length = int(np.ceil(length * min(100.0, 0.15 / duration)))
        for repeat in range(n_repeats):
            for kind, call in enumerate(calls):
                result[place][kind, repeat] = spent(call, indices, keys)
        result[place] /= length * n_chains
        fastest = result[place].min(1) * 1e6
        ratio = np.median(result[place][:-1] / result[place][-1], axis=1)
        print(
            f"{n_chains} chains, D = {dims[place[1]]:8d}, B = {batch_size}: "
            f"ours {ratio[0]:.2f}, without thermometer {ratio[1]:.2f}, "
            f"Langevin {ratio[2]:.2f} times the plain step, fastest "
            f"{' '.join(f'{seconds:.1f}' for seconds in fastest)} us",
            flush=True,
        )
    np.savez(
        DATA / "network_timing.npz",
        dims=dims,
        widths=widths,
        batch_sizes=batch_sizes,
        n_chains=counts,
        seconds=result,
    )


def main() -> None:
    """Read the command line."""
    action, *rest = sys.argv[1:]
    if action == "timing":
        timing()
        return
    width = int(rest[0])
    if action == "typical":
        typical(width)
    elif action == "reference":
        reference(width, int(rest[1]))
    elif action == "first":
        first(width)
    elif action == "second":
        second(width)
    elif action == "sampler":
        sampler(width, rest[1])
    else:
        raise ValueError(f"unknown action: {action=}")


if __name__ == "__main__":
    main()
