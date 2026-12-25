"""Error of the posterior variances against passes over the data.

Usage: race.py NAME ours [passes] [1] [batch size]
       race.py NAME ours_cv [passes] [1] [batch size]
       race.py NAME SAMPLER [passes] [multiple of the step] [batch size]
       race.py NAME sghmc_tuned PASSES MULTIPLE BATCH_SIZE RATIO
       race.py NAME table
Every sampler starts where the descent of our warm-up ends, and the passes of
this descent count for all of them. Our sampler tunes itself. It runs in four
independent groups of eight chains, each with a warm-up of its own, whose
passes count. Every rival runs with a constant step and is tuned with knowledge
of the truth: the figure shows the multiple with the smallest last error.

The units of the steps are as follows. For the samplers whose friction comes
from the noise or from a thermostat, and for the step without any, the unit is
the median of our four steps, and the friction is 0.7. The samplers that visit
the data in an order (`shuffled`, `ubu`) need epochs that are short compared
with the fastest oscillation, so their unit is the smallest posterior standard
deviation times B / N. The unit of `sgld_cv` is the smallest standard
deviation. The friction of these three is one over the largest. The
adaptive friction of SGNHT starts at the value that balances the mean noise.
`sghmc_tuned` is SGHMC with another added friction. RATIO is this friction over
h V / 2, the one that balances the mean noise V of a batch per coordinate.

`ours_cv` is our sampler with a reference point, still without knowledge of the
truth. After the default warm-up the mean of the eight positions of a group is
the reference point, and the square root of the smallest eigenvalue of the
Hessian there is the friction. A second warm-up with the new score estimates
follows. The gradient and the Hessian take 1 + D passes for each group. The
gradients of the data at the reference point can be stored, as for `sgld_cv`,
so that a batch costs B datum-gradients for both.

An estimate at the budget t pools the draws of eight chains from the second half
of the run so far. The error is the root mean square of (estimated / true
variance - 1) over all directions of `axes.py` and the four groups. Our sampler
runs first, because it stores the common start and the unit. The file
data/race_NAME_SAMPLER_xMULTIPLE_B16.npz holds the errors at 60 budgets.
"""

from __future__ import annotations

import sys
import time
from typing import Any

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import chains
from rtsampler import core
from rtsampler import steps

import bench
import problems
import rivals

N_CHAINS = 32
N_GROUPS = 4
N_BUDGETS = 60
SEED = 11
DESCENT_PHASES = 4
START_SCALE = 0.1
IN_EPOCHS = ("shuffled", "ubu")
OWN_SCALE = (*IN_EPOCHS, "sgld_cv")


def rival(name: str, model: core.Model, anchor: Any) -> tuple[Any, Any, Any]:
    """Return the kernel, the rule for the batches and the kind of state."""
    independent = core.independent_batches
    if name == "shuffled":
        kernel = steps.directional(model, damped=False)
        return kernel, core.shuffled_epochs, "plain"
    if name == "ubu":
        return rivals.sms_ubu(model), rivals.symmetric_epochs, "plain"
    if name == "sgld_cv":
        return rivals.sgld_cv(model, anchor), independent, "position"
    sampler = bench.BY_NAME[name.removesuffix("_tuned")]
    return sampler.kernel(model), independent, sampler


def errors_at_budgets(
    first: np.ndarray, second: np.ndarray
) -> tuple[np.ndarray, np.ndarray]:
    """Turn block averages of z and z^2 into errors at the ends of the blocks.

    Args:
        first: Block averages of z, shape (C, n_blocks, D).
        second: Block averages of z^2, the same shape.

    Returns:
        The errors of the variances and of the means, shape (n_blocks,). The
        error of a mean is in units of the posterior standard deviation.
    """
    n_chains, n_blocks, dim = first.shape
    shape = (N_GROUPS, n_chains // N_GROUPS, n_blocks, dim)
    grouped = [
        np.asarray(x, float).reshape(shape).mean(1) for x in (first, second)
    ]
    sums = [np.concatenate([0 * x[:, :1], x.cumsum(1)], 1) for x in grouped]
    variances = np.full(n_blocks, np.nan)
    means = np.full(n_blocks, np.nan)
    for end in range(2, n_blocks + 1):
        start = end // 2
        mean, square = ((x[:, end] - x[:, start]) / (end - start) for x in sums)
        variances[end - 1] = np.sqrt(np.mean((square - mean**2 - 1.0) ** 2))
        means[end - 1] = np.sqrt(np.mean(mean**2))
    return variances, means


def common_start(
    model: core.Model, key: jax.Array, batch_size: int
) -> tuple[jax.Array, float]:
    """Return the end of the descent for the rivals and its passes."""
    phase = max(1000, -(-model.n_data // (2 * batch_size)))
    n_steps = DESCENT_PHASES * phase
    start_key, descent_key = jax.random.split(key)
    positions = chains.start_positions(
        model, start_key, N_CHAINS, scale=START_SCALE
    )
    positions = chains.descend(
        model,
        descent_key,
        positions,
        batch_size=batch_size,
        n_steps=n_steps,
    )
    return positions, n_steps * batch_size / model.n_data


def tuned_groups(
    problem: problems.Problem, key: jax.Array, batch_size: int
) -> tuple[Any, np.ndarray, float]:
    """Run the warm-up of every group.

    Returns:
        The states of all chains, the step of every group and the passes of a
        chain for the warm-up, which are the same in all groups.
    """
    found = [
        bench.warm(
            problem,
            group_key,
            batch_size=batch_size,
            n_chains=N_CHAINS // N_GROUPS,
        )
        for group_key in jax.random.split(key, N_GROUPS)
    ]
    states = jax.tree.map(
        lambda *parts: jnp.concatenate(parts), *[one.states for one in found]
    )
    sizes = np.array([float(one.params.step_size) for one in found])
    cost = found[0].cost / (N_CHAINS // N_GROUPS) / problem.model.n_data
    return states, sizes, cost


def anchored_groups(
    problem: problems.Problem, key: jax.Array, batch_size: int
) -> tuple[Any, list[Any], list[Any], float]:
    """Run both warm-ups of every group for score estimates with an anchor.

    Returns:
        The states of all chains, the kernel and the parameters of every group,
        and the passes of a chain.
    """
    model = problem.model
    n_chains = N_CHAINS // N_GROUPS
    hessian = problems.hessian_of(model)
    states, kernels, params, cost = [], [], [], 0
    for group_key in jax.random.split(key, N_GROUPS):
        # The first warm-up is the one of `ours`.
        first = bench.warm(
            problem, group_key, batch_size=batch_size, n_chains=n_chains
        )
        point = first.states.position.mean(0)
        curvature = np.linalg.eigvalsh(np.asarray(hessian(point)))
        anchored = core.with_reference_point(model, point)
        second = bench.warm(
            problem._replace(model=anchored),
            jax.random.fold_in(group_key, 1),
            batch_size=batch_size,
            n_chains=n_chains,
            start=np.asarray(first.states.position),
            friction=float(np.sqrt(curvature[0])),
        )
        states.append(second.states)
        kernels.append(steps.directional(anchored))
        params.append(second.params)
        cost = (first.cost + second.cost) / model.n_data + 1 + model.dim
        print(f"friction {np.sqrt(curvature[0]):.4g}, {second.params}")
    joined = jax.tree.map(lambda *parts: jnp.concatenate(parts), *states)
    return joined, kernels, params, float(cost) / n_chains


def main() -> None:
    """Run one sampler on one problem and store its errors."""
    name, which = sys.argv[1:3]
    if which == "table":
        table(name)
        return
    passes = float(sys.argv[3]) if len(sys.argv) > 3 else 200.0
    multiple = float(sys.argv[4]) if len(sys.argv) > 4 else 1.0
    batch_size = int(sys.argv[5]) if len(sys.argv) > 5 else 16
    ratio = float(sys.argv[6]) if len(sys.argv) > 6 else None
    problem = problems.ALL[name]()
    model = problem.model
    key, start_key, warm_key = jax.random.split(jax.random.key(SEED), 3)
    begin = time.time()
    shared = problems.DATA / f"race_{name}_warm_B{batch_size}.npz"
    per_epoch = model.n_data // batch_size
    # A block is a whole number of double epochs, so that the samplers that
    # visit the data in an order finish their epochs in every block.
    block = max(1, round(passes / N_BUDGETS / 2)) * 2 * per_epoch
    n_blocks = int(np.ceil(passes * per_epoch / block))
    whitener = jnp.asarray(problem.whitener())
    mean = jnp.asarray(problem.mean)
    every = 8 if model.dim > 300 else 1

    def observe(position: jax.Array) -> tuple[jax.Array, jax.Array]:
        z = whitener @ (position - mean)
        return z, z**2

    kernels: list[Any] = []
    if which == "ours_cv":
        batches = core.independent_batches
        states, kernels, groups, used = anchored_groups(
            problem, warm_key, batch_size
        )
        h: Any = float(np.median([float(one.step_size) for one in groups]))
    elif which == "ours":
        kernel, batches, _ = rival("ours", model, None)
        states, sizes, used = tuned_groups(problem, warm_key, batch_size)
        positions, descent = common_start(model, start_key, batch_size)
        np.savez(
            shared,
            step_sizes=sizes,
            passes=used,
            start=np.asarray(positions),
            descent=descent,
        )
        h = float(np.median(sizes))
        groups = [
            steps.ThermostatParams(float(size), bench.FRICTION)
            for size in sizes
        ]
    else:
        stored = np.load(shared)
        used = float(stored["descent"])
        start = jnp.asarray(stored["start"])
        anchor = jnp.asarray(problem.mean)
        kernel, batches, kind = rival(which, model, anchor)
        unit, friction = float(np.median(stored["step_sizes"])), bench.FRICTION
        if which in OWN_SCALE:
            smallest, largest = problem.spreads()
            unit, friction = smallest, 1 / largest
        if which in IN_EPOCHS:
            unit /= per_epoch
        h = unit * multiple
        velocity = jax.random.normal(key, start.shape)
        params: Any = steps.ThermostatParams(h, friction)
        states = steps.ThermostatState(start, velocity)
        if kind == "position":
            states = start
        elif not isinstance(kind, str):
            noise = bench.mean_noise(
                model, jnp.broadcast_to(anchor, start.shape), batch_size, key
            )
            if ratio is not None:
                friction = ratio * h * noise / 2
            params = kind.params(h, friction, noise)
            states = kind.state(start, velocity, h, friction, noise)
        groups = [params]
    kernels = kernels or [kernel] * len(groups)
    if every > 1:
        kernels = [bench.several(one, every) for one in kernels]
        block = -(-block // every) * every

    def inputs(inputs_key: jax.Array, count: int) -> jax.Array:
        number = count * every
        chosen = batches(inputs_key, number, model.n_data, batch_size)
        shape = (count, every, batch_size)
        return chosen.reshape(shape) if every > 1 else chosen

    thin = block // every
    size = N_CHAINS // len(groups)
    parts = []
    diverged = 0
    for number, group in enumerate(groups):
        part = slice(number * size, (number + 1) * size)
        _, trace = chains.run_chains(
            kernels[number],
            jax.tree.map(lambda leaf: leaf[part], states),  # noqa: B023
            group,
            inputs,
            jax.random.fold_in(key, 1 + number),
            thin * n_blocks,
            observe=observe,
            thin=thin,
            average=True,
            block_length=thin,
        )
        parts.append([np.asarray(leaf) for leaf in trace.draws])
        diverged += int(trace.diverged.sum())
    first, second = (np.concatenate(leaves) for leaves in zip(*parts))
    variances, means = errors_at_budgets(first, second)
    per_block = block * batch_size / model.n_data
    budgets = used + np.arange(1, n_blocks + 1) * per_block
    seconds = time.time() - begin
    setting = f"x{multiple:g}" + (f"_r{ratio:g}" if ratio is not None else "")
    np.savez(
        problems.DATA / f"race_{name}_{which}_{setting}_B{batch_size}.npz",
        budgets=budgets,
        variances=variances,
        means=means,
        step_size=h,
        multiple=multiple,
        ratio=np.nan if ratio is None else ratio,
        diverged=diverged,
        seconds=seconds,
        warm_up=used,
    )
    marks = [n_blocks // 4 - 1, n_blocks // 2 - 1, n_blocks - 1]
    shown = "  ".join(
        f"{budgets[i]:.0f}: {variances[i]:.3f} ({means[i]:.3f})" for i in marks
    )
    print(
        f"{name:16s} {which:9s} {setting:<7s} h={h:.4g} {shown}  diverged "
        f"{diverged}, {seconds:.0f} s",
        flush=True,
    )


def table(name: str) -> None:
    """Print the last errors of all runs of a problem."""
    for path in sorted(problems.DATA.glob(f"race_{name}_*_x*.npz")):
        run = np.load(path)
        print(
            f"{path.stem:44s} {run['budgets'][-1]:6.0f} passes  variances "
            f"{run['variances'][-1]:.4f}  means {run['means'][-1]:.4f}  "
            f"{int(run['diverged'])} diverged  {float(run['seconds']):.0f} s"
        )


if __name__ == "__main__":
    main()
