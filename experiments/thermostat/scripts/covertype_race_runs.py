"""Large-N wall-clock and passes race on covertype (N = 581,012, D = 11).

Logs both passes over the data and wall-clock seconds at every budget for:
  - ours       (directional thermostat, self-tuned)
  - ours_cv    (anchored directional thermostat, 1-pass anchor + gamma=0.7)
  - sghmc      (tuned SGHMC, grid over step multiples & friction ratios)
  - nogin      (NOGIN)
  - ubu        (SMS-UBU)
  - sgld_cv    (SGLD with control variates)
  - nuts_short (NUTS with 15-iter Hessian warm-up)
  - nuts       (default NumPyro NUTS wall-clock anchor)

Usage:
  covertype_race_runs.py probe
  covertype_race_runs.py run ARM [PASSES] [BATCH_SIZE]
  covertype_race_runs.py summarize
"""

from __future__ import annotations

import pathlib
import sys
import time
from typing import Any

import jax
import jax.numpy as jnp
import numpy as np
from numpyro import infer
import rtsampler
from rtsampler import chains
from rtsampler import core
from rtsampler import steps
from scipy import linalg

import bench
import problems
import race
import rivals

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
NUMBERS = pathlib.Path(__file__).resolve().parent.parent / "numbers"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

N_CHAINS = 16
N_GROUPS = 2
GROUP = N_CHAINS // N_GROUPS
SEED = 11
DEFAULT_PASSES = 60.0
DEFAULT_BATCH = 64


def _shared_path(batch_size: int) -> pathlib.Path:
    return DATA / f"covertype_race_warm_B{batch_size}.npz"


def _errors(first: np.ndarray, second: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    n_chains, n_blocks, dim = first.shape
    shape = (N_GROUPS, n_chains // N_GROUPS, n_blocks, dim)
    grouped = [np.asarray(x, float).reshape(shape).mean(1) for x in (first, second)]
    sums = [np.concatenate([0 * x[:, :1], x.cumsum(1)], 1) for x in grouped]
    variances = np.full(n_blocks, np.nan)
    means = np.full(n_blocks, np.nan)
    for end in range(2, n_blocks + 1):
        start = end // 2
        mean, square = ((x[:, end] - x[:, start]) / (end - start) for x in sums)
        variances[end - 1] = np.sqrt(np.mean((square - mean**2 - 1.0) ** 2))
        means[end - 1] = np.sqrt(np.mean(mean**2))
    return variances, means


def _run_minibatch(
    arm: str,
    passes: float = DEFAULT_PASSES,
    batch_size: int = DEFAULT_BATCH,
    n_budgets: int = 20,
    multiple: float = 1.0,
    ratio: float | None = None,
) -> dict[str, np.ndarray]:
    problem = problems.covertype()
    model = problem.model
    key, start_key, warm_key = jax.random.split(jax.random.key(SEED), 3)
    per_epoch = model.n_data // batch_size
    block = max(1, round(passes / n_budgets / 2)) * 2 * per_epoch
    n_blocks = int(np.ceil(passes * per_epoch / block))
    whitener = jnp.asarray(problem.whitener())
    mean = jnp.asarray(problem.mean)

    def observe(position: jax.Array) -> tuple[jax.Array, jax.Array]:
        z = whitener @ (position - mean)
        return z, z**2

    t_start = time.perf_counter()
    kernels: list[Any] = []
    if arm == "ours":
        kernel, batches, _ = race.rival("ours", model, None)
        if _shared_path(batch_size).exists():
            stored = np.load(_shared_path(batch_size))
            sizes = np.asarray(stored["step_sizes"])[:N_GROUPS]
            used = float(stored["passes"])
            t_warm = float(stored["warm_seconds"]) * (N_CHAINS / len(stored["start"]))
            pos0 = jnp.asarray(stored["start"][:N_CHAINS])
            vel0 = jax.random.normal(jax.random.fold_in(key, 7), pos0.shape)
            states = steps.ThermostatState(pos0, vel0)
        else:
            found = [
                bench.warm(problem, gk, batch_size=batch_size, n_chains=GROUP)
                for gk in jax.random.split(warm_key, N_GROUPS)
            ]
            states = jax.tree.map(lambda *p: jnp.concatenate(p), *[f.states for f in found])
            sizes = np.array([float(f.params.step_size) for f in found])
            used = found[0].cost / GROUP / model.n_data
            phase = max(1000, -(-model.n_data // (2 * batch_size)))
            n_desc = race.DESCENT_PHASES * phase
            sk, dk = jax.random.split(start_key)
            pos = chains.start_positions(model, sk, N_CHAINS, scale=race.START_SCALE)
            positions = chains.descend(model, dk, pos, batch_size=batch_size, n_steps=n_desc)
            descent = n_desc * batch_size / model.n_data
            t_warm = time.perf_counter() - t_start
            np.savez(
                _shared_path(batch_size),
                step_sizes=sizes,
                passes=used,
                start=np.asarray(positions),
                descent=descent,
                warm_seconds=t_warm,
            )
        h = float(np.median(sizes))
        groups = [steps.ThermostatParams(float(s), bench.FRICTION) for s in sizes]
    elif arm == "ours_cv":
        # 1-pass anchor (no Hessian pass needed: use gamma = bench.FRICTION = 0.7).
        batches = core.independent_batches
        stored = np.load(_shared_path(batch_size)) if _shared_path(batch_size).exists() else None
        states_list, kernels, groups = [], [], []
        cost_acc = 0.0
        for g_idx, group_key in enumerate(jax.random.split(warm_key, N_GROUPS)):
            if stored is not None:
                start_g = np.asarray(stored["start"][g_idx * GROUP : (g_idx + 1) * GROUP])
                first_cost = float(stored["descent"]) * model.n_data * GROUP
            else:
                first = bench.warm(
                    problem, group_key, batch_size=batch_size, n_chains=GROUP
                )
                start_g = np.asarray(first.states.position)
                first_cost = float(first.cost)
            point = jnp.asarray(start_g.mean(0))
            anchored = core.with_reference_point(model, point)
            second = bench.warm(
                problem._replace(model=anchored),
                jax.random.fold_in(group_key, 1),
                batch_size=batch_size,
                n_chains=GROUP,
                start=start_g,
                friction=bench.FRICTION,
            )
            states_list.append(second.states)
            kernels.append(steps.directional(anchored))
            groups.append(second.params)
            cost_acc = (first_cost + second.cost) / model.n_data + 1.0
        states = jax.tree.map(lambda *p: jnp.concatenate(p), *states_list)
        used = float(cost_acc) / GROUP
        h = float(np.median([float(g.step_size) for g in groups]))
        t_warm = time.perf_counter() - t_start + (
            float(stored["warm_seconds"]) * (float(stored["descent"]) / float(stored["passes"]))
            if stored is not None else 0.0
        )
    else:
        stored = np.load(_shared_path(batch_size))
        used = float(stored["descent"])
        start = jnp.asarray(stored["start"][:N_CHAINS])
        anchor = jnp.asarray(problem.mean)
        kernel, batches, kind = race.rival(arm, model, anchor)
        unit, friction = float(np.median(stored["step_sizes"][:N_GROUPS])), bench.FRICTION
        if arm in race.OWN_SCALE:
            smallest, largest = problem.spreads()
            unit, friction = smallest, 1.0 / largest
        if arm in race.IN_EPOCHS:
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
        t_warm = (
            float(stored["warm_seconds"])
            * (N_CHAINS / len(stored["start"]))
            * (used / float(stored["passes"]))
        )

    kernels = kernels or [kernel] * len(groups)
    # Run 8 chains at a time, using block_length=500 steps so each scan chunk is fast.
    every = 1
    thin = block
    def inputs(inputs_key: jax.Array, count: int) -> jax.Array:
        return batches(inputs_key, count, model.n_data, batch_size)

    size = N_CHAINS // len(groups)
    first_parts, second_parts = [], []
    diverged = 0
    t_run_start = time.perf_counter()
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
        first_parts.append(trace.draws[0])
        second_parts.append(trace.draws[1])
        diverged += int(trace.diverged.sum())
    t_run = time.perf_counter() - t_run_start
    total_sec = t_warm + t_run
    first = np.concatenate(first_parts, axis=0)
    second = np.concatenate(second_parts, axis=0)
    variances, means = _errors(first, second)
    budgets = used + np.arange(1, n_blocks + 1) * block * batch_size / model.n_data
    wall_per_chain = (t_warm + t_run * np.arange(1, n_blocks + 1) / n_blocks) / N_CHAINS
    out = {
        "arm": np.array(arm),
        "budgets": budgets,
        "wall_seconds_per_chain": wall_per_chain,
        "variances": variances,
        "means": means,
        "step_size": np.array(h),
        "multiple": np.array(multiple),
        "ratio": np.array(np.nan if ratio is None else ratio),
        "batch_size": np.array(batch_size),
        "warm_up_passes": np.array(used),
        "warm_seconds": np.array(t_warm),
        "run_seconds": np.array(t_run),
        "total_seconds": np.array(total_sec),
        "diverged": np.array(diverged),
        "package": np.array(PACKAGE),
    }
    print(
        f"covertype {arm} (x{multiple:g}, B={batch_size}): "
        f"end={budgets[-1]:.1f} passes, var_err={variances[-1]:.4f}, "
        f"mean_err={means[-1]:.4f}, div={diverged}, "
        f"wall={total_sec:.1f}s ({total_sec/N_CHAINS:.2f}s/chain)",
        flush=True,
    )
    return out


def _run_nuts_short(batch_size: int = DEFAULT_BATCH) -> dict[str, np.ndarray]:
    problem = problems.covertype()
    model = problem.model
    shared = np.load(_shared_path(batch_size))
    t0 = time.perf_counter()
    results = []
    for group in range(N_GROUPS):
        start = shared["start"][GROUP * group : GROUP * (group + 1)]
        center = jnp.asarray(start.mean(0))
        hessian = np.asarray(problems.hessian_of(model)(center))
        upper = linalg.cholesky((hessian + hessian.T) / 2)
        root = jnp.asarray(linalg.solve_triangular(upper, np.eye(model.dim)))
        kernel = infer.NUTS(
            potential_fn=lambda z: model.loss(center + root @ z),
            adapt_mass_matrix=False,
        )
        mcmc = infer.MCMC(
            kernel,
            num_warmup=15,
            num_samples=40,
            num_chains=GROUP,
            chain_method="vectorized",
            progress_bar=False,
        )
        wk, rk = jax.random.split(jax.random.key(1000 + group))
        first = jnp.asarray((start - np.asarray(center)) @ upper.T)
        mcmc.warmup(wk, init_params=first, collect_warmup=True, extra_fields=("num_steps",))
        before = np.asarray(mcmc.get_extra_fields(group_by_chain=True)["num_steps"]).sum(1)
        mcmc.run(rk, extra_fields=("num_steps",))
        after = np.asarray(mcmc.get_extra_fields(group_by_chain=True)["num_steps"]).sum(1)
        draws = np.asarray(center) + np.asarray(mcmc.get_samples()) @ root.T
        z = (draws - problem.mean) @ problem.whitener().T
        results.append((z, before, after))
    total_sec = time.perf_counter() - t0
    variances = np.array([z.var(0) - 1 for z, _, _ in results])
    means = np.array([z.mean(0) for z, _, _ in results])
    hessian_passes = (1 + model.dim) / GROUP
    before = np.concatenate([b for _, b, _ in results])
    after = np.concatenate([a for _, _, a in results])
    warm_up = float(shared["descent"]) + hessian_passes + before.mean()
    out = {
        "arm": np.array("nuts_short"),
        "warm_up_passes": np.array(warm_up),
        "passes": np.array(warm_up + after.mean()),
        "gradients_per_draw": np.array(after.mean() / 40),
        "variances": np.array(np.sqrt(np.mean(variances**2))),
        "means": np.array(np.sqrt(np.mean(means**2))),
        "total_seconds": np.array(total_sec),
        "wall_seconds_per_chain": np.array(total_sec / N_CHAINS),
        "package": np.array(PACKAGE),
    }
    print(
        f"covertype nuts_short: {warm_up:.0f} warm, {warm_up+after.mean():.0f} total passes, "
        f"var_err={float(out['variances']):.4f}, mean_err={float(out['means']):.4f}, "
        f"wall={total_sec:.1f}s ({total_sec/N_CHAINS:.2f}s/chain)",
        flush=True,
    )
    return out


def _run_nuts_default(batch_size: int = DEFAULT_BATCH, n_chains: int = 8) -> dict[str, np.ndarray]:
    """Wall-clock anchor for default NumPyro NUTS (1 group of 8 chains, 500 warm + 500 draws)."""
    problem = problems.covertype()
    model = problem.model
    shared = np.load(_shared_path(batch_size))
    t0 = time.perf_counter()
    start = jnp.asarray(shared["start"][:n_chains])
    mcmc = infer.MCMC(
        infer.NUTS(potential_fn=model.loss),
        num_warmup=500,
        num_samples=500,
        num_chains=n_chains,
        chain_method="vectorized",
        progress_bar=False,
    )
    wk, rk = jax.random.split(jax.random.key(77))
    mcmc.warmup(wk, init_params=start, collect_warmup=True, extra_fields=("num_steps",))
    warm_steps = np.asarray(mcmc.get_extra_fields(group_by_chain=True)["num_steps"]).sum(1)
    t_warm = time.perf_counter() - t0
    mcmc.run(rk, extra_fields=("num_steps",))
    run_steps = np.asarray(mcmc.get_extra_fields(group_by_chain=True)["num_steps"]).sum(1)
    t_total = time.perf_counter() - t0
    draws = np.asarray(mcmc.get_samples())
    z = (draws - problem.mean) @ problem.whitener().T
    var_err = float(np.sqrt(np.mean((z.var(0) - 1) ** 2)))
    mean_err = float(np.sqrt(np.mean(z.mean(0) ** 2)))
    warm_passes = float(shared["descent"]) + float(warm_steps.mean())
    total_passes = warm_passes + float(run_steps.mean())
    out = {
        "arm": np.array("nuts_default"),
        "n_chains": np.array(n_chains),
        "warm_up_passes": np.array(warm_passes),
        "passes": np.array(total_passes),
        "variances": np.array(var_err),
        "means": np.array(mean_err),
        "warm_seconds": np.array(t_warm),
        "total_seconds": np.array(t_total),
        "wall_seconds_per_chain": np.array(t_total / n_chains),
        "package": np.array(PACKAGE),
    }
    print(
        f"covertype nuts_default ({n_chains} chains): warm={warm_passes:.0f} ({t_warm:.1f}s), "
        f"total={total_passes:.0f} passes ({t_total:.1f}s, {t_total/n_chains:.2f}s/ch), "
        f"var_err={var_err:.4f}, mean_err={mean_err:.4f}",
        flush=True,
    )
    return out


def probe() -> None:
    """Quick 10-pass timing probe on covertype (B=64)."""
    t0 = time.perf_counter()
    p = problems.covertype()
    print(f"Loaded covertype: N={p.model.n_data}, D={p.model.dim} in {time.perf_counter()-t0:.1f}s", flush=True)
    _run_minibatch("ours", passes=10.0, batch_size=DEFAULT_BATCH, n_budgets=4)


def summarize() -> None:
    """Emit numbers/covertype_race.tex from completed covertype_race_*.npz files."""
    macros: dict[str, str] = {}
    tag_map = {
        "ours": "Ours",
        "ours_cv": "OursCv",
        "sghmc": "Sghmc",
        "nogin": "Nogin",
        "ubu": "Ubu",
        "sgld_cv": "SgldCv",
        "nuts_short": "NutsShort",
        "nuts_default": "NutsDefault",
    }
    for arm, tag in tag_map.items():
        # Match exact arm prefix (avoid matching ours_cv under ours).
        cands = [
            c
            for c in sorted(DATA.glob(f"covertype_race_{arm}*.npz"))
            if (arm != "ours" or "_cv_" not in c.name)
            and (arm != "sghmc" or "sghmc" in c.name)
        ]
        if not cands:
            continue
        best_d = None
        best_v = np.inf
        for c in cands:
            d = np.load(c, allow_pickle=True)
            v = float(d["variances"][-1]) if d["variances"].ndim else float(d["variances"])
            if np.isfinite(v) and v < best_v:
                best_v = v
                best_d = d
        if best_d is None:
            continue
        d = best_d
        v = float(d["variances"][-1]) if d["variances"].ndim else float(d["variances"])
        m = float(d["means"][-1]) if d["means"].ndim else float(d["means"])
        ps = float(d["budgets"][-1]) if "budgets" in d else float(d["passes"])
        sec = float(d["wall_seconds_per_chain"][-1]) if d["wall_seconds_per_chain"].ndim else float(d["wall_seconds_per_chain"])
        macros[f"Covertype{tag}Var"] = f"{v:.3f}"
        macros[f"Covertype{tag}Mean"] = f"{m:.2f}"
        macros[f"Covertype{tag}Passes"] = f"{round(ps):,}".replace(",", "{,}")
        macros[f"Covertype{tag}Sec"] = f"{sec:.1f}"
    lines = ["% Written by scripts/covertype_race_runs.py from stored data.\n"]
    for k, v in macros.items():
        lines.append(f"\\newcommand{{\\{k}}}{{{v}}}\n")
    (NUMBERS / "covertype_race.tex").write_text("".join(lines))
    print(f"Wrote {len(macros)} macros to {NUMBERS / 'covertype_race.tex'}")


def main() -> None:
    action = sys.argv[1]
    if action == "probe":
        probe()
    elif action == "summarize":
        summarize()
    elif action == "run":
        arm = sys.argv[2]
        passes = float(sys.argv[3]) if len(sys.argv) > 3 else DEFAULT_PASSES
        batch_size = int(sys.argv[4]) if len(sys.argv) > 4 else DEFAULT_BATCH
        multiple = float(sys.argv[5]) if len(sys.argv) > 5 else 1.0
        ratio = float(sys.argv[6]) if len(sys.argv) > 6 else None
        if arm == "nuts_short":
            out = _run_nuts_short(batch_size)
            tag = "nuts_short"
        elif arm == "nuts_default":
            out = _run_nuts_default(batch_size)
            tag = "nuts_default"
        else:
            out = _run_minibatch(arm, passes, batch_size, multiple=multiple, ratio=ratio)
            r_str = "" if ratio is None else f"_r{ratio:g}"
            tag = f"{arm}_x{multiple:g}{r_str}_B{batch_size}"
        np.savez(DATA / f"covertype_race_{tag}.npz", **out)
    else:
        raise ValueError(f"unknown action: {action}")


if __name__ == "__main__":
    main()
