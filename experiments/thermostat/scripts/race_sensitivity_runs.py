"""Fairness sensitivity checks for Paper 2 (Thermostat) on rtsampler 0.2.1.

Checks:
  1. `ewma`: mCCAdL and NOGIN at B=64 and with an exponentially weighted moving
     average (EWMA) covariance estimator (alpha=0.1, removing same-batch
     noise-covariance correlation) on `doctor` and `housing_student`.
  2. `seed2`: Second-seed replication of the race (`ours`, `ours_cv`, `mccadl`,
     `nogin`, `sghmc`, `ubu`, `sgld_cv`) on `housing_student`, `doctor` (and
     optionally `amazon` if runtime permits).

Usage:
  race_sensitivity_runs.py ewma PROBLEM
  race_sensitivity_runs.py seed2 PROBLEM [SEED]
  race_sensitivity_runs.py summarize
"""

from __future__ import annotations

import pathlib
import sys
import time
from typing import Any, NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
import rtsampler
from rtsampler import baselines
from rtsampler import chains
from rtsampler import core
from rtsampler import kicks
from rtsampler import steps

import bench
import problems
import race

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
NUMBERS = pathlib.Path(__file__).resolve().parent.parent / "numbers"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

N_CHAINS = 32
N_GROUPS = 4
EWMA_ALPHA = 0.1


class EwmaState(NamedTuple):
    position: jax.Array
    velocity: jax.Array
    friction: jax.Array
    cov: jax.Array


def _batch_cov(model: core.Model, x: jax.Array, indices: jax.Array) -> tuple[jax.Array, jax.Array]:
    """Return (mean_score, sample covariance of mean_score) for low-D problems."""
    batch_size = indices.shape[0]
    eye = jnp.eye(batch_size, dtype=x.dtype)
    batch = model.batch(x, indices)
    # Materialize score rows G (B, D) via rmv on standard basis (D <= 20 here).
    rows = jax.vmap(batch.rmv)(eye)
    mean = rows.mean(0)
    centered = rows - mean
    cov = (centered.T @ centered) / (batch_size * (batch_size - 1))
    return mean, cov


def mccadl_ewma(model: core.Model, alpha: float = EWMA_ALPHA) -> core.Step:
    """mCCAdL using lagged EWMA covariance (independent of the current batch)."""

    def step(
        state: EwmaState,
        params: baselines.NoseHooverParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[EwmaState, core.Info]:
        h = jnp.asarray(params.step_size, state.position.dtype)
        added = jnp.asarray(params.added_friction, state.position.dtype)
        score, cov_batch = _batch_cov(model, state.position, indices)
        # Use lagged state.cov (independent of current kick!) for damping.
        vals, vecs = jnp.linalg.eigh((state.cov + state.cov.T) / 2)
        vals = jnp.maximum(vals, 0.0)
        v = state.velocity + h * score
        x = state.position + h / 2 * v
        xi = state.friction + h / 2 * (v @ v / model.dim - 1.0)
        # Apply exp(-h^2 * cov / 2) along eigenbasis of lagged covariance.
        damp = jnp.exp(-0.5 * (h**2) * vals)
        v = vecs @ (damp * (vecs.T @ v))
        v = baselines._rub(key, v, xi, added, h)
        xi = xi + h / 2 * (v @ v / model.dim - 1.0)
        x = x + h / 2 * v
        new_cov = (1.0 - alpha) * state.cov + alpha * cov_batch
        return EwmaState(x, v, xi, new_cov), core.Info(x, indices.size)

    return step


def nogin_ewma(model: core.Model, alpha: float = EWMA_ALPHA) -> core.Step:
    """NOGIN using lagged EWMA covariance (independent of the current batch)."""

    def step(
        state: EwmaState,
        params: steps.ThermostatParams,
        indices: jax.Array,
        key: jax.Array,
    ) -> tuple[EwmaState, core.Info]:
        h = jnp.asarray(params.step_size, state.position.dtype)
        gamma = jnp.asarray(params.friction, state.position.dtype)
        mid = state.position + h / 2 * state.velocity
        score, cov_batch = _batch_cov(model, mid, indices)
        # Lagged covariance damping: v' = (I - h^2 cov / 2) v + h score (capped at 3/2).
        vals, vecs = jnp.linalg.eigh((state.cov + state.cov.T) / 2)
        damp = 1.0 - 0.5 * jnp.minimum((h**2) * jnp.maximum(vals, 0.0), kicks.CUT)
        v = vecs @ (damp * (vecs.T @ state.velocity)) + h * score
        x = mid + h / 2 * v
        decay = jnp.exp(-h * gamma)
        noise = jax.random.normal(key, v.shape, v.dtype)
        v = decay * v + jnp.sqrt(-jnp.expm1(-2 * h * gamma)) * noise
        new_cov = (1.0 - alpha) * state.cov + alpha * cov_batch
        return EwmaState(x, v, state.friction, new_cov), core.Info(x, indices.size)

    return step


def run_ewma_sensitivity(problem_name: str, passes: float = 200.0) -> dict[str, np.ndarray]:
    """Compare mCCAdL & NOGIN at B=16, B=64, and B=16+EWMA (plus ours at B=64)."""
    problem = problems.ALL[problem_name]()
    model = problem.model
    whitener = jnp.asarray(problem.whitener())
    mean = jnp.asarray(problem.mean)

    def observe(x: jax.Array) -> tuple[jax.Array, jax.Array]:
        z = whitener @ (x - mean)
        return z, z**2

    results: dict[str, np.ndarray] = {"problem": np.array(problem_name), "package": np.array(PACKAGE)}
    key = jax.random.key(4200 + list(problems.ALL).index(problem_name))

    # Warm-up at B=16 and B=64 to get matched step sizes and starting points.
    for bsz in (16, 64):
        k_w, k_s, key = jax.random.split(key, 3)
        states_w, sizes_w, used_w = race.tuned_groups(problem, k_w, bsz)
        pos0, descent = race.common_start(model, k_s, bsz)
        h_med = float(np.median(sizes_w))
        per_epoch = model.n_data // bsz
        n_budgets = 20
        block = max(1, round(passes / n_budgets / 2)) * 2 * per_epoch
        n_blocks = int(np.ceil(passes * per_epoch / block))
        every = max(1, min(50, block // 10))
        block = -(-block // every) * every
        thin = block // every

        def make_inputs(bsz_loc: int = bsz, ev: int = every):
            def inp(ik: jax.Array, count: int) -> jax.Array:
                ch = core.independent_batches(ik, count * ev, model.n_data, bsz_loc)
                return ch.reshape(count, ev, bsz_loc)
            return inp

        arms: list[tuple[str, Any, Any, Any]] = []
        v0 = jax.random.normal(jax.random.fold_in(key, bsz), pos0.shape)
        if bsz == 64:
            arms.append((
                "ours_B64",
                steps.directional(model),
                steps.ThermostatState(pos0, v0),
                steps.ThermostatParams(h_med, bench.FRICTION),
            ))
            arms.append((
                "mccadl_B64",
                baselines.mccadl(model),
                baselines.NoseHooverState(pos0, v0, jnp.full(N_CHAINS, bench.FRICTION)),
                baselines.NoseHooverParams(h_med, bench.FRICTION),
            ))
            arms.append((
                "nogin_B64",
                baselines.nogin(model),
                steps.ThermostatState(pos0, v0),
                steps.ThermostatParams(h_med, bench.FRICTION),
            ))
        else:
            # B=16: baseline same-batch vs EWMA lagged covariance.
            # Initialize EWMA covariance from 1 batch at pos0.
            init_idx = core.independent_batches(jax.random.fold_in(key, 99), N_CHAINS, model.n_data, bsz)
            _, cov0 = jax.vmap(lambda x, ix: _batch_cov(model, x, ix))(pos0, init_idx)
            arms.append((
                "mccadl_B16",
                baselines.mccadl(model),
                baselines.NoseHooverState(pos0, v0, jnp.full(N_CHAINS, bench.FRICTION)),
                baselines.NoseHooverParams(h_med, bench.FRICTION),
            ))
            arms.append((
                "nogin_B16",
                baselines.nogin(model),
                steps.ThermostatState(pos0, v0),
                steps.ThermostatParams(h_med, bench.FRICTION),
            ))
            arms.append((
                "mccadl_ewma_B16",
                mccadl_ewma(model),
                EwmaState(pos0, v0, jnp.full(N_CHAINS, bench.FRICTION), cov0),
                baselines.NoseHooverParams(h_med, bench.FRICTION),
            ))
            arms.append((
                "nogin_ewma_B16",
                nogin_ewma(model),
                EwmaState(pos0, v0, jnp.full(N_CHAINS, bench.FRICTION), cov0),
                steps.ThermostatParams(h_med, bench.FRICTION),
            ))

        for a_idx, (aname, kern, st0, par) in enumerate(arms):
            t0 = time.perf_counter()
            _, tr = chains.run_chains(
                bench.several(kern, every),
                st0,
                par,
                make_inputs(),
                jax.random.fold_in(key, 100 * bsz + a_idx),
                thin * n_blocks,
                observe=observe,
                thin=thin,
                average=True,
                block_length=min(thin, 200),
            )
            sec = time.perf_counter() - t0
            var_e, mean_e = race.errors_at_budgets(tr.draws[0], tr.draws[1])
            results[f"{aname}_var"] = np.array(var_e)
            results[f"{aname}_mean"] = np.array(mean_e)
            results[f"{aname}_h"] = np.array(h_med)
            results[f"{aname}_sec"] = np.array(sec)
            results[f"{aname}_div"] = np.array(int(tr.diverged.sum()))
            print(
                f"ewma {problem_name} {aname}: h={h_med:.4g} var={var_e[-1]:.4f} "
                f"mean={mean_e[-1]:.4f} div={int(tr.diverged.sum())} {sec:.1f}s",
                flush=True,
            )
    return results


def run_seed2(problem_name: str, seed: int = 22, passes: float = 200.0, batch_size: int = 16) -> dict[str, np.ndarray]:
    """Second-seed replication of the race on 0.2.1."""
    problem = problems.ALL[problem_name]()
    model = problem.model
    key, start_key, warm_key = jax.random.split(jax.random.key(seed), 3)
    per_epoch = model.n_data // batch_size
    n_budgets = 20
    block = max(1, round(passes / n_budgets / 2)) * 2 * per_epoch
    n_blocks = int(np.ceil(passes * per_epoch / block))
    whitener = jnp.asarray(problem.whitener())
    mean = jnp.asarray(problem.mean)
    every = 8 if model.dim > 300 else 1

    def observe(x: jax.Array) -> tuple[jax.Array, jax.Array]:
        z = whitener @ (x - mean)
        return z, z**2

    results: dict[str, np.ndarray] = {
        "problem": np.array(problem_name),
        "seed": np.array(seed),
        "package": np.array(PACKAGE),
    }

    # 1. ours
    t0 = time.perf_counter()
    states_ours, sizes_ours, used_ours = race.tuned_groups(problem, warm_key, batch_size)
    pos0, descent = race.common_start(model, start_key, batch_size)
    unit = float(np.median(sizes_ours))
    group_size = N_CHAINS // N_GROUPS

    def run_arm(
        aname: str,
        kernels: list[Any],
        st0: Any,
        groups: list[Any],
        batches_fn: Any,
        used: float,
        a_seed: int,
    ) -> None:
        t_a = time.perf_counter()
        ev = every
        blk = -(-block // ev) * ev
        thin = blk // ev
        ks = [bench.several(k, ev) for k in kernels] if ev > 1 else kernels

        def inp(ik: jax.Array, count: int) -> jax.Array:
            ch = batches_fn(ik, count * ev, model.n_data, batch_size)
            return ch.reshape(count, ev, batch_size) if ev > 1 else ch

        fp, sp = [], []
        div = 0
        sz = N_CHAINS // len(groups)
        for num, grp in enumerate(groups):
            sl = slice(num * sz, (num + 1) * sz)
            _, tr = chains.run_chains(
                ks[num],
                jax.tree.map(lambda l: l[sl], st0),  # noqa: B023
                grp,
                inp,
                jax.random.fold_in(jax.random.key(a_seed), num),
                thin * n_blocks,
                observe=observe,
                thin=thin,
                average=True,
                block_length=min(thin, 200),
            )
            fp.append(tr.draws[0])
            sp.append(tr.draws[1])
            div += int(tr.diverged.sum())
        sec = time.perf_counter() - t_a
        v_e, m_e = race.errors_at_budgets(np.concatenate(fp), np.concatenate(sp))
        budgets = used + np.arange(1, n_blocks + 1) * blk * batch_size / model.n_data
        results[f"{aname}_budgets"] = budgets
        results[f"{aname}_var"] = v_e
        results[f"{aname}_mean"] = m_e
        results[f"{aname}_div"] = np.array(div)
        results[f"{aname}_sec"] = np.array(sec)
        print(
            f"seed2({seed}) {problem_name} {aname}: var={v_e[-1]:.4f} mean={m_e[-1]:.4f} "
            f"div={div} passes={budgets[-1]:.0f} {sec:.1f}s",
            flush=True,
        )

    ours_k = steps.directional(model)
    ours_groups = [steps.ThermostatParams(float(s), bench.FRICTION) for s in sizes_ours]
    run_arm("ours", [ours_k] * N_GROUPS, states_ours, ours_groups, core.independent_batches, used_ours, seed + 1)

    # 2. ours_cv (for low-D problems; skip Hessian for high-D amazon)
    if model.dim <= 50:
        st_cv, ks_cv, gr_cv, used_cv = race.anchored_groups(problem, warm_key, batch_size)
        run_arm("ours_cv", ks_cv, st_cv, gr_cv, core.independent_batches, used_cv, seed + 2)

    # 3. Rivals at x1 unit (or standard multiple)
    anchor = jnp.asarray(problem.mean)
    vel0 = jax.random.normal(key, pos0.shape)
    noise = bench.mean_noise(model, jnp.broadcast_to(anchor, pos0.shape), batch_size, key)
    smallest, largest = problem.spreads()
    for idx, (aname, mult) in enumerate([
        ("mccadl", 1.0),
        ("nogin", 1.0),
        ("sghmc", 1.0),
        ("ubu", 1.0),
        ("sgld_cv", 0.25),
    ]):
        kern, bfn, kind = race.rival(aname, model, anchor)
        u, fr = unit, bench.FRICTION
        if aname in race.OWN_SCALE:
            u, fr = smallest, 1.0 / largest
        if aname in race.IN_EPOCHS:
            u /= per_epoch
        h = u * mult
        if kind == "position":
            st_r = pos0
            par_r: Any = steps.ThermostatParams(h, fr)
        elif isinstance(kind, str):
            st_r = steps.ThermostatState(pos0, vel0)
            par_r = steps.ThermostatParams(h, fr)
        else:
            par_r = kind.params(h, fr, noise)
            st_r = kind.state(pos0, vel0, h, fr, noise)
        run_arm(aname, [kern], st_r, [par_r], bfn, descent, seed + 10 + idx)

    return results


def summarize() -> None:
    """Emit numbers/race_sensitivity.tex from saved race_sensitivity_*.npz files."""
    macros: dict[str, str] = {}
    p_tags = {"doctor": "Doctor", "housing_student": "House", "amazon": "Access"}
    for pname, ptag in p_tags.items():
        pe = DATA / f"race_sensitivity_ewma_{pname}.npz"
        if pe.exists():
            d = np.load(pe, allow_pickle=True)
            for arm, atag in [
                ("ours_B64", "OursSixtyFour"),
                ("mccadl_B16", "MccadlSixteen"),
                ("mccadl_B64", "MccadlSixtyFour"),
                ("mccadl_ewma_B16", "MccadlEwma"),
                ("nogin_B16", "NoginSixteen"),
                ("nogin_B64", "NoginSixtyFour"),
                ("nogin_ewma_B16", "NoginEwma"),
            ]:
                if f"{arm}_var" in d:
                    macros[f"Sens{ptag}{atag}Var"] = f"{float(d[f'{arm}_var'][-1]):.3f}"
                    macros[f"Sens{ptag}{atag}Mean"] = f"{float(d[f'{arm}_mean'][-1]):.2f}"
        ps = DATA / f"race_sensitivity_seed2_{pname}.npz"
        if ps.exists():
            d = np.load(ps, allow_pickle=True)
            for arm, atag in [
                ("ours", "Ours"),
                ("ours_cv", "OursCv"),
                ("mccadl", "Mccadl"),
                ("nogin", "Nogin"),
                ("sghmc", "Sghmc"),
                ("ubu", "Ubu"),
                ("sgld_cv", "SgldCv"),
            ]:
                if f"{arm}_var" in d:
                    macros[f"SeedTwo{ptag}{atag}Var"] = f"{float(d[f'{arm}_var'][-1]):.3f}"
                    macros[f"SeedTwo{ptag}{atag}Mean"] = f"{float(d[f'{arm}_mean'][-1]):.2f}"
    lines = ["% Written by scripts/race_sensitivity_runs.py from stored data.\n"]
    for k, v in macros.items():
        lines.append(f"\\newcommand{{\\{k}}}{{{v}}}\n")
    (NUMBERS / "race_sensitivity.tex").write_text("".join(lines))
    print(f"Wrote {len(macros)} macros to {NUMBERS / 'race_sensitivity.tex'}")


def main() -> None:
    action = sys.argv[1]
    if action == "ewma":
        pname = sys.argv[2]
        out = run_ewma_sensitivity(pname)
        np.savez(DATA / f"race_sensitivity_ewma_{pname}.npz", **out)
    elif action == "seed2":
        pname = sys.argv[2]
        seed = int(sys.argv[3]) if len(sys.argv) > 3 else 22
        out = run_seed2(pname, seed=seed)
        np.savez(DATA / f"race_sensitivity_seed2_{pname}.npz", **out)
    elif action == "summarize":
        summarize()
    else:
        raise ValueError(f"unknown action: {action}")


if __name__ == "__main__":
    main()
