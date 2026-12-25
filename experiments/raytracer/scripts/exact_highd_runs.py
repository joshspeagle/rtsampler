"""High-dimensional exact-gradient crossover benchmark (D in {500, 1000}).

Runs Metropolis-adjusted ray tracer, unadjusted ray tracer (with partial
refresh), Metropolis-adjusted HMC, unadjusted HMC, MAMS, and NUTS on:
  - normal_d500  (Normal, D=500, condition number kappa=100)
  - curved_d500  (Curved, D=500: 250 independent pairs (x, y) as in posteriors.curved)
  - normal_d1000 (Normal, D=1000, condition number kappa=100)

Usage:
  exact_highd_runs.py probe               # 1-minute timing probe for D=500
  exact_highd_runs.py run TARGET SAMPLER  # run one sampler on one target
  exact_highd_runs.py summarize           # write numbers/exact_highd.tex
"""

from __future__ import annotations

import math
import pathlib
import sys
import time
from typing import Any

import jax
import jax.numpy as jnp
import numpy as np
import rtsampler
from rtsampler import adjusted
from rtsampler import chains
from rtsampler import core
from rtsampler import kicks
from rtsampler import laws
from rtsampler import raytrace
from rtsampler import steps
from rtsampler import whitening

import exact_gradients_hmc as hmc_mod
import exact_gradients_runs as eg_runs
import posteriors

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"
NUMBERS = pathlib.Path(__file__).resolve().parent.parent / "numbers"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

SAMPLERS = ("tested", "untested_partial", "hmc", "hmc_untested", "mams", "nuts")


def make_normal(dim: int, condition: float = 100.0) -> posteriors.Posterior:
    """Build a rotated Gaussian target of dimension D and condition kappa."""
    rng = np.random.default_rng(9500 + dim)
    axes = np.linalg.qr(rng.standard_normal((dim, dim)))[0]
    variances = np.geomspace(1.0, condition, dim)
    precision = jnp.asarray((axes / variances) @ axes.T)
    model = core.Model(dim, 1, lambda x: x @ precision @ x / 2, None)
    covariance = (axes * variances) @ axes.T
    var_diag = np.diag(covariance)
    moments = posteriors.Moments(
        np.zeros(dim), var_diag, 2 * var_diag**2, np.zeros(dim)
    )
    return posteriors.Posterior(f"normal_d{dim}", model, moments)


def make_curved(dim: int = 500) -> posteriors.Posterior:
    """Build D/2 independent curved pairs: x ~ N(1, 1), y ~ N(x^2, 0.1)."""
    n_pairs = dim // 2

    def loss(position: jax.Array) -> jax.Array:
        x, y = position.reshape(2, n_pairs)
        return jnp.sum((x - 1) ** 2 / 2 + (y - x**2) ** 2 / 0.2)

    nodes, weights = np.polynomial.hermite_e.hermegauss(20)
    weights = weights / weights.sum()
    shift = (nodes + 1) ** 2 - 2.0
    variance = weights @ shift**2 + 0.1
    fourth = weights @ shift**4 + 6 * 0.1 * (weights @ shift**2) + 3 * 0.1**2
    pairs = np.array([[1.0, 1.0, 2.0], [2.0, variance, fourth - variance**2]])
    moments = posteriors.Moments(
        *np.repeat(pairs, n_pairs, axis=0).T, error=np.zeros(dim)
    )
    return posteriors.Posterior(f"curved_d{dim}", core.Model(dim, 1, loss, None), moments)


TARGETS = {
    "normal_d500": lambda: make_normal(500, 100.0),
    "curved_d500": lambda: make_curved(500),
    "normal_d1000": lambda: make_normal(1000, 100.0),
}

# Exact marginal moments are known for all three targets, so we scale by the
# exact marginal SD (equivalent to an ideal diagonal pilot) and start from
# exact draws of N(mean, diag(var)) for normal or exact draws for curved.
def exact_scales_and_starts(
    target_name: str, post: posteriors.Posterior, n_chains: int, seed: int
) -> tuple[whitening.Coordinates, np.ndarray]:
    rng = np.random.default_rng(seed)
    assert post.moments is not None
    center = post.moments.mean
    scale = np.sqrt(post.moments.variance)
    coords = whitening.Coordinates(jnp.asarray(center), jnp.asarray(scale))
    if target_name.startswith("curved"):
        n_pairs = post.model.dim // 2
        x = 1.0 + rng.standard_normal((n_chains, n_pairs))
        y = x**2 + math.sqrt(0.1) * rng.standard_normal((n_chains, n_pairs))
        draws = np.concatenate([x, y], axis=1)
    else:
        # Exact draws from the rotated Gaussian.
        dim = post.model.dim
        r2 = np.random.default_rng(9500 + dim)
        axes = np.linalg.qr(r2.standard_normal((dim, dim)))[0]
        variances = np.geomspace(1.0, 100.0, dim)
        draws = (rng.standard_normal((n_chains, dim)) * np.sqrt(variances)) @ axes.T
    starts = (draws - center) / scale
    return coords, starts


def run_one(
    target_name: str,
    sampler: str,
    n_chains: int = 32,
    n_draws: int = 4000,
    seed: int = 9700,
) -> dict[str, np.ndarray]:
    """Run one sampler on one high-D target and evaluate b^2 <= 0.01 cost."""
    post = TARGETS[target_name]()
    model = post.model
    assert post.moments is not None
    coords, starts = exact_scales_and_starts(target_name, post, n_chains, seed)
    scaled = whitening.transformed(model, coords)
    key = jax.random.key(seed + 100 + SAMPLERS.index(sampler))

    def observe(x: jax.Array) -> jax.Array:
        return coords.to_original(x).astype("float32")

    begin = time.perf_counter()
    if sampler == "nuts":
        res = adjusted.sample_nuts(
            scaled,
            key,
            n_steps=n_draws,
            n_chains=n_chains,
            n_warm_up=500,
            start=starts,
            observe=observe,
        )
        run = eg_runs._collect(res, model, begin)
        n_lost = 0
    elif sampler == "mams":
        res = adjusted.sample_mams(
            scaled,
            key,
            n_steps=n_draws,
            n_chains=n_chains,
            start=starts,
            observe=observe,
        )
        run = eg_runs._collect(res, model, begin)
        n_lost = 0
    elif sampler == "tested":
        res = raytrace.sample_tested(
            scaled,
            key,
            n_steps=n_draws,
            n_chains=n_chains,
            start=starts,
            observe=observe,
        )
        run = eg_runs._collect(res, model, begin)
        n_lost = 0
    elif sampler == "untested_partial":
        # Unadjusted ray tracer with partial refresh at every step (Algorithm 2
        # with exact gradients: noise_variance=0, largest_curvature from Hessian
        # at mode / mean).
        h_mat = np.asarray(jax.hessian(scaled.loss)(jnp.zeros(model.dim)))
        omega2 = float(np.linalg.eigvalsh(h_mat)[-1])
        settings = raytrace.choose_settings(
            0.0,
            dim=model.dim,
            batch_size=2,
            step_budget=0.01,
            largest_curvature=max(omega2, 1.0),
        )
        h = settings.step_size
        # Record every ~quarter turn (~pi/2 / h steps) so n_draws aligns with trajectories.
        per_record = max(1, round((math.pi / 2) / h))
        k_dir, k_run = jax.random.split(key)
        vel = jax.random.normal(k_dir, starts.shape)
        vel = vel / jnp.linalg.norm(vel, axis=1, keepdims=True)

        # Build exact-gradient ray step with partial refresh (no mini-batch).
        grad_loss = jax.grad(scaled.loss)
        dim = scaled.dim
        root_d = math.sqrt(dim)

        def exact_ray_step(
            state: steps.RayState,
            params: steps.RayParams,
            indices: jax.Array,
            step_key: jax.Array,
        ) -> tuple[steps.RayState, core.Info]:
            del indices
            h_s = jnp.asarray(params.step_size, state.position.dtype)
            s_s = jnp.asarray(params.refresh, state.position.dtype)
            mid = state.position + (h_s / 2) * root_d * state.direction
            score = -grad_loss(mid)
            direction, _ = kicks.kick(
                state.direction, (h_s * root_d / (dim - 1)) * score
            )
            pos = mid + (h_s / 2) * root_d * direction
            direction = kicks.partial_refresh(key=step_key, direction=direction, strength=s_s)
            return steps.RayState(pos, direction), core.Info(pos, 1)

        _, trace = chains.run_chains(
            exact_ray_step,
            steps.RayState(jnp.asarray(starts), vel),
            steps.RayParams(h, settings.strength),
            lambda k, n: jnp.arange(n),
            k_run,
            (eg_runs.BURN_IN + n_draws) * per_record,
            observe=observe,
            thin=per_record,
            block_length=min(500, per_record * 20),
        )
        grads_per_draw = float(per_record)
        run = eg_runs.Run(
            draws=trace.draws[:, eg_runs.BURN_IN :],
            gradients=grads_per_draw,
            warm_up=eg_runs.BURN_IN * grads_per_draw,
            step_size=h,
            acceptance=1.0,
            seconds=time.perf_counter() - begin,
        )
        n_lost = int((~np.isfinite(trace.draws).all((1, 2))).sum())
    elif sampler in ("hmc", "hmc_untested"):
        tested_k = steps.trajectory(scaled, dynamics="hamiltonian")
        free_k = steps.trajectory(scaled, dynamics="hamiltonian", test=False)
        k_warm, k_run = jax.random.split(key)
        st_warm, h, cost_w = hmc_mod.find_step(free_k, jnp.asarray(starts), k_warm)
        kern = adjusted.report_acceptance(tested_k) if sampler == "hmc" else free_k
        _, trace = chains.run_chains(
            kern,
            st_warm,
            steps.TrajectoryParams(h),
            raytrace.quarter_turns(h),
            k_run,
            eg_runs.BURN_IN + n_draws,
            observe=observe,
        )
        n_grads = trace.cost / (model.n_data * n_chains * (eg_runs.BURN_IN + n_draws))
        acc = float(trace.diagnostic.mean()) if sampler == "hmc" else 1.0
        run = eg_runs.Run(
            draws=trace.draws[:, eg_runs.BURN_IN :],
            gradients=n_grads,
            warm_up=cost_w / (n_chains * model.n_data),
            step_size=h,
            acceptance=acc,
            seconds=time.perf_counter() - begin,
        )
        n_lost = int((~np.isfinite(trace.draws).all((1, 2))).sum())
    else:
        raise ValueError(f"unknown sampler: {sampler}")

    found = eg_runs.assess(run, post.moments, seed + 500 + SAMPLERS.index(sampler))
    found["n_lost"] = np.asarray(n_lost)
    found["n_chains"] = np.asarray(n_chains)
    found["n_draws"] = np.asarray(n_draws)
    found["dim"] = np.asarray(model.dim)
    print(
        f"{target_name} {sampler}: cost={float(found['cost']):.1f} "
        f"({float(found['low']):.1f}-{float(found['high']):.1f}) "
        f"h={float(found['step_size']):.4g} grads/draw={float(found['gradients']):.2f} "
        f"acc={float(found['acceptance']):.3f} lost={n_lost} "
        f"sec={float(found['seconds']):.1f}",
        flush=True,
    )
    return found


def probe() -> None:
    """Short timing probe (4 chains, 200 draws) on normal_d500."""
    for s in SAMPLERS:
        run_one("normal_d500", s, n_chains=4, n_draws=200, seed=9700)


def summarize() -> None:
    """Write numbers/exact_highd.tex from completed exact_highd_*.npz files."""
    macros: dict[str, str] = {}
    t_tags = {
        "normal_d500": "NormalFive",
        "curved_d500": "CurvedFive",
        "normal_d1000": "NormalThousand",
    }
    s_tags = {
        "tested": "Tested",
        "untested_partial": "Untested",
        "hmc": "Hmc",
        "hmc_untested": "HmcUntested",
        "mams": "Mams",
        "nuts": "Nuts",
    }
    for tname, ttag in t_tags.items():
        for sname, stag in s_tags.items():
            p = DATA / f"exact_highd_{tname}_{sname}.npz"
            if not p.exists():
                continue
            d = np.load(p)
            cost = float(d["cost"])
            low = float(d["low"])
            high = float(d["high"])
            acc = float(d["acceptance"])
            step = float(d["step_size"])
            lost = int(d["n_lost"])
            sec = float(d["seconds"])
            key = f"HighD{ttag}{stag}"
            macros[f"{key}Cost"] = (
                f"{round(cost):,}".replace(",", "{,}") if np.isfinite(cost) else r"\infty"
            )
            macros[f"{key}Low"] = (
                f"{round(low):,}".replace(",", "{,}") if np.isfinite(low) else r"\infty"
            )
            macros[f"{key}High"] = (
                f"{round(high):,}".replace(",", "{,}") if np.isfinite(high) else r"\infty"
            )
            macros[f"{key}Acc"] = f"{acc:.2f}"
            macros[f"{key}Step"] = f"{step:.3g}"
            macros[f"{key}Lost"] = str(lost)
            macros[f"{key}Sec"] = f"{sec:.0f}"
    lines = ["% Written by scripts/exact_highd_runs.py from stored data.\n"]
    for k, v in macros.items():
        lines.append(f"\\newcommand{{\\{k}}}{{{v}}}\n")
    (NUMBERS / "exact_highd.tex").write_text("".join(lines))
    print(f"Wrote {len(macros)} macros to {NUMBERS / 'exact_highd.tex'}")


def main() -> None:
    action = sys.argv[1]
    if action == "probe":
        probe()
    elif action == "summarize":
        summarize()
    elif action == "run":
        target_name, sampler = sys.argv[2], sys.argv[3]
        n_chains = int(sys.argv[4]) if len(sys.argv) > 4 else 32
        n_draws = int(sys.argv[5]) if len(sys.argv) > 5 else 4000
        found = run_one(target_name, sampler, n_chains=n_chains, n_draws=n_draws)
        np.savez(
            DATA / f"exact_highd_{target_name}_{sampler}.npz",
            **found,
            package=PACKAGE,
        )
    else:
        raise ValueError(f"unknown action: {action}")


if __name__ == "__main__":
    main()
