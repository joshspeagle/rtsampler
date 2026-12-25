"""Error of the posterior variances against passes for the No-U-Turn sampler.

Usage: race_nuts.py NAME run CHAIN [warm-up] [draws]
       race_nuts.py NAME merge N_CHAINS
Every chain starts where the common descent of `race.py` ends, so `race.py NAME
ours` must have run before. It uses NumPyro's defaults: dual averaging to an
acceptance of 0.8 and a diagonal mass matrix. The first form stores the whitened
draws of one chain and the gradients of all data that each iteration has used.
The second form pools groups of eight chains as `race.py` does. An estimate at
the budget t uses the second half of the draws after the warm-up that a chain
has made with t passes, and the passes of the descent count.
"""

from __future__ import annotations

import sys
import time

import jax
import jax.numpy as jnp
import numpy as np
from numpyro import infer

import problems

GROUP = 8
CHAINS = problems.DATA / "race_chains"


def run(name: str, chain: int, n_warm: int, n_draws: int) -> None:
    """Run one chain from the end of the common descent."""
    problem = problems.ALL[name]()
    model = problem.model
    begin = time.time()
    keys = jax.random.split(jax.random.fold_in(jax.random.key(77), chain), 3)
    sampler = infer.MCMC(
        infer.NUTS(potential_fn=model.loss),
        num_warmup=n_warm,
        num_samples=n_draws,
        progress_bar=False,
    )
    shared = np.load(problems.DATA / f"race_{name}_warm_B16.npz")
    start = jnp.asarray(shared["start"][chain])
    fields = ("num_steps",)
    sampler.warmup(
        keys[1], init_params=start, collect_warmup=True, extra_fields=fields
    )
    warm = np.asarray(sampler.get_extra_fields()["num_steps"])
    sampler.run(keys[2], extra_fields=fields)
    steps = np.asarray(sampler.get_extra_fields()["num_steps"])
    draws = np.asarray(sampler.get_samples())
    whitened = (draws - problem.mean) @ np.asarray(problem.whitener()).T
    CHAINS.mkdir(exist_ok=True)
    np.savez(
        CHAINS / f"{name}_{chain}.npz",
        z=whitened.astype(np.float32),
        steps=steps,
        warm_up=float(shared["descent"]) + warm.sum() + 1,
        seconds=time.time() - begin,
    )
    print(
        f"{name} chain {chain}: warm-up {warm.sum()} gradients, "
        f"{steps.mean():.1f} gradients per draw, {time.time() - begin:.0f} s",
        flush=True,
    )


def merge(name: str, n_chains: int) -> None:
    """Turn the chains into errors at sixty budgets."""
    files = [np.load(CHAINS / f"{name}_{c}.npz") for c in range(n_chains)]
    ends = [file["warm_up"] + file["steps"].cumsum() for file in files]
    first = max(float(end[7]) for end in ends)
    last = min(float(end[-1]) for end in ends)
    budgets = np.geomspace(first, last, 60)
    variances, means = [], []
    for budget in budgets:
        errors, shifts = [], []
        for group in range(0, n_chains - GROUP + 1, GROUP):
            chosen = []
            for file, end in zip(
                files[group : group + GROUP], ends[group : group + GROUP]
            ):
                count = int(np.searchsorted(end, budget, side="right"))
                chosen.append(file["z"][count // 2 : count].astype(float))
            pooled = np.concatenate(chosen)
            mean = pooled.mean(0)
            errors.append((pooled**2).mean(0) - mean**2 - 1)
            shifts.append(mean)
        variances.append(np.sqrt(np.mean(np.square(errors))))
        means.append(np.sqrt(np.mean(np.square(shifts))))
    np.savez(
        problems.DATA / f"race_{name}_nuts_x1_B0.npz",
        budgets=budgets,
        variances=variances,
        means=means,
        step_size=np.nan,
        multiple=1.0,
        diverged=0,
        seconds=sum(float(file["seconds"]) for file in files),
        warm_up=np.mean([file["warm_up"] for file in files]),
    )
    print(
        f"{name}: {n_chains} chains, warm-up "
        f"{np.mean([file['warm_up'] for file in files]):.0f} passes, error of "
        f"the variances {variances[0]:.3f} at {budgets[0]:.0f} and "
        f"{variances[-1]:.3f} at {budgets[-1]:.0f} passes",
        flush=True,
    )


def main() -> None:
    """Read the command line."""
    name, action, number, *rest = sys.argv[1:]
    if action == "merge":
        merge(name, int(number))
        return
    n_warm = int(rest[0]) if rest else 1000
    n_draws = int(rest[1]) if len(rest) > 1 else 1000
    run(name, int(number), n_warm, n_draws)


if __name__ == "__main__":
    jax.config.update("jax_enable_x64", True)
    main()
