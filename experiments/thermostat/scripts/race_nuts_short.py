"""NUTS with a short warm-up in the coordinates of the race.

Usage: race_nuts_short.py NAME
The default warm-up of NumPyro has 1,000 iterations and starts with the unit
metric. This run shows what NUTS needs if it gets the Hessian instead. The
chains start where the descent of our warm-up ends, as in the race. For every
group of eight chains the inverse Hessian at the mean of its starts is the
metric, which takes 1 + D passes for the group. The warm-up has 15 iterations,
which adapt the step and leave the metric alone, and 40 draws of each chain
follow. No knowledge of the posterior enters. The errors are those of the race
with all 40 draws. Writes data/race_NAME_nuts_short.npz.
"""

from __future__ import annotations

import sys
import time

import jax
import jax.numpy as jnp
import numpy as np
from numpyro import infer
from scipy import linalg

import problems

N_GROUPS, GROUP = 4, 8
WARM_UP, DRAWS = 15, 40
SEED = 1000


def run_group(
    problem: problems.Problem, start: np.ndarray, key: jax.Array
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Run eight chains.

    Args:
        problem: The posterior.
        start: Starting positions, shape (8, D).
        key: Key of the group.

    Returns:
        The draws in posterior standard deviations, shape (320, D), and the
        number of gradients of each chain in the warm-up and in the run, both
        with the shape (8,).
    """
    model = problem.model
    center = jnp.asarray(start.mean(0))
    hessian = np.asarray(problems.hessian_of(model)(center))
    upper = linalg.cholesky((hessian + hessian.T) / 2)
    root = jnp.asarray(linalg.solve_triangular(upper, np.eye(model.dim)))
    kernel = infer.NUTS(
        potential_fn=lambda z: model.loss(center + root @ z),
        adapt_mass_matrix=False,
    )
    chains = infer.MCMC(
        kernel,
        num_warmup=WARM_UP,
        num_samples=DRAWS,
        num_chains=GROUP,
        chain_method="vectorized",
        progress_bar=False,
    )
    warm_key, run_key = jax.random.split(key)
    first = jnp.asarray((start - np.asarray(center)) @ upper.T)
    fields = ("num_steps",)
    chains.warmup(
        warm_key, init_params=first, collect_warmup=True, extra_fields=fields
    )
    before = chains.get_extra_fields(group_by_chain=True)["num_steps"]
    chains.run(run_key, extra_fields=fields)
    after = chains.get_extra_fields(group_by_chain=True)["num_steps"]
    draws = np.asarray(center) + np.asarray(chains.get_samples()) @ root.T
    z = (draws - problem.mean) @ problem.whitener().T
    return z, np.asarray(before).sum(1), np.asarray(after).sum(1)


def main() -> None:
    """Run all groups and store the errors."""
    name = sys.argv[1]
    problem = problems.ALL[name]()
    shared = np.load(problems.DATA / f"race_{name}_warm_B16.npz")
    begin = time.time()
    results = [
        run_group(
            problem,
            shared["start"][GROUP * group : GROUP * (group + 1)],
            jax.random.key(SEED + group),
        )
        for group in range(N_GROUPS)
    ]
    variances = np.array([z.var(0) - 1 for z, _, _ in results])
    means = np.array([z.mean(0) for z, _, _ in results])
    hessian_passes = (1 + problem.model.dim) / GROUP
    before = np.concatenate([steps for _, steps, _ in results])
    after = np.concatenate([steps for _, _, steps in results])
    warm_up = float(shared["descent"]) + hessian_passes + before.mean()
    np.savez(
        problems.DATA / f"race_{name}_nuts_short.npz",
        warm_up=warm_up,
        passes=warm_up + after.mean(),
        gradients_per_draw=after.mean() / DRAWS,
        variances=np.sqrt(np.mean(variances**2)),
        means=np.sqrt(np.mean(means**2)),
        group_variances=np.sqrt(np.mean(variances**2, 1)),
        seconds=time.time() - begin,
    )
    print(
        f"{name}: {warm_up:.0f} passes before the draws, of which "
        f"{hessian_passes:.1f} for the Hessian, {warm_up + after.mean():.0f} "
        f"at the end, {after.mean() / DRAWS:.1f} gradients per draw, error of "
        f"the variances {np.sqrt(np.mean(variances**2)):.3f} (groups "
        f"{np.sqrt(np.mean(variances**2, 1)).round(3)}), of the means "
        f"{np.sqrt(np.mean(means**2)):.3f}, {time.time() - begin:.0f} s",
        flush=True,
    )


if __name__ == "__main__":
    main()
