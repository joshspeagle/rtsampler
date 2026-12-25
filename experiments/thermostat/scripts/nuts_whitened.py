"""Run a reference chain in coordinates that the Laplace approximation whitens.

Usage: nuts_whitened.py NAME CHAIN [draws] [warm-up]
The coordinates z with x = mode + L z, where L L' is the inverse Hessian at the
mode, give the No-U-Turn sampler short trajectories. The law of x is the
posterior itself, so nothing is approximated. The chain is stored as in
`nuts_reference.py`, whose second form joins the chains.
"""

from __future__ import annotations

import sys
import time

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import adjusted
from rtsampler import core
from scipy import linalg

import problems


def main() -> None:
    """Find the mode, run one chain and store its draws."""
    name, chain = sys.argv[1], int(sys.argv[2])
    n_draws = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
    n_warm = int(sys.argv[4]) if len(sys.argv) > 4 else 500
    model = problems.ALL[name]().model
    begin = time.time()
    center = np.asarray(problems.mode(model))
    hessian = np.asarray(jax.hessian(model.loss)(jnp.asarray(center)))
    upper = linalg.cholesky((hessian + hessian.T) / 2)
    root = linalg.solve_triangular(upper, np.eye(model.dim))
    print(f"{name}: mode after {time.time() - begin:.0f} s", flush=True)
    shift, scale = jnp.asarray(center), jnp.asarray(root)
    whitened = core.Model(
        model.dim,
        model.n_data,
        lambda z: model.loss(shift + scale @ z),
        model.batch,
    )
    result = adjusted.sample_nuts(
        whitened,
        jax.random.fold_in(jax.random.key(20261224), chain),
        n_steps=n_draws,
        n_chains=1,
        n_warm_up=n_warm,
    )
    seconds = time.time() - begin
    path = problems.DATA / "chains" / f"{name}_{chain}.npz"
    np.savez(
        path,
        draws=center + np.asarray(result.draws)[0] @ root.T,
        cost=result.cost,
        seconds=seconds,
    )
    print(result, f"\n{seconds:.0f} s", flush=True)


if __name__ == "__main__":
    main()
