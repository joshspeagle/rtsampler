"""Compute reference moments of a posterior with the No-U-Turn sampler.

Usage: nuts_reference.py NAME run CHAIN [draws] [warm-up] [target acceptance]
       nuts_reference.py NAME merge [first chain] [last chain]
The first form writes one chain to data/chains/NAME_CHAIN.npz. The second form
joins the chains and writes data/reference_NAME.npz with the mean, the
covariance, the split R-hat values and the effective numbers of draws of x and
of (x - mean)^2.
"""

from __future__ import annotations

import sys
import time

import jax
import numpy as np
from rtsampler import adjusted
from rtsampler import diagnostics

import problems

CHAINS = problems.DATA / "chains"


def run(name: str, chain: int, n_draws: int, n_warm: int, rate: float) -> None:
    """Run one chain and store its draws."""
    model = problems.ALL[name]().model
    print(f"{name}: D = {model.dim}, N = {model.n_data}", flush=True)
    begin = time.time()
    result = adjusted.sample_nuts(
        model,
        jax.random.fold_in(jax.random.key(20261223), chain),
        n_steps=n_draws,
        n_chains=1,
        n_warm_up=n_warm,
        target_acceptance=rate,
    )
    seconds = time.time() - begin
    CHAINS.mkdir(exist_ok=True)
    np.savez(
        CHAINS / f"{name}_{chain}.npz",
        draws=np.asarray(result.draws)[0],
        cost=result.cost,
        seconds=seconds,
    )
    print(result, f"\n{seconds:.0f} s", flush=True)


def merge(name: str, first: int, last: int) -> None:
    """Join the chains and store the moments."""
    files = [
        np.load(CHAINS / f"{name}_{chain}.npz")
        for chain in range(first, last + 1)
    ]
    draws = np.stack([file["draws"] for file in files])
    pooled = draws.reshape(-1, draws.shape[-1])
    mean = pooled.mean(0)
    squares = (draws - mean) ** 2
    rhat = np.maximum(
        diagnostics.split_rhat(draws), diagnostics.split_rhat(squares)
    )
    effective = np.asarray(diagnostics.effective_size(draws))
    effective_squares = np.asarray(diagnostics.effective_size(squares))
    covariance = np.cov(pooled.T)
    print(
        f"{name}: {draws.shape[0]} chains of {draws.shape[1]} draws, largest "
        f"R-hat {rhat.max():.4f}, smallest effective number "
        f"{effective.min():.0f} for x and {effective_squares.min():.0f} for "
        f"squares, median {np.median(effective_squares):.0f}, condition "
        f"number {np.linalg.cond(covariance):.3g}",
        flush=True,
    )
    np.savez(
        problems.DATA / f"reference_{name}.npz",
        mean=mean,
        covariance=covariance,
        rhat=rhat,
        effective=effective,
        effective_squares=effective_squares,
        shape=draws.shape[:2],
        cost=np.array([file["cost"] for file in files]),
        seconds=np.array([file["seconds"] for file in files]),
    )


def main() -> None:
    """Read the command line."""
    name, action, *rest = sys.argv[1:]
    if action == "merge":
        first, last = (int(value) for value in (rest + ["0", "3"][len(rest) :]))
        merge(name, first, last)
        return
    chain = int(rest[0])
    n_draws = int(rest[1]) if len(rest) > 1 else 2500
    n_warm = int(rest[2]) if len(rest) > 2 else 1000
    rate = float(rest[3]) if len(rest) > 3 else 0.8
    run(name, chain, n_draws, n_warm, rate)


if __name__ == "__main__":
    main()
