"""Spread of the automatic step over independent warm-ups, for one problem.

Usage: seeds.py NAME [warm-ups] [batch size]
Every warm-up uses the defaults of the paper: four chains from the prior and
five phases of 1,000 steps. Writes data/seeds_NAME_B.npz.
"""

from __future__ import annotations

import sys
import time

import jax
import numpy as np

import bench
import problems


def main() -> None:
    """Repeat the warm-up with independent keys."""
    name = sys.argv[1]
    number = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    batch_size = int(sys.argv[3]) if len(sys.argv) > 3 else 16
    problem = problems.ALL[name]()
    begin = time.time()
    found = [
        bench.warm(problem, key, batch_size=batch_size, n_chains=4)
        for key in jax.random.split(jax.random.key(101), number)
    ]
    sizes = np.array([float(warm.params.step_size) for warm in found])
    passes = np.array([warm.cost / problem.model.n_data for warm in found])
    limits = [str(warm.limit) for warm in found]
    np.savez(
        problems.DATA / f"seeds_{name}_B{batch_size}.npz",
        step_sizes=sizes,
        passes=passes,
        limits=limits,
    )
    print(
        f"{name}: h median {np.median(sizes):.4g}, range over median "
        f"{sizes.min() / np.median(sizes):.3f} to "
        f"{sizes.max() / np.median(sizes):.3f}, limits "
        f"{sorted(set(limits))}, passes of four chains {passes[0]:.4g}, "
        f"{time.time() - begin:.0f} s",
        flush=True,
    )


if __name__ == "__main__":
    main()
