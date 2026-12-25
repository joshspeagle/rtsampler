"""What a reference point (control variates) does to the price of a draw.

Usage: reference_points.py NAME [passes per chain] [seed]
       reference_points.py numbers

The directional thermostat runs on the same posterior with two kinds of score
estimates. The plain ones use the default friction 0.7. The others are the
differences to the gradients at a reference point, which is the mean of the
positions of all chains after the plain warm-up, and their friction is one over
the largest posterior standard deviation. Each kind has a warm-up of its own. In
a generalized linear model one stored number per datum gives its gradient at the
reference point, so a batch costs B datum-gradients for both kinds.

The file data/reference_points_NAME.npz holds, for both kinds and every
principal direction, the ratio of the variances and the passes per draw of the
position and of its square. The command `numbers` writes macros for the text.
"""

from __future__ import annotations

import sys
import time

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import chains
from rtsampler import core
from rtsampler import steps

import bench
import problems

N_CHAINS = 32
N_BLOCKS = 40
BATCH_SIZE = 16
NAMES = {"housing_student": "Housing", "doctor": "Doctor"}


def price(blocks: np.ndarray, passes: float, lags: np.ndarray) -> np.ndarray:
    """Return the passes per draw of a quantity with the variance one."""
    return bench.long_run_variance(blocks, lags) * passes


def run(name: str, passes: float, seed: int) -> None:
    """Run both kinds on one posterior and store the prices."""
    problem = problems.ALL[name]()
    model = problem.model
    whitener, mean = jnp.asarray(problem.whitener()), jnp.asarray(problem.mean)
    widest = problem.spreads()[1]
    spread = 1 / (np.asarray(problem.whitener()) ** 2).sum(1)

    def observe(position: jax.Array) -> tuple[jax.Array, jax.Array]:
        z = whitener @ (position - mean)
        return z, z**2

    keys = jax.random.split(jax.random.key(seed), 4)
    found = bench.warm(
        problem, keys[0], batch_size=BATCH_SIZE, n_chains=N_CHAINS
    )
    point = found.states.position.mean(0)
    distance = float(jnp.linalg.norm(whitener @ (point - mean)))
    anchored = core.with_reference_point(model, point)
    found_anchored = bench.warm(
        problem._replace(model=anchored),
        keys[1],
        batch_size=BATCH_SIZE,
        n_chains=N_CHAINS,
        start=np.asarray(found.states.position),
        friction=1 / widest,
    )
    kinds = [
        ("plain", model, found, keys[2]),
        ("anchored", anchored, found_anchored, keys[3]),
    ]
    saved: dict[str, np.ndarray | float] = {"distance": distance}
    for kind, target, warmed, key in kinds:
        begin = time.time()
        per_pass = model.n_data / BATCH_SIZE
        thin = int(np.ceil(passes * per_pass / N_BLOCKS))
        _, trace = chains.run_chains(
            steps.directional(target),
            warmed.states,
            warmed.params,
            chains.batch_indices(target, BATCH_SIZE),
            key,
            thin * N_BLOCKS,
            observe=observe,
            thin=thin,
            average=True,
            block_length=thin,
        )
        first, second = (
            np.asarray(leaf)[:, N_BLOCKS // 5 :] for leaf in trace.draws
        )
        ratio = second.mean((0, 1))
        data_passes = bench.predicted_passes(
            problem._replace(model=target),
            warmed.states.position,
            jax.random.fold_in(key, 1),
        )
        relaxation = bench.relaxation_steps(
            data_passes, spread, warmed.params, per_pass
        )
        lags = bench.lags_for(relaxation, thin)
        prices = price(first, thin / per_pass, lags) / ratio
        # The variance of z^2 is 2 for a normal z.
        square_prices = price(second, thin / per_pass, lags) / (2 * ratio**2)
        step_size, friction = warmed.params
        saved |= {
            f"{kind}_ratio": ratio,
            f"{kind}_price": prices,
            f"{kind}_square_price": square_prices,
            f"{kind}_step_size": step_size,
            f"{kind}_friction": friction,
            f"{kind}_predicted": data_passes,
            f"{kind}_lags": lags,
        }
        print(
            f"{name} {kind:9s} h={step_size:.3g} friction={friction:.3g} "
            f"limit {warmed.limit}: ratios {ratio.min():.3f} to "
            f"{ratio.max():.3f}, passes per draw {np.median(prices):.3g} "
            f"median {prices.max():.3g} worst, of squares "
            f"{np.median(square_prices):.3g} and {square_prices.max():.3g}, "
            f"{time.time() - begin:.0f} s",
            flush=True,
        )
    np.savez(problems.DATA / f"reference_points_{name}.npz", **saved)


def numbers() -> None:
    """Write the macros that the text uses."""
    lines = ["% Written by scripts/reference_points.py. Do not edit."]
    for name, short in NAMES.items():
        with np.load(problems.DATA / f"reference_points_{name}.npz") as found:
            for kind, word in (("plain", "Plain"), ("anchored", "Anchored")):
                values = {
                    "Median": np.median(found[f"{kind}_price"]),
                    "Worst": found[f"{kind}_price"].max(),
                    "Low": found[f"{kind}_ratio"].min(),
                    "High": found[f"{kind}_ratio"].max(),
                }
                lines += [
                    rf"\newcommand{{\{word}{short}{key}}}{{{value:.2f}}}"
                    for key, value in values.items()
                ]
    target = problems.DATA.parent / "numbers" / "reference_points.tex"
    target.write_text("\n".join(lines) + "\n", encoding="utf-8", newline="\n")
    print("\n".join(lines))


def main() -> None:
    """Run one posterior, or write the numbers."""
    if sys.argv[1] == "numbers":
        numbers()
        return
    passes = float(sys.argv[2]) if len(sys.argv) > 2 else 800.0
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    run(sys.argv[1], passes, seed)


if __name__ == "__main__":
    main()
