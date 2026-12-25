"""Known autocorrelation times next to the runs of the two-mode target.

They belong to the step of the runs and to the limit of many dimensions
(`line_chain.py`), while the curves of the figure `strong_noise` belong to the
Langevin equation, the limit of small steps.
"""

from __future__ import annotations

import time

import numpy as np

import line_chain
import strong_noise_runs

REACH = 13.0
DEGREES = (60, 70)
N_HERMITE = 40


def main() -> None:
    """Solve for all frictions with two sizes of the basis and store both."""
    begin = time.time()
    rows = []
    for friction in strong_noise_runs.FRICTIONS:
        step = strong_noise_runs.step_for(friction)
        rows.append(
            [
                line_chain.LineChain(
                    strong_noise_runs.modes_potential,
                    REACH,
                    step,
                    2 * friction / step,
                    degree,
                    N_HERMITE,
                ).times()
                for degree in DEGREES
            ]
        )
        print(f"gamma_n {friction} h {step}", rows[-1], flush=True)
    small, large = np.array(rows).transpose(1, 0, 2)
    np.savez(
        strong_noise_runs.DATA / "strong_noise_modes_reference.npz",
        friction=np.array(strong_noise_runs.FRICTIONS),
        times=large,
        error=np.abs(large - small),
        degrees=DEGREES,
        n_hermite=N_HERMITE,
        seconds=time.time() - begin,
    )


if __name__ == "__main__":
    main()
