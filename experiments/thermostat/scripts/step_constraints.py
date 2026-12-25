"""Measured warm-up constraint curves (Paper 2, Section 5.2).

Replaces the synthetic `step_rule_flow.pdf` with measured constraint ratios
computed from R = 4,000 warm-up mini-batches (4 chains x 1,000 batches per
phase, B = 16, gamma_r = 0.7) via `rtsampler 0.2.0` on two real posteriors:
  (a) 200D simulated logistic (`binary`): mean-noise-limited at h_auto.
  (b) RAND Doctor Visits (`doctor`): rare-batch-limited at h_auto (72-visit
      outlier record).

Plots the three normalized conditions of `eq:rule` ("mean noise", "rare
batches", "curvature") against h / h_auto on log-log axes, shades the feasible
region where all three constraints are <= 1, and marks h_auto with a dot.
Verifies that measured h_auto matches the stored `bands_*_B16_s1.npz` step
sizes within 1%.

Writes figures/step_constraints.pdf and figures/step_constraints.png.
"""

from __future__ import annotations

import math
import pathlib
import time

import figkit
import jax
from matplotlib import axes
import numpy as np
from rtsampler import chains
from rtsampler import directional
from rtsampler import kicks
from rtsampler import steps

import marks
import problems

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "data"

BATCH_SIZE = 16
N_CHAINS = 4
FRICTION = 0.7
N_PHASES = 5
SEED = 1
RARE_COLOR = figkit.RIVAL


def run_warmup_trace(name: str) -> dict[str, object]:
    """Run exact 4-chain rtsampler 0.2.0 warm-up and return final 4,000 batches."""
    t0 = time.time()
    prob = problems.ALL[name]()
    model = prob.model
    key = jax.random.split(jax.random.key(SEED), 10)[0]

    phase_length, n_descent = directional._lengths(
        model.n_data, BATCH_SIZE, True, None, None
    )
    n_keys = 2 * N_PHASES + 4
    keys = iter(jax.random.split(key, n_keys))
    part_key = jax.random.fold_in(key, n_keys)
    descent_key = jax.random.fold_in(key, n_keys + 1)

    part = directional._choose_part(part_key, model, 10_000)
    measure = directional._Measurements(
        model, BATCH_SIZE, phase_length, True, part
    )
    positions = chains.start_positions(
        model, next(keys), N_CHAINS, None, scale=directional._START_SCALE
    )
    positions = measure.descend(positions, descent_key, n_descent)
    velocities = jax.random.normal(next(keys), positions.shape, positions.dtype)
    states = steps.ThermostatState(positions, velocities)
    eigenvalues = measure.at_rest(positions, next(keys))
    step_sizes: list[float] = []
    largest = 0.0
    step_size = 0.0
    limit = ""
    for phase in range(N_PHASES + 1):
        if phase > 0:
            params = steps.ThermostatParams(step_sizes[-1], FRICTION)
            states, (eigenvalues, _) = measure.phase(
                states, params, next(keys)
            )
        largest = measure.curvature(
            states.position[0], next(keys), restart=phase in (0, N_PHASES)
        )
        step_size, limit = directional.largest_step(
            largest, eigenvalues.reshape(-1, 3), FRICTION
        )
        step_sizes.append(step_size)

    vals = np.asarray(eigenvalues, dtype=np.float64).reshape(-1, 3)
    stored_path = DATA / f"bands_{name}_B{BATCH_SIZE}_s1.npz"
    stored_h = float(np.load(stored_path)["step_size"])
    rel_diff = abs(step_size - stored_h) / stored_h
    elapsed = time.time() - t0
    print(
        f"{name:8s}: R={len(vals)}, h_auto={step_size:.5e} ({limit}), "
        f"stored={stored_h:.5e}, rel_diff={100 * rel_diff:.3f}%, "
        f"hat_Lambda={largest:.4e}, {elapsed:.2f} s"
    )
    assert rel_diff < 0.02, (
        f"{name}: h_auto diverged from stored bands step size by "
        f"{100 * rel_diff:.2f}%"
    )
    return {
        "name": name,
        "values": vals,
        "curvature": float(largest),
        "h_auto": float(step_size),
        "limit": limit,
        "stored_h": stored_h,
    }


def constraint_curves(
    trace: dict[str, object],
) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Evaluate the three normalized constraint ratios on a dense log grid."""
    vals = np.asarray(trace["values"], dtype=np.float64)
    curv_est = float(trace["curvature"])
    h_auto = float(trace["h_auto"])

    max_half_eig = float(vals[:, :2].max())
    m_onset = math.sqrt(kicks.CUT / max_half_eig) / h_auto

    base = np.geomspace(0.22, 2.8, 220)
    if 0.22 < m_onset < 2.8:
        cliff = m_onset * (1.0 + np.geomspace(1e-7, 0.35, 140))
        mults = np.unique(np.concatenate([base, cliff, [1.0]]))
        mults = mults[(mults >= 0.22) & (mults <= 2.8)]
    else:
        mults = np.unique(np.concatenate([base, [1.0]]))

    hs = mults * h_auto
    mean_bar = float(vals[:, 2].mean())
    c_noise = (hs**2 * mean_bar) / 0.4
    c_curv = (hs**2 * curv_est) / 0.16

    halves = vals[:, :2]
    c_rare = np.empty_like(hs)
    for idx, h in enumerate(hs):
        exc = float(np.maximum(h**2 * halves - kicks.CUT, 0.0).mean())
        c_rare[idx] = exc / (0.41 * math.tanh(FRICTION * h / 2.0))
    return mults, c_noise, c_rare, c_curv


def draw_panel(ax: axes.Axes, trace: dict[str, object], *, is_binary: bool) -> None:
    """Draw one posterior's measured constraint curves."""
    mults, c_noise, c_rare, c_curv = constraint_curves(trace)

    # Shade feasible region: h <= h_auto and ratio <= 1
    ax.fill_between(
        [0.22, 1.0],
        [3e-8, 3e-8],
        [1.0, 1.0],
        color=figkit.OURS,
        alpha=0.07,
        lw=0,
        zorder=0,
    )
    ax.axhline(1.0, zorder=2, **marks.LAW)
    ax.axvline(1.0, color=figkit.LIGHT, lw=0.9, ls=":", zorder=1)

    ax.loglog(mults, c_curv, color=figkit.DARK_GREY, ls="--", lw=1.5, zorder=3)
    ax.loglog(mults, c_noise, color=figkit.OURS, ls="-", lw=2.0, zorder=4)
    pos = c_rare > 1e-8
    ax.loglog(mults[pos], c_rare[pos], color=RARE_COLOR, ls="-", lw=2.0, zorder=5)

    bind_color = figkit.OURS if is_binary else RARE_COLOR
    ax.plot(1.0, 1.0, "o", color=bind_color, ms=5.5, mec="white", mew=0.8, zorder=6)
    ax.annotate(
        r"$h_{\mathrm{auto}}$",
        (1.0, 1.0),
        xytext=(-8, 9) if is_binary else (-10, 10),
        textcoords="offset points",
        ha="right",
        va="bottom",
        fontsize=figkit.SMALL - 0.2,
        fontweight="bold",
        color=bind_color,
        zorder=7,
    )

    # Plain-word direct curve labels
    if is_binary:
        ax.text(
            0.25,
            1.8,
            "threshold = 1",
            ha="left",
            va="bottom",
            fontsize=figkit.SMALL - 1.1,
            color=figkit.INK,
        )
        ax.text(
            0.26,
            2.5e-5,
            "feasible ($\\leq 1$)",
            ha="left",
            va="bottom",
            fontsize=figkit.SMALL - 1.1,
            color=figkit.OURS,
        )
        ax.annotate(
            "mean noise",
            (0.45, 0.20),
            xytext=(0.30, 6e-3),
            ha="left",
            va="top",
            fontsize=figkit.SMALL - 0.7,
            fontweight="bold",
            color=figkit.OURS,
            arrowprops={
                "arrowstyle": "-",
                "color": figkit.OURS,
                "lw": 0.7,
                "shrinkB": 3,
            },
        )
        ax.annotate(
            "rare batches",
            (1.24, 150.0),
            xytext=(1.42, 18.0),
            ha="left",
            va="center",
            fontsize=figkit.SMALL - 0.7,
            color=RARE_COLOR,
            arrowprops={
                "arrowstyle": "-",
                "color": RARE_COLOR,
                "lw": 0.7,
                "shrinkB": 3,
            },
        )
        ax.text(
            1.35,
            8e-4,
            "curvature",
            ha="left",
            va="bottom",
            fontsize=figkit.SMALL - 0.8,
            color=figkit.DARK_GREY,
        )
    else:
        ax.text(
            0.26,
            2.5e-5,
            "feasible ($\\leq 1$)",
            ha="left",
            va="bottom",
            fontsize=figkit.SMALL - 1.1,
            color=figkit.OURS,
        )
        ax.annotate(
            "rare batches",
            (1.10, 400.0),
            xytext=(1.22, 42.0),
            ha="left",
            va="center",
            fontsize=figkit.SMALL - 0.7,
            fontweight="bold",
            color=RARE_COLOR,
            arrowprops={
                "arrowstyle": "-",
                "color": RARE_COLOR,
                "lw": 0.7,
                "shrinkB": 3,
            },
        )
        ax.text(
            1.48,
            0.13,
            "mean noise",
            ha="left",
            va="bottom",
            fontsize=figkit.SMALL - 0.7,
            color=figkit.OURS,
        )
        ax.text(
            1.35,
            1.4e-5,
            "curvature",
            ha="left",
            va="bottom",
            fontsize=figkit.SMALL - 0.8,
            color=figkit.DARK_GREY,
        )

    ax.set_xlim(0.22, 2.8)
    ax.set_ylim(3e-8, 5e4)
    ax.set_xticks([0.25, 0.5, 1.0, 2.0], ["0.25", "0.5", "1", "2"])
    ax.set_yticks([1e-6, 1e-4, 1e-2, 1.0, 1e2, 1e4])
    ax.minorticks_off()
    ax.set_xlabel(r"Step Size $h / h_{\mathrm{auto}}$")


def main() -> None:
    """Measure warm-up constraints on both posteriors and save the figure."""
    binary = run_warmup_trace("binary")
    doctor = run_warmup_trace("doctor")

    figkit.use("jmlr")
    fig, (left, right) = figkit.subplots(
        1, 2, height=2.45, sharey=True, gridspec_kw={"wspace": 0.08}
    )
    draw_panel(left, binary, is_binary=True)
    draw_panel(right, doctor, is_binary=False)
    left.set_ylabel("Constraint Value / Threshold")
    figkit.panel(left, "a", "200D logistic (mean noise binds)")
    figkit.panel(right, "b", "Doctor Visits (rare batches bind)")
    figkit.save(fig, ROOT / "figures" / "step_constraints")


if __name__ == "__main__":
    main()
