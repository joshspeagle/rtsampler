"""Paper 1 redesigned mechanism figure (P1-R1) and Supplement S2 noiseless orbit.

Main figure (`figures/mechanism.pdf`, JMLR 6.0 in): 3-panel free-particle
(s === 0) simulation showing how identical gradient noise heats HMC energy
while turning ray-tracer directions at the exact same rate gamma_n:
  (a) 2D free-particle velocity tips after 1, 10, and 100 pure-noise kicks
      (h * sigma = 0.3, 200 replicates): HMC clouds expand across reference
      rings r = 1, 1.5, 2 while ray-tracer tips stay on the unit circle.
  (b) Mean kinetic energy |v|^2 / D vs gamma_n * t (D = 400, 400 replicates):
      HMC rises linearly along 1 + 2 * gamma_n * t while ray tracer stays at 1.
  (c) Mirror direction memory cos<(v_0, v_t)> vs gamma_n * t on a log y-axis:
      ray tracer decays exponentially along exp(-gamma_n * t) while HMC decays
      algebraically along (1 + 2 * gamma_n * t)^(-1/2).

Supplement figure (`figures/supp_noiseless_orbit.pdf`, Supp S2): clean 2-panel
export of the noiseless planar Gaussian orbit with equal-time marks and its
speed profile |v(t)| / sqrt(2) along the orbit.

Also preserves all existing macros in `numbers/mechanism.tex` from stored
`data/mechanism.npz` and saves the free-particle simulation to
`data/mechanism_free.npz` (using `rtsampler` 0.2.0 `kicks.kick`).
"""

from __future__ import annotations

import math
import pathlib

import figkit
import jax
import jax.numpy as jnp
from matplotlib import axes
from matplotlib import patches
import numpy as np
import numpy.typing as npt
import rtsampler
from rtsampler import kicks
from scipy import integrate

import macros
import marks

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FIGURES = HERE.parent / "figures"
PACKAGE = pathlib.Path(rtsampler.__file__).parents[2].name

# Free-particle simulation settings
PLANE_REPS = 200
PLANE_H_SIGMA = 0.30
PLANE_KICKS = (1, 10, 100)
PLANE_SEED = 2026

HIGH_DIM = 400
HIGH_REPS = 400
HIGH_STEP = 0.02
HIGH_SIGMA = 10.0  # gamma_n = sigma^2 * h / 2 = 1.0
HIGH_STEPS = 150   # gamma_n * t in [0, 3.0]
HIGH_SEED = 2027

# Legacy noiseless orbit settings (Supp S2)
START = np.array([-0.15, -0.45])
ANGLE = math.radians(25.0)
MARKS = 12
SPREAD = 0.3
SEED = 2000

Array = npt.NDArray[np.float64]


def simulate_free_particle() -> dict[str, Array]:
    """Run both free-particle (s === 0) simulations using rtsampler 0.2.0 kicks."""
    rng_plane = np.random.default_rng(PLANE_SEED)
    # 2D plane: v_0 / sqrt(2) = (1, 0), so |v_0| = sqrt(2)
    # Each kick adds h * sigma * zeta (zeta ~ N(0, I_2)) to v in HMC,
    # so v / sqrt(2) changes by (h * sigma / sqrt(2)) * zeta.
    # For the ray tracer in D = 2, impulse = (h * sqrt(2) / (2 - 1)) * sigma * zeta,
    # keeping u = v / sqrt(2) strictly on the unit circle.
    max_k = max(PLANE_KICKS)
    noise_2d = rng_plane.standard_normal((max_k, PLANE_REPS, 2))
    v_hmc = np.tile(np.array([math.sqrt(2.0), 0.0]), (PLANE_REPS, 1))
    u_ray = jnp.tile(jnp.array([1.0, 0.0]), (PLANE_REPS, 1))
    turn_batch = jax.jit(jax.vmap(kicks.kick, (0, 0)))

    out: dict[str, Array] = {}
    for step_idx in range(1, max_k + 1):
        z = noise_2d[step_idx - 1]
        v_hmc = v_hmc + PLANE_H_SIGMA * z
        # Use effective tangent-scale impulse h * sigma * z / sqrt(2) in 2D
        # so the angular kick variance per step matches h^2 * sigma^2.
        impulse_2d = jnp.asarray((PLANE_H_SIGMA / math.sqrt(2.0)) * z)
        u_ray, _ = turn_batch(u_ray, impulse_2d)
        if step_idx in PLANE_KICKS:
            out[f"plane_hmc_{step_idx}"] = (v_hmc / math.sqrt(2.0)).copy()
            out[f"plane_ray_{step_idx}"] = np.asarray(u_ray, dtype=np.float64)

    # High-D free-particle (D = 400, gamma_n = 1.0, t in [0, 3.0])
    rng_hi = np.random.default_rng(HIGH_SEED)
    u0 = np.zeros((HIGH_REPS, HIGH_DIM), dtype=np.float64)
    u0[:, 0] = 1.0
    v_hmc_hi = math.sqrt(HIGH_DIM) * u0.copy()
    u_ray_hi = jnp.asarray(u0)

    gamma_n = 0.5 * HIGH_SIGMA**2 * HIGH_STEP
    gt_grid = np.zeros(HIGH_STEPS + 1, dtype=np.float64)
    hmc_energy = np.ones(HIGH_STEPS + 1, dtype=np.float64)
    ray_energy = np.ones(HIGH_STEPS + 1, dtype=np.float64)
    hmc_cos = np.ones(HIGH_STEPS + 1, dtype=np.float64)
    ray_cos = np.ones(HIGH_STEPS + 1, dtype=np.float64)

    imp_factor = HIGH_STEP * math.sqrt(HIGH_DIM) / (HIGH_DIM - 1) * HIGH_SIGMA
    hmc_factor = HIGH_STEP * HIGH_SIGMA

    for k in range(1, HIGH_STEPS + 1):
        z = rng_hi.standard_normal((HIGH_REPS, HIGH_DIM))
        v_hmc_hi = v_hmc_hi + hmc_factor * z
        u_ray_hi, _ = turn_batch(u_ray_hi, jnp.asarray(imp_factor * z))
        u_ray_np = np.asarray(u_ray_hi, dtype=np.float64)

        gt_grid[k] = gamma_n * (k * HIGH_STEP)
        v_sq = np.sum(v_hmc_hi**2, axis=1)
        hmc_energy[k] = float(np.mean(v_sq) / HIGH_DIM)
        ray_energy[k] = float(np.mean(np.sum(u_ray_np**2, axis=1)))
        hmc_cos[k] = float(np.mean(v_hmc_hi[:, 0] / np.sqrt(v_sq)))
        ray_cos[k] = float(np.mean(u_ray_np[:, 0]))

    out |= {
        "gt": gt_grid,
        "hmc_energy": hmc_energy,
        "ray_energy": ray_energy,
        "hmc_cos": hmc_cos,
        "ray_cos": ray_cos,
        "plane_h_sigma": np.array(PLANE_H_SIGMA),
        "high_dim": np.array(HIGH_DIM),
        "high_reps": np.array(HIGH_REPS),
        "high_gamma_n": np.array(gamma_n),
    }
    np.savez(DATA / "mechanism_free.npz", **out, package=PACKAGE)
    return out


def draw_tips(ax: axes.Axes, free: dict[str, Array]) -> None:
    """Draw panel (a): velocity tips after 1, 10, 100 kicks."""
    ax.set_aspect("equal")
    figkit.bare(ax)

    # Gray reference rings at radius 1, 1.5, 2
    for radius, lw, ls in ((1.0, 1.1, "-"), (1.5, 0.85, "--"), (2.0, 0.85, "--")):
        ax.add_patch(
            patches.Circle(
                (0, 0),
                radius,
                fill=False,
                edgecolor=figkit.GREY if radius > 1.0 else figkit.DARK_GREY,
                lw=lw,
                ls=ls,
                alpha=0.75 if radius > 1.0 else 0.9,
                zorder=1,
            )
        )
    # Ring radius labels along lower-left diagonal (-130 deg) with white halo
    ang_lbl = math.radians(-130.0)
    for radius, txt in ((1.0, "1"), (1.5, "1.5"), (2.0, "2")):
        ax.text(
            (radius + 0.08) * math.cos(ang_lbl),
            (radius + 0.08) * math.sin(ang_lbl),
            txt,
            fontsize=figkit.SMALL - 1.6,
            color=figkit.GREY,
            ha="right",
            va="top",
            bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.82, "pad": 0.3},
            zorder=8,
        )

    # HMC clouds: 100 kicks (back, light), 10 kicks (mid), 1 kick (front, solid)
    hmc_specs = (
        (100, 0.24, 9.0, 2),
        (10, 0.50, 10.5, 3),
        (1, 0.92, 12.0, 4),
    )
    for k, alpha, size, zord in hmc_specs:
        pts = free[f"plane_hmc_{k}"]
        ax.scatter(
            pts[:, 0],
            pts[:, 1],
            s=size,
            marker="s",
            color=figkit.RIVAL,
            alpha=alpha,
            edgecolors="none",
            zorder=zord,
        )

    # Ray tracer tips strictly on unit circle (100 kicks back -> 1 kick front)
    ray_specs = (
        (100, 0.40, 11.0, 5),
        (10, 0.70, 13.0, 6),
        (1, 1.00, 16.0, 7),
    )
    for k, alpha, size, zord in ray_specs:
        pts = free[f"plane_ray_{k}"]
        ax.scatter(
            pts[:, 0],
            pts[:, 1],
            s=size,
            marker="o",
            color=figkit.OURS,
            alpha=alpha,
            edgecolors="none",
            zorder=zord,
        )

    # Initial velocity arrow v_0 / sqrt(D) = (1, 0)
    ax.annotate(
        "",
        (0.98, 0.0),
        (0.0, 0.0),
        arrowprops={"arrowstyle": "-|>", "color": figkit.INK, "lw": 1.35},
        zorder=8,
    )
    ax.text(
        0.43,
        -0.17,
        r"$v_0$",
        fontsize=figkit.SMALL - 0.6,
        color=figkit.INK,
        ha="center",
        va="top",
        bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.85, "pad": 0.5},
        zorder=9,
    )

    # Clean direct labels with white backing so scatter points never collide
    ax.text(
        1.78,
        1.98,
        "HMC\n(1, 10, 100)",
        fontsize=figkit.SMALL - 1.1,
        color=figkit.RIVAL,
        ha="center",
        va="bottom",
        bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.82, "pad": 0.8},
        zorder=9,
    )
    ax.annotate(
        "ray tracer\n(on sphere)",
        (math.cos(math.radians(125)), math.sin(math.radians(125))),
        xytext=(-1.82, 1.98),
        fontsize=figkit.SMALL - 1.1,
        color=figkit.OURS,
        ha="center",
        va="bottom",
        bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.82, "pad": 0.8},
        arrowprops={"arrowstyle": "->", "color": figkit.OURS, "lw": 0.75},
        zorder=9,
    )
    ax.set_xlim(-2.72, 2.78)
    ax.set_ylim(-2.55, 3.05)


def draw_energy_free(ax: axes.Axes, free: dict[str, Array]) -> None:
    """Draw panel (b): free-particle energy |v|^2 / D vs gamma_n * t."""
    gt = free["gt"]
    ax.plot(gt, free["hmc_energy"], color=figkit.RIVAL, lw=2.3, zorder=4)
    ax.plot(gt, free["ray_energy"], color=figkit.OURS, lw=2.4, zorder=5)
    # Draw exact analytical laws on top so both simulation and theory are visible
    ax.plot(gt, 1.0 + 2.0 * gt, **{**marks.LAW, "zorder": 6})
    ax.plot(gt, np.ones_like(gt), **{**marks.LAW, "zorder": 6})

    ax.text(
        1.45,
        4.75,
        "HMC\n" r"$1 + 2\gamma_n t$",
        color=figkit.RIVAL,
        fontsize=figkit.SMALL - 0.8,
        ha="right",
        va="bottom",
    )
    ax.text(
        2.92,
        1.35,
        "ray tracer ($1$)",
        color=figkit.OURS,
        fontsize=figkit.SMALL - 0.8,
        ha="right",
        va="bottom",
    )
    ax.set_xlim(0.0, 3.05)
    ax.set_ylim(0.0, 7.6)
    ax.set_xticks([0, 1, 2, 3])
    ax.set_yticks([1, 3, 5, 7])
    ax.set_xlabel(r"Noise Time $\gamma_n t$")
    ax.set_ylabel(r"Energy $|v|^2 / D$")


def draw_memory_free(ax: axes.Axes, free: dict[str, Array]) -> None:
    """Draw panel (c): mirror direction memory cos<(v_0, v_t)> vs gamma_n * t."""
    gt = free["gt"]
    ax.plot(gt, free["hmc_cos"], color=figkit.RIVAL, lw=2.3, zorder=4)
    ax.plot(gt, free["ray_cos"], color=figkit.OURS, lw=2.4, zorder=5)
    ax.plot(gt, (1.0 + 2.0 * gt) ** -0.5, **{**marks.LAW, "zorder": 6})
    ax.plot(gt, np.exp(-gt), **{**marks.LAW, "zorder": 6})

    ax.text(
        2.92,
        0.52,
        "HMC\n" r"$(1 + 2\gamma_n t)^{-1/2}$",
        color=figkit.RIVAL,
        fontsize=figkit.SMALL - 0.9,
        ha="right",
        va="bottom",
    )
    ax.text(
        1.78,
        0.068,
        "ray tracer\n" r"$e^{-\gamma_n t}$",
        color=figkit.OURS,
        fontsize=figkit.SMALL - 0.9,
        ha="right",
        va="top",
    )
    ax.set_yscale("log")
    ax.set_xlim(0.0, 3.05)
    ax.set_ylim(0.035, 1.35)
    ax.set_xticks([0, 1, 2, 3])
    ax.set_yticks([0.05, 0.1, 0.3, 1.0], ["0.05", "0.1", "0.3", "1"])
    ax.minorticks_off()
    ax.set_xlabel(r"Noise Time $\gamma_n t$")
    ax.set_ylabel(r"Direction Memory $\cos\angle(v_0, v_t)$")


def exact_orbit(sampler: str, times: Array) -> tuple[Array, Array]:
    """Integrate noiseless 2D Gaussian motion for HMC or ray tracer."""
    dim = 2

    def slope(_: float, state: Array) -> Array:
        x, v = state[:2], state[2:]
        force = -x
        if sampler == "ray":
            force = dim / (dim - 1) * (force - v * (force @ v) / (v @ v))
        return np.concatenate([v, force])

    velocity = math.sqrt(dim) * np.array([math.cos(ANGLE), math.sin(ANGLE)])
    solution = integrate.solve_ivp(
        slope,
        (0.0, float(times[-1])),
        np.concatenate([START, velocity]),
        t_eval=times,
        rtol=1e-10,
        atol=1e-12,
    )
    pos = solution.y[:2].T
    vel = solution.y[2:].T
    return pos, np.linalg.norm(vel, axis=1) / math.sqrt(dim)


def draw_supp_noiseless_orbit() -> None:
    """Export clean 2-panel noiseless orbit figure for Supplement S2."""
    fig, (left, right) = figkit.subplots(
        1, 2, height=2.45, gridspec_kw={"width_ratios": [1.05, 1.05]}
    )
    # Panel (a): unclipped planar orbits with equal-time marks
    left.set_aspect("equal")
    figkit.bare(left)
    for radius, label in ((1.0, "$r=1$"), (2.0, "$r=2$")):
        left.add_patch(
            patches.Circle((0, 0), radius, fill=False, edgecolor=figkit.LIGHT, lw=1.0, zorder=1)
        )
        left.text(
            -radius * 0.72,
            -radius * 0.72,
            label,
            fontsize=figkit.SMALL - 1.3,
            color=figkit.GREY,
            ha="right",
            va="top",
        )
    fine = np.linspace(0.0, math.pi, 400)
    mark_t = np.linspace(0.0, math.pi, MARKS + 1)
    for sampler, color, marker, lw, ms in (
        ("hmc", figkit.RIVAL, "s", 1.7, 3.8),
        ("ray", figkit.OURS, "o", 2.0, 4.1),
    ):
        pos_f, _ = exact_orbit(sampler, fine)
        pos_m, _ = exact_orbit(sampler, mark_t)
        left.plot(pos_f[:, 0], pos_f[:, 1], color=color, lw=lw, zorder=3 if sampler == "hmc" else 4)
        left.plot(pos_m[:, 0], pos_m[:, 1], marker, color=color, ms=ms, zorder=4 if sampler == "hmc" else 5)
    left.plot(*START, "o", ms=5.5, color=figkit.INK, zorder=6)
    left.text(START[0] + 0.12, START[1] - 0.10, "start", va="top", ha="left", fontsize=figkit.SMALL - 0.5)
    # Place labels unambiguously beside their own trajectories (clear of r=2)
    left.text(-0.55, 1.48, "ray tracer", color=figkit.OURS, ha="right", va="bottom", fontsize=figkit.SMALL - 0.3)
    left.text(
        1.14,
        -0.44,
        "HMC",
        color=figkit.RIVAL,
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 0.3,
        bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.88, "pad": 0.6},
        zorder=7,
    )
    left.set_xlim(-2.22, 2.22)
    left.set_ylim(-2.15, 2.25)

    # Panel (b): speed |v(t)| / sqrt(2) along the same orbit
    right.axhline(1.0, **marks.LAW)
    for sampler, color, lw in (("hmc", figkit.RIVAL, 1.8), ("ray", figkit.OURS, 2.1)):
        _, spd_f = exact_orbit(sampler, fine)
        _, spd_m = exact_orbit(sampler, mark_t)
        right.plot(fine / math.pi, spd_f, color=color, lw=lw, zorder=3 if sampler == "hmc" else 4)
        marker = "s" if sampler == "hmc" else "o"
        right.plot(mark_t / math.pi, spd_m, marker, color=color, ms=3.5, zorder=4 if sampler == "hmc" else 5)
    right.text(0.70, 1.07, "ray tracer (constant speed)", color=figkit.OURS, ha="center", va="bottom", fontsize=figkit.SMALL - 0.7)
    right.text(0.58, 0.72, "HMC (slows in tail)", color=figkit.RIVAL, ha="center", va="center", fontsize=figkit.SMALL - 0.7)
    right.set_xlim(-0.02, 1.02)
    right.set_ylim(0.15, 1.25)
    right.set_xticks([0.0, 0.25, 0.5, 0.75, 1.0], ["0", r"$\pi/4$", r"$\pi/2$", r"$3\pi/4$", r"$\pi$"])
    right.set_xlabel(r"Integration Time $t$")
    right.set_ylabel(r"Speed $|v(t)| / \sqrt{D}$")

    figkit.panel(left, "a", r"noiseless orbits on $\mathcal{N}(0, I_2)$")
    figkit.panel(right, "b", "speed along the orbit")
    figkit.save(fig, FIGURES / "supp_noiseless_orbit")


def preserve_legacy_macros() -> dict[str, str]:
    """Preserve all existing Mechanism* macros from stored data/mechanism.npz."""
    with np.load(DATA / "mechanism.npz") as stored:
        runs = dict(stored)
    numbers: dict[str, str] = {
        "Friction": f"{runs['sigma'] ** 2 * runs['step'] / 2:.1f}"
    }
    for sampler in ("hmc", "ray"):
        mean, error, known = (
            runs[f"{sampler}_{kind}"] for kind in ("mean", "error", "known")
        )
        score = np.abs(mean - known) / error
        name = sampler.capitalize()
        numbers[f"{name}Last"] = macros.uncertain(mean[-1], error[-1])
        numbers[f"{name}LastKnown"] = f"{known[-1]:.4f}"
        numbers[f"{name}LargestDeviation"] = f"{score.max():.1f}"
    rng = np.random.default_rng(SEED)
    velocity = np.array([math.cos(ANGLE + 0.5), math.sin(ANGLE + 0.5)])
    noise = SPREAD * rng.standard_normal((40, 2))
    square = float(((velocity + noise) ** 2).sum(1).mean())
    numbers["SquaredLength"] = f"{square:.2f}"
    numbers["SquaredLengthKnown"] = f"{1 + 2 * SPREAD**2:.2f}"
    numbers["LengthKnown"] = f"{math.sqrt(1 + 2 * SPREAD**2):.2f}"
    return numbers


def main() -> None:
    """Run free-particle simulation, draw main + supp figures, write macros."""
    figkit.use("jmlr")
    free = simulate_free_particle()

    fig, panels = figkit.subplots(
        1, 3, height=2.22, gridspec_kw={"width_ratios": [1.08, 1.0, 1.05]}
    )
    draw_tips(panels[0], free)
    draw_energy_free(panels[1], free)
    draw_memory_free(panels[2], free)
    figkit.panel(panels[0], "a", "velocity tips (1, 10, 100 kicks)")
    figkit.panel(panels[1], "b", "energy")
    figkit.panel(panels[2], "c", "direction memory")
    figkit.save(fig, FIGURES / "mechanism")

    draw_supp_noiseless_orbit()

    numbers = preserve_legacy_macros()
    numbers |= {
        "FreeHmcEnergyLast": f"{free['hmc_energy'][-1]:.2f}",
        "FreeRayCosLast": f"{free['ray_cos'][-1]:.3f}",
        "FreeHmcCosLast": f"{free['hmc_cos'][-1]:.3f}",
    }
    macros.write("mechanism", numbers)
    print(numbers)


if __name__ == "__main__":
    main()
