"""Paper 1 schematic (P1-N1): constant speed turns every force into a rotation.

Replaces sphere_geometry(a) in Section 2.1.
Panel (a) compares one push hg on the velocity sphere |v| = sqrt(D): HMC adds
hg freely and lengthens |v| by more than 30%, whereas the ray tracer removes
the radial component via (I - vv^T/D) and rotates v along the sphere by turn
angle delta.
Panel (b) maps 24 equally spaced unit directions through the exact hyperbolic
turn K_h on a D = 3 slice (exaggerated delta = 0.65), showing directions
bunching toward e = g / |g| with a blue solid-angle density ribbon illustrating
phase-space volume compression z_h^{-(D-1)}.
Writes figures/ray_geometry.pdf and .png at JMLR width (6.0 in).
"""

from __future__ import annotations

import math
import pathlib

import figkit
from matplotlib import axes
from matplotlib import patches
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent


def exact_turn_angle(theta: np.ndarray, delta: float) -> tuple[np.ndarray, np.ndarray]:
    """Apply the exact hyperbolic turn eq:turn toward e = (0, 1).

    Args:
        theta: Angles on the unit circle (radians, measured from +x axis).
        delta: Hyperbolic turn parameter h |g| / (D - 1) > 0.

    Returns:
        Tuple of (theta_after, z_h) arrays with the same shape as theta.
    """
    ux = np.cos(theta)
    uy = np.sin(theta)
    zh = np.cosh(delta) + uy * np.sinh(delta)
    ux_new = ux / zh
    uy_new = (uy * np.cosh(delta) + np.sinh(delta)) / zh
    return np.arctan2(uy_new, ux_new), zh


def draw_responses(ax: axes.Axes) -> None:
    """Draw panel (a): HMC lengthens vs ray tracer removes radial part and rotates."""
    ax.set_xlim(-1.55, 1.92)
    ax.set_ylim(-1.18, 1.76)
    ax.set_aspect("equal")
    figkit.bare(ax)

    # Sphere |v| = sqrt(D) drawn as unit circle
    ax.add_patch(
        patches.Circle((0, 0), 1.0, fill=False, edgecolor=figkit.INK, lw=1.15, zorder=2)
    )
    ax.plot(0, 0, "o", color=figkit.INK, ms=2.6, zorder=6)

    # Initial velocity v at theta0 = 18 deg, upward push hg so HMC overshoots > 50%
    theta0 = math.radians(18.0)
    v0 = np.array([math.cos(theta0), math.sin(theta0)])
    hg = np.array([0.0, 0.85])
    v_hmc = v0 + hg  # |v_hmc| = 1.518 (+52% radius overshoot)

    # Decompose hg at tip of v0 into radial and tangential components
    radial_dir = v0
    tang_dir = np.array([-math.sin(theta0), math.cos(theta0)])
    hg_rad = float(hg @ radial_dir) * radial_dir
    hg_tan = float(hg @ tang_dir) * tang_dir

    # Exact ray tracer rotated velocity v' on the circle (delta = 0.72 for crisp arc)
    delta = 0.72
    theta1_arr, _ = exact_turn_angle(np.array([theta0]), delta)
    theta1 = float(theta1_arr[0])
    v1 = np.array([math.cos(theta1), math.sin(theta1)])

    # Faint tangent line v^perp at v0
    t_lo = v0 - 0.35 * tang_dir
    t_hi = v0 + 1.05 * tang_dir
    ax.plot(
        [t_lo[0], t_hi[0]],
        [t_lo[1], t_hi[1]],
        color=figkit.LIGHT,
        lw=0.9,
        ls="--",
        zorder=1,
    )

    # Push hg (gray arrow from tip of v0)
    ax.annotate(
        "",
        v_hmc,
        v0,
        arrowprops={"arrowstyle": "-|>", "color": figkit.GREY, "lw": 1.25},
        zorder=4,
    )

    # Radial part removed by (I - vv^T/D): dotted segment from v0 + hg_tan to v_hmc
    # and radial vector from v0 to v0 + hg_rad
    ax.plot(
        [v0[0] + hg_tan[0], v_hmc[0]],
        [v0[1] + hg_tan[1], v_hmc[1]],
        color=figkit.GREY,
        lw=1.0,
        ls=":",
        zorder=3,
    )
    ax.annotate(
        "",
        v0 + hg_rad,
        v0,
        arrowprops={"arrowstyle": "-|>", "color": figkit.GREY, "lw": 1.1, "ls": ":"},
        zorder=4,
    )

    # Tangential projection (I - vv^T/D) hg in blue along tangent line
    ax.annotate(
        "",
        v0 + hg_tan,
        v0,
        arrowprops={"arrowstyle": "-|>", "color": figkit.OURS, "lw": 1.6},
        zorder=5,
    )

    # HMC velocity v + hg in orange (extends visibly outside the circle!)
    ax.annotate(
        "",
        v_hmc,
        (0, 0),
        arrowprops={"arrowstyle": "-|>", "color": figkit.RIVAL, "lw": 1.9},
        zorder=5,
    )
    # Subtle orange arc segment at HMC radius showing radius inflation
    hmc_r = float(np.linalg.norm(v_hmc))
    hmc_th = math.atan2(v_hmc[1], v_hmc[0])
    arc_h = np.linspace(hmc_th - 0.22, hmc_th + 0.14, 40)
    ax.plot(
        hmc_r * np.cos(arc_h),
        hmc_r * np.sin(arc_h),
        color=figkit.RIVAL,
        lw=0.9,
        ls="--",
        alpha=0.75,
        zorder=2,
    )

    # Initial velocity v (black) and rotated ray-tracer velocity v' (blue)
    ax.annotate(
        "",
        v0,
        (0, 0),
        arrowprops={"arrowstyle": "-|>", "color": figkit.INK, "lw": 1.5},
        zorder=5,
    )
    ax.annotate(
        "",
        v1,
        (0, 0),
        arrowprops={"arrowstyle": "-|>", "color": figkit.OURS, "lw": 2.0},
        zorder=6,
    )

    # Turn angle arc delta between v and v'
    arc_d = np.linspace(theta0, theta1, 45)
    ax.plot(0.46 * np.cos(arc_d), 0.46 * np.sin(arc_d), color=figkit.OURS, lw=1.2, zorder=4)
    mid_th = 0.5 * (theta0 + theta1)
    ax.text(
        0.57 * math.cos(mid_th),
        0.57 * math.sin(mid_th),
        r"$\delta$",
        color=figkit.OURS,
        fontsize=figkit.SMALL - 0.3,
        ha="center",
        va="center",
    )

    # Clean non-overlapping annotations
    ax.text(0.55, 0.08, r"$v$", fontsize=figkit.SMALL, color=figkit.INK, ha="center")
    ax.text(
        v0[0] + 0.06,
        v0[1] + 0.44,
        r"$h g$",
        fontsize=figkit.SMALL - 0.3,
        color=figkit.GREY,
        ha="left",
        va="center",
    )
    ax.text(
        v_hmc[0] + 0.08,
        v_hmc[1] + 0.10,
        "HMC: $v + hg$\n(length grows)",
        fontsize=figkit.SMALL - 0.9,
        color=figkit.RIVAL,
        ha="center",
        va="bottom",
    )
    ax.annotate(
        "removed by\n" r"$I - vv^\top/D$",
        (v0[0] + 0.65 * hg_rad[0], v0[1] + 0.65 * hg_rad[1]),
        xytext=(1.44, -0.02),
        fontsize=figkit.SMALL - 1.1,
        color=figkit.GREY,
        ha="center",
        va="top",
        arrowprops={"arrowstyle": "->", "color": figkit.GREY, "lw": 0.75},
    )
    ax.annotate(
        "ray tracer:\n" r"$v' = \mathcal{K}_h(v; g)$",
        (0.76 * v1[0], 0.76 * v1[1]),
        xytext=(-1.50, 0.92),
        fontsize=figkit.SMALL - 0.9,
        color=figkit.OURS,
        ha="left",
        va="center",
        arrowprops={"arrowstyle": "->", "color": figkit.OURS, "lw": 0.8},
    )
    ax.text(
        -0.72,
        -0.96,
        r"$|v| = \sqrt{D}$",
        fontsize=figkit.SMALL - 0.5,
        color=figkit.INK,
        ha="center",
        va="top",
    )
    figkit.tag(ax, "SCHEMATIC")


def draw_bunching(ax: axes.Axes) -> None:
    """Draw panel (b): 24 unit directions before/after K_h + D=3 density ribbon."""
    ax.set_xlim(-1.72, 1.72)
    ax.set_ylim(-1.26, 1.72)
    ax.set_aspect("equal")
    figkit.bare(ax)

    delta = 0.65
    dim = 3

    # Base circle |v| = sqrt(D)
    ax.add_patch(
        patches.Circle((0, 0), 1.0, fill=False, edgecolor=figkit.INK, lw=1.0, zorder=3)
    )

    # Solid-angle post-turn density ribbon on a D = 3 slice:
    # Pushforward density at angle phi' is proportional to z_h(u)^{D-1}
    # = (cosh(delta) - sin(phi') sinh(delta))^{-(D-1)}.
    phi_dense = np.linspace(0.0, 2.0 * math.pi, 360)
    inv_zh = np.cosh(delta) - np.sin(phi_dense) * np.sinh(delta)
    density = inv_zh ** (-(dim - 1))
    # Scale thickness smoothly inside the circle so the north-pole bunching is unmistakable
    ribbon_thick = 0.055 + 0.25 * (density / density.max())
    r_inner = 1.0 - ribbon_thick
    rx = np.concatenate([np.cos(phi_dense), (r_inner * np.cos(phi_dense))[::-1]])
    ry = np.concatenate([np.sin(phi_dense), (r_inner * np.sin(phi_dense))[::-1]])
    ax.fill(rx, ry, color=figkit.OURS, alpha=0.22, lw=0, zorder=1)
    ax.plot(
        r_inner * np.cos(phi_dense),
        r_inner * np.sin(phi_dense),
        color=figkit.OURS,
        lw=1.0,
        alpha=0.85,
        zorder=2,
    )

    # 24 equally spaced unit directions before (gray outside) and after (blue inside)
    n_dirs = 24
    theta_before = np.linspace(0.0, 2.0 * math.pi, n_dirs, endpoint=False)
    theta_after, _ = exact_turn_angle(theta_before, delta)

    for tb, ta in zip(theta_before, theta_after, strict=True):
        # Gray tick outside the circle (before)
        ax.plot(
            [1.03 * math.cos(tb), 1.13 * math.cos(tb)],
            [1.03 * math.sin(tb), 1.13 * math.sin(tb)],
            color=figkit.GREY,
            lw=1.0,
            zorder=4,
        )
        # Blue tick inside the circle (after)
        ax.plot(
            [0.91 * math.cos(ta), 0.995 * math.cos(ta)],
            [0.91 * math.sin(ta), 0.995 * math.sin(ta)],
            color=figkit.OURS,
            lw=1.25,
            zorder=5,
        )
        # Thin connector showing angular displacement along the circle
        # Use shortest angular path between tb and ta
        diff = (ta - tb + math.pi) % (2.0 * math.pi) - math.pi
        if abs(diff) > 0.02:
            arc_t = np.linspace(tb, tb + diff, 12)
            r_conn = np.linspace(1.03, 0.995, 12)
            ax.plot(
                r_conn * np.cos(arc_t),
                r_conn * np.sin(arc_t),
                color=figkit.LIGHT,
                lw=0.65,
                zorder=2,
            )

    # Score direction arrow e = g / |g| at north pole
    ax.annotate(
        "",
        (0.0, 1.48),
        (0.0, 1.16),
        arrowprops={"arrowstyle": "-|>", "color": figkit.INK, "lw": 1.3},
        zorder=6,
    )
    ax.text(
        0.09,
        1.42,
        r"$e = g / |g|$",
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 0.3,
        color=figkit.INK,
    )

    # Clear, non-overlapping annotations
    ax.annotate(
        "before\n(uniform)",
        (1.13 * math.cos(math.radians(-30)), 1.13 * math.sin(math.radians(-30))),
        xytext=(1.12, -0.96),
        fontsize=figkit.SMALL - 1.0,
        color=figkit.GREY,
        ha="center",
        va="top",
        arrowprops={"arrowstyle": "->", "color": figkit.GREY, "lw": 0.75},
    )
    ax.annotate(
        r"after $\mathcal{K}_h$",
        (0.93 * math.cos(math.radians(45)), 0.93 * math.sin(math.radians(45))),
        xytext=(1.22, 0.98),
        fontsize=figkit.SMALL - 0.9,
        color=figkit.OURS,
        ha="center",
        va="bottom",
        arrowprops={"arrowstyle": "->", "color": figkit.OURS, "lw": 0.8},
    )
    ax.annotate(
        "phase-space\nvolume " r"$\times z_h^{-(D-1)}$",
        (0.0, 0.84),
        xytext=(-1.66, 1.16),
        fontsize=figkit.SMALL - 1.0,
        color=figkit.OURS,
        ha="left",
        va="center",
        arrowprops={"arrowstyle": "->", "color": figkit.OURS, "lw": 0.8},
    )
    ax.text(
        0.0,
        -0.12,
        "rays bunch\ntoward $e$",
        fontsize=figkit.SMALL - 0.9,
        color=figkit.OURS,
        ha="center",
        va="center",
    )
    figkit.tag(ax, r"SCHEMATIC ($D=3$)")


def main() -> None:
    """Draw the 2-panel schematic at JMLR width (6.0 in) and save PDF + PNG."""
    figkit.use("jmlr")
    fig, (left, right) = figkit.subplots(
        1, 2, height=2.55, gridspec_kw={"width_ratios": [1.05, 1.0]}
    )
    draw_responses(left)
    draw_bunching(right)
    figkit.panel(left, "a", "one push, two responses")
    figkit.panel(right, "b", "directions bunch toward the score")
    figkit.save(fig, ROOT / "figures" / "ray_geometry")


if __name__ == "__main__":
    main()
