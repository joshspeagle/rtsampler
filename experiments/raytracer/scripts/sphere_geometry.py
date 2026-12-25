"""Schematic D: velocity-sphere geometry and orthogonal subspace collapse.

Panel (a) illustrates the constant-speed sphere |v| = sqrt(D), the orthogonal
projection (I - vv^T/D)g onto the tangent space v^perp, the hyperbolic velocity
turn K_h(v; g), and the angular volume compression factor z_h^{-(D-1)} as
directions focus toward e = g / |g|.
Panel (b) illustrates the orthogonal decomposition R^D = S (+) S^perp under
anisotropic or rank-deficient gradient noise: noise kicks heat S while
velocity normalization drains energy from S^perp, causing trajectories to
collapse onto S. Writes figures/sphere_geometry.pdf and .png.
"""

from __future__ import annotations

import math
import pathlib

import figkit
from matplotlib import axes
from matplotlib import patches
import numpy as np

ROOT = pathlib.Path(__file__).resolve().parent.parent


def draw_sphere(ax: axes.Axes) -> None:
    """Draw panel (a): tangent projection and hyperbolic volume focusing."""
    ax.set_xlim(-1.45, 1.55)
    ax.set_ylim(-1.25, 1.55)
    ax.set_aspect("equal")
    figkit.bare(ax)

    # Sphere |v| = sqrt(D) drawn as unit circle
    ax.add_patch(
        patches.Circle(
            (0, 0), 1.0, fill=False, edgecolor=figkit.INK, lw=1.1, zorder=2
        )
    )
    ax.plot(0, 0, "o", color=figkit.INK, ms=2.5, zorder=5)

    # Force direction e = (0, 1) straight up; initial velocity v at theta_0 = 28 deg
    theta0 = math.radians(28.0)
    delta = 0.58  # hyperbolic turn parameter
    # Exact hyperbolic turn toward e = (0, 1): u_y = sin(theta)
    uy0 = math.sin(theta0)
    zh = math.cosh(delta) + uy0 * math.sinh(delta)
    uy1 = (uy0 * math.cosh(delta) + math.sinh(delta)) / zh
    theta1 = math.asin(uy1)

    v0 = np.array([math.cos(theta0), math.sin(theta0)])
    v1 = np.array([math.cos(theta1), math.sin(theta1)])

    # Shaded angular cone around v0 -> compressed cone around v1
    half_cone = 0.14
    t_in = np.linspace(theta0 - half_cone, theta0 + half_cone, 40)
    # Transform cone edges through exact hyperbolic turn
    t_out_edges = []
    for th in (theta0 - half_cone, theta0 + half_cone):
        s = math.sin(th)
        z = math.cosh(delta) + s * math.sinh(delta)
        t_out_edges.append(math.asin((s * math.cosh(delta) + math.sinh(delta)) / z))
    t_out = np.linspace(t_out_edges[0], t_out_edges[1], 40)

    ax.fill(
        [0, *np.cos(t_in), 0],
        [0, *np.sin(t_in), 0],
        color=figkit.LIGHT,
        alpha=0.55,
        lw=0,
        zorder=1,
    )
    ax.fill(
        [0, *np.cos(t_out), 0],
        [0, *np.sin(t_out), 0],
        color=figkit.OURS,
        alpha=0.18,
        lw=0,
        zorder=1,
    )

    # Tangent line v^perp at v0
    tang = np.array([-math.sin(theta0), math.cos(theta0)])
    p_lo = v0 - 0.55 * tang
    p_hi = v0 + 0.85 * tang
    ax.plot(
        [p_lo[0], p_hi[0]],
        [p_lo[1], p_hi[1]],
        color=figkit.GREY,
        lw=0.9,
        ls="--",
        zorder=2,
    )

    # Force vector g pointing straight up from v0, plus tangential projection
    g_vec = np.array([0.0, 0.72])
    g_tan = (g_vec @ tang) * tang
    ax.annotate(
        "",
        v0 + g_vec,
        v0,
        arrowprops={"arrowstyle": "-|>", "color": figkit.GREY, "lw": 1.1},
        zorder=4,
    )
    ax.plot(
        [v0[0] + g_vec[0], v0[0] + g_tan[0]],
        [v0[1] + g_vec[1], v0[1] + g_tan[1]],
        color=figkit.GREY,
        lw=0.7,
        ls=":",
        zorder=3,
    )
    ax.annotate(
        "",
        v0 + g_tan,
        v0,
        arrowprops={"arrowstyle": "-|>", "color": figkit.OURS, "lw": 1.6},
        zorder=5,
    )

    # Velocity vectors v and v'
    ax.annotate(
        "",
        v0,
        (0, 0),
        arrowprops={"arrowstyle": "-|>", "color": figkit.INK, "lw": 1.4},
        zorder=5,
    )
    ax.annotate(
        "",
        v1,
        (0, 0),
        arrowprops={"arrowstyle": "-|>", "color": figkit.OURS, "lw": 1.7},
        zorder=5,
    )

    # Direction e = g / |g| at north pole
    ax.annotate(
        "",
        (0.0, 1.32),
        (0.0, 1.0),
        arrowprops={"arrowstyle": "-|>", "color": figkit.INK, "lw": 1.1},
        zorder=4,
    )
    ax.text(
        -0.06, 1.34, r"$e = g / |g|$", ha="right", va="center", fontsize=figkit.SMALL
    )

    # Curved arc along sphere from v0 to v1
    arc = np.linspace(theta0, theta1, 50)
    ax.plot(
        1.04 * np.cos(arc),
        1.04 * np.sin(arc),
        color=figkit.OURS,
        lw=1.4,
        zorder=4,
    )

    # Labels
    ax.text(0.55, 0.14, r"$v$", fontsize=figkit.SMALL, color=figkit.INK)
    ax.annotate(
        r"$v' = \mathcal{K}_h(v; g)$",
        (0.42 * math.cos(theta1), 0.42 * math.sin(theta1)),
        xytext=(-0.82, -0.32),
        fontsize=figkit.SMALL - 0.6,
        color=figkit.OURS,
        arrowprops={"arrowstyle": "->", "color": figkit.OURS, "lw": 0.7},
    )
    ax.text(
        v0[0] + 0.08,
        v0[1] + 0.58,
        r"$g$",
        fontsize=figkit.SMALL,
        color=figkit.GREY,
    )
    ax.text(
        v0[0] + g_tan[0] + 0.05,
        v0[1] + g_tan[1] + 0.18,
        r"$(I - \frac{vv^\top}{D})g$",
        ha="center",
        va="bottom",
        fontsize=figkit.SMALL - 0.8,
        color=figkit.OURS,
    )
    ax.text(
        -0.95,
        -0.92,
        r"$|v| = \sqrt{D}$",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 0.4,
        color=figkit.INK,
    )
    ax.annotate(
        r"volume $\times z_h^{-(D-1)}$",
        (0.55 * math.cos(theta1), 0.55 * math.sin(theta1)),
        xytext=(-1.44, 0.88),
        fontsize=figkit.SMALL - 0.7,
        color=figkit.OURS,
        bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.85, "pad": 0.8},
        arrowprops={"arrowstyle": "->", "color": figkit.OURS, "lw": 0.8},
    )


def draw_collapse(ax: axes.Axes) -> None:
    """Draw panel (b): orthogonal decomposition S (+) S^perp and collapse."""
    ax.set_xlim(-1.55, 1.55)
    ax.set_ylim(-1.15, 1.45)
    ax.set_aspect("equal")
    figkit.bare(ax)

    # Perspective plane for noisy subspace S
    plane = np.array([[-1.35, -0.42], [0.75, -0.68], [1.38, 0.18], [-0.72, 0.44]])
    ax.add_patch(
        patches.Polygon(
            plane,
            closed=True,
            facecolor=figkit.OURS,
            alpha=0.11,
            edgecolor=figkit.OURS,
            lw=0.9,
            zorder=1,
        )
    )
    ax.text(
        0.92,
        -0.52,
        r"noisy subspace $\mathcal{S}$" "\n" r"($T_{\mathcal{S}} > 1$)",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 0.6,
        color=figkit.OURS,
    )

    # Vertical axis for noiseless subspace S^perp
    ax.annotate(
        "",
        (0.0, 1.32),
        (0.0, -0.10),
        arrowprops={"arrowstyle": "-|>", "color": figkit.RIVAL, "lw": 1.3},
        zorder=3,
    )
    ax.plot([0.0, 0.0], [-0.10, -0.78], color=figkit.RIVAL, lw=1.0, ls=":", zorder=2)
    ax.text(
        0.08,
        1.24,
        r"noiseless $\mathcal{S}^\perp$ ($T_{\mathcal{S}^\perp} \to 0$)",
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 0.5,
        color=figkit.RIVAL,
    )

    # Right-angle marker at origin
    ax.plot([0.0, 0.13, 0.13], [0.13, 0.11, -0.02], color=figkit.GREY, lw=0.7, zorder=2)

    # Decaying spiral collapsing from S^perp onto S
    t = np.linspace(0.0, 4.6 * math.pi, 320)
    z = 0.95 * np.exp(-0.22 * t)
    r = 0.25 + 0.55 * (1.0 - np.exp(-0.18 * t))
    # Isometric projection onto (x, y)
    px = r * np.cos(t) + 0.25 * r * np.sin(t)
    py = 0.28 * r * np.sin(t) - 0.10 * r * np.cos(t) + z - 0.10
    ax.plot(px, py, color=figkit.INK, lw=1.25, zorder=4)
    ax.plot(px[0], py[0], "o", color=figkit.RIVAL, ms=4.5, zorder=5)
    ax.plot(px[-1], py[-1], "o", color=figkit.OURS, ms=4.5, zorder=5)

    # Downward damping arrows along S^perp
    for x_off, y_hi, y_lo in ((-0.28, 0.92, 0.50), (-0.42, 0.52, 0.16)):
        ax.annotate(
            "",
            (x_off, y_lo),
            (x_off, y_hi),
            arrowprops={"arrowstyle": "-|>", "color": figkit.RIVAL, "lw": 1.1},
            zorder=5,
        )
    ax.text(
        -0.46,
        0.74,
        "renormalization\ndamps " r"$v_{\mathcal{S}^\perp}$",
        ha="right",
        va="center",
        fontsize=figkit.SMALL - 0.7,
        color=figkit.RIVAL,
    )

    # Noise kicks inside S
    base = np.array([0.48, -0.18])
    for dvec in ((0.32, 0.12), (-0.24, 0.16), (0.28, -0.15)):
        ax.annotate(
            "",
            base + np.array(dvec),
            base,
            arrowprops={"arrowstyle": "-|>", "color": figkit.OURS, "lw": 1.0},
            zorder=5,
        )
    ax.text(
        1.14,
        0.10,
        r"noise kicks $\in \mathcal{S}$",
        ha="center",
        va="bottom",
        fontsize=figkit.SMALL - 0.8,
        color=figkit.OURS,
    )
    ax.text(
        px[0] + 0.08,
        py[0] + 0.04,
        "start",
        ha="left",
        va="bottom",
        fontsize=figkit.SMALL - 0.6,
        color=figkit.INK,
    )


def main() -> None:
    """Draw the schematic at JRSS-B width (5.8 in) and save PDF + PNG."""
    figkit.use("jrssb")
    fig, (left, right) = figkit.subplots(1, 2, height=2.55)
    draw_sphere(left)
    draw_collapse(right)
    figkit.panel(left, "a", "tangent projection and volume focusing")
    figkit.panel(right, "b", r"anisotropic collapse on $\mathcal{S} \oplus \mathcal{S}^\perp$")
    figkit.save(fig, ROOT / "figures" / "sphere_geometry")


if __name__ == "__main__":
    main()
