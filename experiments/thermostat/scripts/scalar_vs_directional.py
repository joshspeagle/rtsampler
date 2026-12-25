"""Analytic 2D schematic (Paper 2, Section 2.2): scalar vs directional friction.

Illustrates Proposition `prop:one-friction` for pi = N(0, I_2) with anisotropic
batch noise Sigma / sigma_bar^2 = diag(2, 0) at matched noise-to-refresh ratio
h sigma_bar^2 / (2 gamma_r) = 1 (so scalar friction operates at theta = 1/2):

  (a) No friction (gamma = gamma_r): variances (3, 1); global T = 2.00,
      noise-aligned T_hat = 3.00.
  (b) Scalar friction (SGHMC / SGNHT at theta = 1/2): variances (3/2, 1/2),
      semi-axes sqrt(3/2) = 1.22 and sqrt(1/2) = 0.71 (1.7:1 aspect ratio);
      global T = 1.00 (fooled), noise-aligned T_hat = 1.50 (exposes error).
  (c) Directional friction (ours): variances (1, 1), matching the target unit
      circle; global T = 1.00, noise-aligned T_hat = 1.00.

Writes figures/scalar_vs_directional.pdf and figures/scalar_vs_directional.png.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
from matplotlib import patches
import numpy as np

import marks

ROOT = pathlib.Path(__file__).resolve().parent.parent


def draw_panel(
    ax: axes.Axes,
    variances: tuple[float, float],
    fill_color: str,
    edge_color: str,
    fill_alpha: float,
    annotation: str,
    *,
    show_axes_labels: bool = False,
    show_target_label: bool = False,
) -> None:
    """Draw one 2D stationary covariance ellipse against the unit circle."""
    v1, v2 = variances
    s1, s2 = float(np.sqrt(v1)), float(np.sqrt(v2))

    ax.set_xlim(-2.38, 2.38)
    ax.set_ylim(-1.68, 1.88)
    ax.set_aspect("equal")
    figkit.bare(ax)

    # Subtle coordinate crosshairs (clipped below annotation band)
    ax.plot([-2.28, 2.28], [0.0, 0.0], color=figkit.LIGHT, lw=0.7, zorder=0)
    ax.plot([0.0, 0.0], [-1.12, 1.15], color=figkit.LIGHT, lw=0.7, zorder=0)

    # Stationary velocity/position ellipse
    ax.add_patch(
        patches.Ellipse(
            (0.0, 0.0),
            2.0 * s1,
            2.0 * s2,
            facecolor=fill_color,
            edgecolor="none",
            alpha=fill_alpha,
            zorder=2,
        )
    )
    ax.add_patch(
        patches.Ellipse(
            (0.0, 0.0),
            2.0 * s1,
            2.0 * s2,
            facecolor="none",
            edgecolor=edge_color,
            lw=2.0,
            zorder=4,
        )
    )

    # Dashed target unit circle N(0, I_2)
    ax.add_patch(
        patches.Circle((0.0, 0.0), 1.0, fill=False, zorder=5, **marks.LAW)
    )

    # Noise direction double-arrow along axis 1
    ax.annotate(
        "",
        xy=(1.55, -1.30),
        xytext=(-1.55, -1.30),
        arrowprops={
            "arrowstyle": "<->",
            "color": figkit.SUBSPACE_NOISY,
            "lw": 1.6,
            "mutation_scale": 9.0,
        },
        zorder=6,
    )
    ax.text(
        0.0,
        -1.43,
        "noise along axis 1",
        ha="center",
        va="top",
        fontsize=figkit.SMALL - 1.4,
        color=figkit.DARK_GREY,
    )

    if show_axes_labels:
        ax.text(
            1.80,
            0.09,
            "axis 1",
            ha="left",
            va="bottom",
            fontsize=figkit.SMALL - 1.7,
            color=figkit.GREY,
        )
        ax.text(
            -0.08,
            1.08,
            "axis 2",
            ha="right",
            va="bottom",
            fontsize=figkit.SMALL - 1.7,
            color=figkit.GREY,
        )

    if show_target_label:
        ax.annotate(
            r"target $\mathcal{N}(0, I_2)$",
            (np.cos(np.deg2rad(35)), np.sin(np.deg2rad(35))),
            xytext=(1.42, 0.94),
            ha="center",
            va="bottom",
            fontsize=figkit.SMALL - 1.6,
            color=figkit.INK,
            arrowprops={
                "arrowstyle": "-",
                "color": figkit.INK,
                "lw": 0.7,
                "shrinkB": 2,
            },
            zorder=7,
        )

    ax.text(
        0.0,
        1.32,
        annotation,
        ha="center",
        va="bottom",
        fontsize=figkit.SMALL - 1.1,
        color=edge_color,
        zorder=7,
    )


def main() -> None:
    """Draw the 3-column analytic schematic and save PDF + PNG."""
    figkit.use("jmlr")
    height = 2.62
    fig, panels = figkit.subplots(
        1,
        3,
        height=height,
        constrained_layout=False,
        gridspec_kw={
            "left": 0.015,
            "right": 0.985,
            "bottom": 0.60 / height,
            "top": 1.0 - 0.28 / height,
            "wspace": 0.08,
        },
    )

    # Exact stationary variances for Sigma / bar_sigma^2 = diag(2, 0),
    # h * bar_sigma^2 / (2 * gamma_r) = 1 (so theta = 1/2 for scalar balance).
    specs = (
        (
            "a",
            "no friction",
            (3.0, 1.0),
            figkit.GREY,
            figkit.DARK_GREY,
            0.25,
            "axis 1 = 3, axis 2 = 1",
            (2.00, 3.00),
            (figkit.DARK_GREY, figkit.DARK_GREY),
        ),
        (
            "b",
            r"scalar friction ($\theta = 1/2$)",
            (1.5, 0.5),
            figkit.RIVAL,
            figkit.RIVAL,
            0.22,
            "avg = 1, axis 1 = 3/2, axis 2 = 1/2",
            (1.00, 1.50),
            (figkit.DARK_GREY, figkit.RIVAL),
        ),
        (
            "c",
            "directional friction (ours)",
            (1.0, 1.0),
            figkit.OURS,
            figkit.OURS,
            0.22,
            "axis 1 = 1, axis 2 = 1",
            (1.00, 1.00),
            (figkit.OURS, figkit.OURS),
        ),
    )

    for idx, (
        ax,
        (letter, title, variances, fc, ec, alpha, ann, temps, t_colors),
    ) in enumerate(zip(panels, specs, strict=True)):
        draw_panel(
            ax,
            variances,
            fc,
            ec,
            alpha,
            ann,
            show_axes_labels=(idx == 0),
            show_target_label=(idx == 2),
        )
        figkit.panel(ax, letter, title)

    figkit.tag(panels[0], "ANALYTIC", x=0.01, y=0.99, ha="left", va="top")

    # Aligned per-column readout cards underneath each panel
    inch = 1.0 / height
    y_bot = 0.05 * inch
    card_h = 0.48 * inch
    y_global = y_bot + 0.68 * card_h
    y_noisy = y_bot + 0.28 * card_h
    for ax, (_, _, _, _, ec, _, _, (t_glob, t_hat), (c_glob, c_hat)) in zip(
        panels, specs, strict=True
    ):
        box = ax.get_position()
        pad = 0.012
        fig.add_artist(
            patches.FancyBboxPatch(
                (box.x0 + pad, y_bot),
                box.width - 2 * pad,
                card_h,
                boxstyle="round,pad=0.004,rounding_size=0.012",
                facecolor="#F8F9FA",
                edgecolor=figkit.LIGHT,
                lw=0.75,
                transform=fig.transFigure,
                zorder=0,
            )
        )
        xl = box.x0 + pad + 0.018
        xr = box.x1 - pad - 0.018
        fig.text(
            xl,
            y_global,
            r"global $T$",
            ha="left",
            va="center",
            fontsize=figkit.SMALL - 0.9,
            color=figkit.DARK_GREY,
        )
        fig.text(
            xr,
            y_global,
            f"{t_glob:.2f}",
            ha="right",
            va="center",
            fontsize=figkit.SMALL - 0.5,
            color=c_glob,
            fontweight="bold" if c_glob == figkit.OURS else "normal",
        )
        fig.text(
            xl,
            y_noisy,
            r"noise-aligned $\hat{T}$",
            ha="left",
            va="center",
            fontsize=figkit.SMALL - 0.9,
            color=figkit.DARK_GREY,
        )
        fig.text(
            xr,
            y_noisy,
            f"{t_hat:.2f}",
            ha="right",
            va="center",
            fontsize=figkit.SMALL - 0.5,
            color=c_hat,
            fontweight="bold",
        )

    figkit.save(fig, ROOT / "figures" / "scalar_vs_directional")


if __name__ == "__main__":
    main()
