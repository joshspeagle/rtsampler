"""Paper 1 Section 6.1 & Supp S23: split `directions` figure and write macros.

Exports two standalone figures at JMLR width (6.0 in):
  - `figures/directions_temps.pdf` (§6.1): coordinate temperature versus noise
    share C, highlighting noiseless directions (C = 0, DARK_GREY #444444) vs
    noisy directions (C > 0, OURS blue #0072B2), filled = no refresh and
    open = partial refresh (gamma_r = gamma_n).
  - `figures/supp_directions_trace.pdf` (Supp S23): coordinate trace of one
    noisy coordinate (in S, OURS blue) and one noiseless coordinate (in S^perp,
    DARK_GREY #444444, never orange) under zero refresh.

Preserves all macros in `numbers/directions.tex` from stored `data/directions.npz`
and `data/collapse.npz`.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
from matplotlib.legend_handler import HandlerTuple
import numpy as np

import macros
import marks

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FIGURES = HERE.parent / "figures"
CHAIN, LAST_TIME = 0, 60.0


def draw_temperatures(ax: axes.Axes, data: np.lib.npyio.NpzFile) -> None:
    """Plot directional temperatures against noise share C."""
    shares = data["shares"]
    quiet_mask = np.isclose(shares, 0.0)
    noisy_mask = ~quiet_mask

    ax.axhline(1.0, color=figkit.LIGHT, linewidth=1.3, zorder=0)

    noisy_filled = {**marks.RAY, "color": figkit.OURS, "markersize": 5.2}
    noisy_open = marks.opened(noisy_filled)
    quiet_filled = {**marks.RAY, "color": figkit.SUBSPACE_QUIET, "markersize": 5.6}
    quiet_open = marks.opened(quiet_filled)

    for name, n_style, q_style in (
        ("none", noisy_filled, quiet_filled),
        ("partial", noisy_open, quiet_open),
    ):
        ax.plot(shares, data[f"{name}_law"], **marks.LAW)
        measured = data[name][: shares.size]
        ax.plot(shares[noisy_mask], measured[noisy_mask], linestyle="none", zorder=4, **n_style)
        ax.plot(shares[quiet_mask], measured[quiet_mask], linestyle="none", zorder=5, **q_style)

    # Clear direct annotations
    ax.text(
        3.85,
        4.35,
        r"no refresh ($\gamma_r = 0$, $T_i = C_i$)",
        va="center",
        ha="right",
        color=figkit.OURS,
        fontsize=figkit.SMALL - 0.5,
    )
    ax.text(
        4.95,
        1.78,
        r"with refresh ($\gamma_r = \gamma_n$, $T_i = \frac{1 + C_i}{2}$)",
        va="top",
        ha="right",
        color=figkit.OURS,
        fontsize=figkit.SMALL - 0.5,
    )
    ax.text(
        5.15,
        0.74,
        "global average ($T = 1$)",
        va="top",
        ha="right",
        color=figkit.GREY,
        fontsize=figkit.SMALL - 0.6,
    )
    ax.annotate(
        r"noiseless $\mathcal{S}^\perp$ ($C = 0$):" "\n" r"$T = 0$ (no refresh), $0.5$ (refresh)",
        (0.0, 0.68),
        xytext=(0.12, 2.75),
        fontsize=figkit.SMALL - 0.8,
        color=figkit.SUBSPACE_QUIET,
        ha="left",
        va="center",
        arrowprops={"arrowstyle": "->", "color": figkit.SUBSPACE_QUIET, "lw": 0.8},
    )

    # Compact frameless legend distinguishing filled vs open and noisy vs quiet
    (h_nf,) = ax.plot([], [], linestyle="none", **noisy_filled)
    (h_no,) = ax.plot([], [], linestyle="none", **noisy_open)
    (h_qf,) = ax.plot([], [], linestyle="none", **quiet_filled)
    (h_qo,) = ax.plot([], [], linestyle="none", **quiet_open)
    ax.legend(
        handles=[h_nf, h_no, (h_qf, h_qo)],
        labels=[
            r"noisy $\mathcal{S}$: no refresh",
            r"noisy $\mathcal{S}$: with refresh",
            r"noiseless $\mathcal{S}^\perp$: no / with refresh (filled/open)",
        ],
        handler_map={tuple: HandlerTuple(ndivide=None, pad=0.35)},
        loc="upper left",
        frameon=False,
        fontsize=figkit.SMALL - 1.0,
        handletextpad=0.30,
        borderpad=0.1,
        labelspacing=0.3,
    )

    ax.set_xlim(-0.30, 5.35)
    ax.set_ylim(-0.35, 5.45)
    ax.set_xticks(range(6))
    ax.set_yticks(range(6))
    ax.set_xlabel("Share of the Noise $C$")
    ax.set_ylabel("Directional Temperature $T$")


def draw_trace(ax: axes.Axes, data: np.lib.npyio.NpzFile) -> None:
    """Plot one noisy coordinate (blue) and one noiseless coordinate (dark gray)."""
    path = data["paths"][CHAIN]
    times = data["spacing"] * np.arange(1, len(path) + 1)
    shown = times <= LAST_TIME

    ax.axhspan(-1, 1, color=figkit.LIGHT, alpha=0.45, linewidth=0, zorder=0)
    # Place +-1 SD label in open upper-right gray band (t ~ 53)
    ax.text(
        53.2,
        0.52,
        r"$\pm 1$ SD",
        ha="center",
        va="center",
        fontsize=figkit.SMALL - 0.8,
        color=figkit.GREY,
    )

    for index, color, width, label, height, zord in (
        (0, figkit.OURS, 1.35, "noisy coordinate\n" r"(in $\mathcal{S}$)", 2.25, 3),
        (
            int(data["noisy"]),
            figkit.SUBSPACE_QUIET,
            2.1,
            "noiseless coordinate\n" r"(in $\mathcal{S}^\perp$, freezes)",
            0.0,
            4,
        ),
    ):
        line = path[shown, index]
        ax.plot(times[shown], line, color=color, linewidth=width, zorder=zord)
        ax.text(
            LAST_TIME + 1.2,
            height,
            label,
            va="center",
            ha="left",
            color=color,
            fontsize=figkit.SMALL - 0.6,
        )

    ax.set_xlim(0.0, LAST_TIME)
    ax.set_ylim(-4.35, 4.35)
    ax.set_xticks([0, 10, 20, 30, 40, 50, 60])
    ax.set_xlabel("Integration Time $t = nh$")
    ax.set_ylabel("Coordinate")


def main() -> None:
    """Draw both standalone figures at JMLR width (6.0 in) and write macros."""
    figkit.use("jmlr")
    with (
        np.load(DATA / "directions.npz") as data,
        np.load(DATA / "collapse.npz") as frozen,
    ):
        fig_a, ax_a = figkit.subplots(1, 1, height=2.55)
        draw_temperatures(ax_a, data)
        figkit.save(fig_a, FIGURES / "directions_temps")

        fig_b, ax_b = figkit.subplots(
            1,
            1,
            height=2.30,
            constrained_layout=False,
            gridspec_kw={"left": 0.10, "right": 0.77, "top": 0.94, "bottom": 0.21},
        )
        draw_trace(ax_b, frozen)
        figkit.save(fig_b, FIGURES / "supp_directions_trace")

        hot = {
            "HotNone": macros.uncertain(data["none"][7], data["none_error"][7]),
            "HotPartial": macros.uncertain(
                data["partial"][7], data["partial_error"][7]
            ),
            "ColdPartial": macros.uncertain(
                data["partial"][0], data["partial_error"][0]
            ),
            "MeanNone": macros.uncertain(
                data["none"][8], data["none_error"][8]
            ),
            "MeanPartial": macros.uncertain(
                data["partial"][8], data["partial_error"][8]
            ),
            "CollapseChains": f"{len(frozen['last_motion'])}",
            "CollapseVariance": macros.uncertain(
                float(frozen["variance"]), float(frozen["variance_error"])
            ),
            "CollapseMedianTime": f"{np.median(frozen['last_motion']):.0f}",
            "CollapseLongestTime": macros.at_most(frozen["last_motion"].max()),
        }
    needed = (5 - 1) / 0.01 - 1
    macros.write("directions", {**hot, "RefreshNeeded": f"{needed:.0f}"})


if __name__ == "__main__":
    main()
