"""Figure 1 (Paper 2): the average variance is right and the directions are wrong.

One dot per principal direction of the Amazon Access posterior.
Horizontal: variance of the batch noise along the direction over its average.
Vertical: sampled over true posterior variance. (a) A scalar thermostat (SGNHT).
(b) Our directional friction at the same step, batches, and budget.
Reads data/bands_amazon_B16_s1.npz and writes figures/average.pdf and
numbers/access.tex.
"""

from __future__ import annotations

import pathlib
import sys

import figkit
from matplotlib import axes
import numpy as np
import plotstyle

import limits
import marks
import problems

ROOT = pathlib.Path(__file__).resolve().parent.parent
BAND = (0.716, 1.267)


def average_share(run: dict[str, np.ndarray], noise: np.ndarray) -> float:
    """Return the share of the heat that the batches supply under one friction.

    The friction is the one that balances the average heat. The rest of the heat
    comes from the refresh.

    Args:
        run: The stored run, for its step and its refresh friction.
        noise: Variance of the batch noise in every direction, shape (D,).
    """
    heat = float(run["step_size"]) * float(noise.mean()) / 2
    return heat / (heat + float(run["friction"]))


def draw_panel(
    ax: axes.Axes, sampler: str, noise: np.ndarray, ratio: np.ndarray
) -> None:
    """Draw one dot per direction, and write the average of the ratios.

    Args:
        ax: The panel.
        sampler: Key of `marks.LOOKS`.
        noise: Noise over its average, shape (D,).
        ratio: Sampled over true variances, shape (D,).
    """
    ax.axhspan(*BAND, color=figkit.LIGHT, alpha=0.6, lw=0, zorder=0)
    ax.axhline(1.0, zorder=1, **marks.LAW)
    color = marks.LOOKS[sampler]["color"]
    ax.plot(noise, ratio, "o", ms=2.8, mew=0, alpha=0.5, color=color)
    ax.text(
        0.04,
        0.94,
        f"average {ratio.mean():.2f}",
        transform=ax.transAxes,
        va="top",
        fontsize=figkit.SMALL,
    )
    ax.set_xlabel("Noise over Average Noise")
    inside = np.mean((ratio > BAND[0]) & (ratio < BAND[1]))
    print(
        f"{sampler}: range {ratio.min():.3f} to {ratio.max():.3f}, inside "
        f"the band {inside:.3f}, average {ratio.mean():.3f}"
    )


def main() -> None:
    """Draw the figure and write the macros of its numbers."""
    name = sys.argv[1] if len(sys.argv) > 1 else "amazon"
    with np.load(ROOT / "data" / f"bands_{name}_B16_s1.npz") as stored:
        run = dict(stored)
    problem = problems.ALL[name]()
    variances = 1 / (np.asarray(problem.whitener()) ** 2).sum(1)
    # The cost of the data is variance times noise of one datum over N.
    noise = run["data_passes"] * run["n_data"] / variances / run["batch_size"]
    relative = noise / noise.mean()

    plotstyle.use_style(journal="jmlr")
    plotstyle.verify_style()
    fig, panels = figkit.subplots(
        1, 2, 2.6, sharex=True, sharey=True, gridspec_kw={"wspace": 0.04}
    )
    draw_panel(panels[0], "sgnht", relative, run["sgnht_ratio"])
    draw_panel(panels[1], "ours", relative, run["ours_ratio"])
    first = panels[0]
    first.set_xscale("log")
    first.set_yscale("log")
    first.set_xlim(relative.min() / 2, relative.max() * 2)
    first.set_ylim(0.4, 20)
    first.set_yticks([0.5, 1, 2, 5, 10, 20])
    first.set_ylabel("Sampled over True Variance")
    for ax in panels:
        ax.minorticks_off()
        ax.set_xticks(
            [1e-5, 1e-3, 0.1, 10], [r"$10^{-5}$", r"$10^{-3}$", "0.1", "10"]
        )
        figkit.plain_ticks(ax.yaxis)
    panels[1].text(
        0.96,
        0.06,
        r"shaded: $\pm 27\%$ target band",
        transform=panels[1].transAxes,
        ha="right",
        va="bottom",
        fontsize=figkit.SMALL,
        color=figkit.GREY,
    )
    figkit.panel(panels[0], "a", "one friction (SGNHT)")
    figkit.panel(panels[1], "b", "directional friction (ours)")
    figkit.save(fig, ROOT / "figures" / "average")

    rival, ours = run["sgnht_ratio"], run["ours_ratio"]
    macros = {
        "Dim": f"{int(run['dim']):,}",
        "Data": f"{int(run['n_data']):,}",
        "Share": f"{average_share(run, noise):.2f}",
        "RivalLow": f"{rival.min():.2f}",
        "RivalHigh": f"{rival.max():.1f}",
        "RivalMean": f"{rival.mean():.2f}",
        "Low": limits.at_least(ours.min(), 2),
        "High": limits.at_most(ours.max(), 2),
        "Mean": f"{ours.mean():.2f}",
    }
    text = ["% Written by scripts/average_figure.py. Do not edit."]
    text += [f"\\newcommand{{\\Access{k}}}{{{v}}}" for k, v in macros.items()]
    if name == "amazon":
        (ROOT / "numbers" / "access.tex").write_text("\n".join(text) + "\n")


if __name__ == "__main__":
    main()
