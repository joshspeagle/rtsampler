"""Cost of a draw against N and condition number kappa (Paper 2, Section 6.2).

Reads exact costs and simulations stored in `data/scaling_*.npz`.
Fixes `1/s_max` -> `1/sigma_max` in panel (a), adds direct curve-end labels in
both panels, adds slope triangles (kappa^{2/3}, kappa^{3/5}, kappa^{1/2}) in
panel (b), and draws the predicted plateau edge kappa ~ N / (40 B) ~ 156 as a
labeled vertical dotted tick in panel (b) (absorbing the tested boundary from
the retired `regime_map.pdf`).

Writes figures/scaling.pdf, figures/scaling.png, and numbers/scaling.tex.
"""

from __future__ import annotations

import math
import pathlib
from typing import Any, NamedTuple

import figkit
from matplotlib import transforms
import numpy as np
import numpy.typing as npt

import limits
import marks

HERE = pathlib.Path(__file__).resolve().parents[1]
Array = npt.NDArray[np.float64]
CONDITION, N_DATA = 30.0, 100_000.0
BATCH_SIZE = 16.0


class Look(NamedTuple):
    """Per-sampler curve styling and right-edge label offset."""

    label: str
    width: float
    shift: float
    dodge: float


LOOKS = {
    "nuts": Look("NUTS", 1.4, -1.5, 0.0),
    "undamped": Look("undamped", 1.4, 4.5, -3.0),
    "ubu": Look("SMS-UBU", 1.8, -1.5, 3.0),
    "ours": Look("ours", 2.2, 0.0, 0.0),
}
PLACES = {
    "SmallData": ("size", 1_008.0),
    "LargeData": ("size", 1e6),
    "KappaOne": ("condition", 1.0),
    "KappaHundred": ("condition", 100.0),
    "KappaThousand": ("condition", 1_000.0),
}


class Curve(NamedTuple):
    """Prices of one sampler in one panel, arrays of the same shape."""

    x: Array
    price: Array
    error: Array


def load_points(name: str, panel: str) -> Curve:
    """Load the simulated prices of a sampler."""
    rows = []
    for path in (HERE / "data").glob(f"scaling_{name}_*.npz"):
        n_data, condition = map(float, path.stem.split("_")[2:])
        x, other = n_data, condition
        if panel == "condition":
            x, other = condition, n_data
        if other != (CONDITION if panel == "size" else N_DATA):
            continue
        with np.load(path) as run:
            if name == "nuts":
                price, error = run["price"], run["price_error"]
            else:
                worst = run["prices"].argmax()
                price = run["sim_prices"].flat[worst]
                error = run["sim_price_errors"].flat[worst]
        rows.append((x, float(price), float(error)))
    return Curve(*np.array(sorted(rows)).T)


def load_line(name: str, panel: str) -> Curve:
    """Load exact prices of a sampler, or simulated ones for NUTS."""
    if name == "nuts":
        return load_points(name, panel)
    with np.load(HERE / "data" / "scaling_lines.npz") as run:
        x = run["sizes" if panel == "size" else "conditions"].astype(float)
        price = run[f"{panel}_{name}_prices"].max((1, 2))
    return Curve(x, price, np.zeros(len(x)))


def with_error(value: float, error: float) -> str:
    """Write a value with the uncertainty of its last digit, as 1.007(4)."""
    digits = -math.floor(math.log10(error))
    if round(error * 10**digits) == 10:
        digits -= 1
    if digits < 0:
        raise ValueError(f"the error has more than one digit: {error=}")
    return f"{value:.{digits}f}({error * 10**digits:.0f})"


def write(value: float, error: float) -> str:
    """Write an exact number with three digits and others with their error."""
    if error > 0:
        return with_error(value, error)
    return f"{value:#.3g}".rstrip(".")


def fit_exponent(curve: Curve) -> tuple[float, float]:
    """Fit price = c x^p to points with x >= 10."""
    used = curve.x > 9.9
    x, y = np.log(curve.x[used]), np.log(curve.price[used])
    (exponent, _), covariance = np.polyfit(x, y, 1, cov=True)
    return exponent, np.sqrt(covariance[0, 0])


def find_equal(ours: Curve, rival: Curve) -> float:
    """Return the number of data from which on our sampler is cheaper."""
    gap = np.log(rival.price / ours.price)
    last = np.flatnonzero(gap <= 0)[-1]
    pair = slice(last, last + 2)
    return float(np.exp(np.interp(0.0, gap[pair], np.log(ours.x[pair]))))


def make_macros(lines: dict[tuple[str, str], Curve]) -> dict[str, str]:
    """Collect the numbers for the text."""
    macros = {}
    for place, (panel, x) in PLACES.items():
        found = {}
        for name in LOOKS:
            curve = lines[name, panel]
            index = np.flatnonzero(np.isclose(curve.x, x))[0]
            found[name] = curve.price[index], curve.error[index]
            macros[f"{name.title()}{place}"] = write(*found[name])
        for name in ("nuts", "undamped", "ubu"):
            ratio, error = np.array(found[name]) / found["ours"][0]
            macros[f"{name.title()}Ratio{place}"] = write(ratio, error)
    for name in ("nuts", "undamped", "ubu"):
        exponent, error = fit_exponent(lines[name, "condition"])
        text = f"{exponent:.2f}"
        if name == "nuts":
            text = with_error(exponent, error)
        macros[f"{name.title()}Exponent"] = text
    equal = find_equal(lines["ours", "size"], lines["ubu", "size"])
    macros["EqualData"] = f"{round(equal, -1):.0f}"
    stored = np.load(HERE / "data" / "scaling_lines.npz")
    errors = [
        np.abs(stored[f"{panel}_ours_variances"] - 1).max()
        for panel in ("size", "condition")
    ]
    macros["OursError"] = limits.at_most(100 * max(errors), 1)
    few = np.load(HERE / "data" / "scaling_friction.npz")
    for name in ("default", "widest"):
        largest = few[f"{name}_ours_prices"].max((1, 2))
        macros[f"{name.title()}Fewest"] = f"{largest[0]:.1f}"
        macros[f"{name.title()}Few"] = f"{largest[1]:.1f}"
    return macros


def slope_triangle(
    ax: Any,
    x0: float,
    y0: float,
    ratio: float,
    exponent: float,
    label: str,
    color: str,
    *,
    above: bool = False,
) -> None:
    """Draw a compact log-log slope triangle with fractional exponent label."""
    x1 = x0 * ratio
    y1 = y0 * (ratio**exponent)
    if above:
        ax.plot([x0, x0, x1, x0], [y0, y1, y1, y0], color=color, lw=0.75, zorder=3)
        ax.text(
            x0 * 0.88,
            (y0 * y1) ** 0.5,
            label,
            ha="right",
            va="center",
            fontsize=figkit.SMALL - 1.5,
            color=color,
        )
    else:
        ax.plot([x0, x1, x1, x0], [y0, y0, y1, y0], color=color, lw=0.75, zorder=3)
        ax.text(
            x1 * 1.12,
            (y0 * y1) ** 0.5,
            label,
            ha="left",
            va="center",
            fontsize=figkit.SMALL - 1.5,
            color=color,
        )


def draw(lines: dict[tuple[str, str], Curve]) -> None:
    """Draw both panels and save the figure."""
    figkit.use("jmlr")
    panels: Any
    fig, panels = figkit.subplots(
        1, 2, height=2.68, sharey=True, gridspec_kw={"wspace": 0.08}
    )
    few = np.load(HERE / "data" / "scaling_friction.npz")
    widest_x = few["sizes"].astype(float)
    widest_y = few["widest_ours_prices"].max((1, 2))

    for ax, panel in zip(panels, ("size", "condition"), strict=True):
        for name, look in LOOKS.items():
            line, points = lines[name, panel], load_points(name, panel)
            ax.plot(
                line.x,
                line.price,
                lw=look.width,
                zorder=5 if name == "ours" else 3,
                **marks.line(name),
            )
            move = transforms.ScaledTranslation(
                look.dodge / 72, 0, fig.dpi_scale_trans
            )
            ax.errorbar(
                points.x,
                points.price,
                yerr=points.error,
                elinewidth=1.0,
                transform=ax.transData + move,
                zorder=6 if name == "ours" else 4,
                **marks.points(name, 4.8 if name == "ours" else 4.0),
            )

        if panel == "size":
            in_range = widest_x >= lines["ours", "size"].x.min() * 0.95
            ax.plot(
                widest_x[in_range],
                widest_y[in_range],
                color=figkit.OURS,
                linestyle="--",
                lw=1.3,
                marker="^",
                ms=3.8,
                markerfacecolor="white",
                markeredgewidth=1.0,
                zorder=4,
            )
            # Fixed notation: 1/\sigma_{\max} (was 1/s_{\max})
            ax.annotate(
                r"ours ($\gamma_r = 1/\sigma_{\max}$)",
                (widest_x[in_range][1], widest_y[in_range][1]),
                xytext=(-14, -36),
                textcoords="offset points",
                ha="left",
                va="top",
                fontsize=figkit.SMALL - 1.0,
                color=figkit.OURS,
                arrowprops={
                    "arrowstyle": "-",
                    "color": figkit.OURS,
                    "lw": 0.7,
                    "shrinkB": 3,
                },
            )
            # Direct curve labels in panel (a) (kept cleanly clear of NUTS line/markers)
            for name, x_lbl, dy, va in (
                ("undamped", 3.2e5, 1.5, "bottom"),
                ("nuts", 3.5e4, 6, "bottom"),
                ("ubu", 1.2e5, -7, "top"),
                ("ours", 3.2e5, 6, "bottom"),
            ):
                curve = lines[name, "size"]
                yv = float(np.interp(x_lbl, curve.x, curve.price))
                ax.annotate(
                    LOOKS[name].label,
                    (x_lbl, yv),
                    xytext=(0, dy),
                    textcoords="offset points",
                    ha="center",
                    va=va,
                    fontsize=figkit.SMALL - (1.1 if name == "undamped" else 0.9),
                    color=marks.LOOKS[name]["color"],
                    fontweight="bold" if name == "ours" else "normal",
                )

        if panel == "condition":
            # Predicted plateau edge kappa ~ N / (40 B) ~ 156 (from retired regime_map)
            kappa_edge = N_DATA / (40.0 * BATCH_SIZE)
            ax.axvline(
                kappa_edge,
                color=figkit.OURS,
                ls=":",
                lw=1.1,
                zorder=2,
            )
            ax.text(
                kappa_edge * 0.86,
                0.53,
                rf"$\kappa \approx N/(40B) \approx {kappa_edge:.0f}$",
                ha="right",
                va="bottom",
                fontsize=figkit.SMALL - 1.3,
                color=figkit.OURS,
            )
            # Slope triangles for kappa^{2/3}, kappa^{3/5}, kappa^{1/2} (non-overlapping)
            slope_triangle(
                ax,
                2.2,
                3.6,
                2.7,
                2.0 / 3.0,
                r"$\kappa^{2/3}$",
                figkit.EPOCH,
                above=True,
            )
            slope_triangle(
                ax,
                20.0,
                4.8,
                3.0,
                3.0 / 5.0,
                r"$\kappa^{3/5}$",
                figkit.EPOCH,
                above=False,
            )
            slope_triangle(
                ax,
                26.0,
                42.0,
                3.0,
                0.5,
                r"$\kappa^{1/2}$",
                figkit.INK,
                above=True,
            )
            # Direct labels anchored directly at each curve end inside expanded xlim
            for name, dy in (
                ("undamped", 6),
                ("nuts", -2),
                ("ubu", -7),
                ("ours", 0),
            ):
                curve = lines[name, "condition"]
                ax.annotate(
                    LOOKS[name].label,
                    (curve.x[-1], curve.price[-1]),
                    xytext=(5, dy),
                    textcoords="offset points",
                    ha="left",
                    va="center",
                    fontsize=figkit.SMALL - 0.8,
                    color=marks.LOOKS[name]["color"],
                    fontweight="bold" if name == "ours" else "normal",
                )
        ax.set_xscale("log")

    panels[0].set_yscale("log")
    panels[0].set_ylim(0.50, 310)
    panels[1].set_xlim(0.75, 9200)
    panels[1].set_xticks([1, 10, 100, 1000])
    figkit.plain_ticks(panels[0].yaxis)
    figkit.plain_ticks(panels[1].xaxis)
    panels[0].minorticks_off()
    panels[1].minorticks_off()
    figkit.panel(panels[0], "a", rf"condition number $\kappa = {CONDITION:g}$")
    figkit.panel(panels[1], "b", r"$N = 10^5$ observations")
    panels[0].set_xlabel("Number of Observations $N$")
    panels[1].set_xlabel(r"Condition Number $\kappa$")
    panels[0].set_ylabel("Passes per Effective Sample")
    figkit.save(fig, HERE / "figures" / "scaling")


def main() -> None:
    """Draw the figure and write the macros."""
    lines = {}
    for name in LOOKS:
        for panel in ("size", "condition"):
            lines[name, panel] = load_line(name, panel)
    draw(lines)
    text = "% Written by scripts/scaling.py.\n"
    for name, value in make_macros(lines).items():
        text += rf"\newcommand{{\Scaling{name}}}{{{value}}}" + "\n"
    path = HERE / "numbers" / "scaling.tex"
    path.write_text(text, encoding="utf-8")
    print(text)


if __name__ == "__main__":
    main()
