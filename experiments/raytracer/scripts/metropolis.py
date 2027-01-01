"""Paper 1 Section 7 figures (P1-R2): split `metropolis` and write macros.

Exports two main-paper figures at JMLR width (6.0 in):
  - `figures/metropolis_scaling.pdf` (Fig A, §7.1–7.2):
      (a) Rejection rate / c^2 vs dimension D with direct right-end labels
          (ridge, mixture, logistic, Gaussian limit) and no legend box.
      (b) Cost [passes] vs D comparing full-gradient adjusted (blue filled +
          D^{1/4} law), full-gradient unadjusted (blue open), mini-batch
          unadjusted (gray open), gray hatched region >= D that contains every
          mini-batch MH rule, and the crossover tick at D = 341.
  - `figures/metropolis_coldstart.pdf` (Fig B, §7.3):
      (a) [ANALYTIC] Promoted exact radial ODE overshoot to pi/2 from the mode
          (dark gray) vs typical shell (blue) and outer start (light gray).
      (b) [DATA] 100 chains started at the mode (D = 10^4): adjusted (blue
          filled, frozen at pi/2) vs unadjusted (blue open, equilibrating to 1).

Preserves all macros in `numbers/metropolis.tex` from stored `data/metropolis_*.npz`.
"""

from __future__ import annotations

import math
import pathlib

import figkit
from matplotlib import axes
import numpy as np
from rtsampler import laws
from scipy import integrate
from scipy import optimize
from scipy import stats

import macros
import marks

HERE = pathlib.Path(__file__).resolve().parent
DATA = HERE.parent / "data"
FIGURES = HERE.parent / "figures"

LAW = marks.LAW
TEST = marks.RAY
NO_TEST = marks.opened(marks.RAY)
BATCH_NO_TEST = {**marks.opened(marks.RAY), "color": figkit.DARK_GREY}
BATCH_BOUND = 1.0
TARGETS = ("ridge", "mixture", "logistic")


def _change(state: np.ndarray) -> np.ndarray:
    """Rate of change of R = |x|^2 / D and q = x.v / D on N(0, I)."""
    return np.array([2.0 * state[1], 1.0 - state[0] + state[1] ** 2])


def solve_radius(r0: float, t_grid: np.ndarray) -> np.ndarray:
    """Integrate radial ODE from (r0^2, 0) over t_grid and return |x|/sqrt(D)."""
    sol = integrate.solve_ivp(
        lambda _, st: _change(st),
        (float(t_grid[0]), float(t_grid[-1])),
        np.array([r0**2, 0.0]),
        t_eval=t_grid,
        rtol=1e-10,
        atol=1e-12,
    )
    return np.sqrt(np.maximum(sol.y[0], 0.0))


def limits(n_trajectories: int) -> np.ndarray:
    """Follow |x| / sqrt(D) from the mode over quarter-turn trajectories."""
    n_steps = 1000
    step = math.pi / 2 / n_steps
    squares = [0.0]
    for _ in range(n_trajectories):
        state = np.array([squares[-1], 0.0])
        for _ in range(n_steps):
            first = _change(state)
            second = _change(state + step / 2 * first)
            third = _change(state + step / 2 * second)
            fourth = _change(state + step * third)
            state = state + step / 6 * (first + 2 * second + 2 * third + fourth)
        squares.append(state[0])
    return np.sqrt(squares)


def scaled_rates(
    data: np.lib.npyio.NpzFile, name: str
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Select D, rejection rate / c^2, and its standard error at c = 1/2."""
    rows = np.isclose(data["scale"], 0.5) & (data["target"] == name)
    return data["dim"][rows], data["rate"][rows], data["rate_error"][rows]


def normal_limit() -> float:
    """Return rejection rate / c^2 on N(0, I) as D grows, at c = 1/2."""
    return 4 - 4 * laws.acceptance_rate(laws.energy_profile(1.5) / 16)


def accepted_shares(scale: float) -> tuple[np.ndarray, np.ndarray]:
    """Return acceptance rates at Hermite nodes and weights."""
    nodes, weights = np.polynomial.hermite_e.hermegauss(80)
    rate = math.sqrt(2) * scale**2 / 12
    cosine = math.cos(math.pi / math.sqrt(2))
    mean = rate * (nodes + rate) * (1 - cosine)
    spread = rate * math.sqrt(1 - cosine**2)
    accepted = stats.norm.cdf(-mean / spread)
    accepted += np.exp(spread**2 / 2 - mean) * stats.norm.cdf(
        mean / spread - spread
    )
    return accepted, weights / weights.sum()


def scale_for(acceptance: float) -> float:
    """Return scale c at which mean acceptance equals `acceptance`."""

    def excess(scale: float) -> float:
        accepted, weights = accepted_shares(scale)
        return float(weights @ accepted) - acceptance

    return float(optimize.brentq(excess, 0.1, 3.0))


def tested_cost(scale: float) -> float:
    """Return asymptotic adjusted cost over D^(1/4)."""
    accepted, weights = accepted_shares(scale)
    waiting = weights @ (1 / accepted - 1)
    return math.pi / 2 * (1 + 2 * waiting) / scale


def untested_cost() -> float:
    """Return unadjusted full-gradient cost for 6 steps of sqrt(0.06)."""
    correlation = math.cos(6 * 0.06**0.5)
    return 6 * (1 + correlation) / (1 - correlation)


def draw_rejections(ax: axes.Axes, data: np.lib.npyio.NpzFile) -> None:
    """Fig A panel (a): widened Rejection Rate / c^2 vs D with direct labels."""
    limit = normal_limit()
    ax.axhline(limit, **LAW)
    # Plot each curve and place clean direct right-end labels (no legend box)
    end_labels = {
        "ridge": ("o", 0.132, None),
        "mixture": ("s", 0.104, 0.090),
        "logistic": ("^", 0.087, None),
    }
    for name in TARGETS:
        marker, y_txt, y_ptr = end_labels[name]
        dims, rates, errors = scaled_rates(data, name)
        style = {**TEST, "marker": marker}
        ax.errorbar(dims, rates, errors, linewidth=1.35, elinewidth=1.0, zorder=4, **style)
        x_end, y_end = float(dims[-1]), float(rates[-1])
        if y_ptr is not None:
            ax.annotate(
                name,
                (x_end * 1.15, y_end),
                xytext=(x_end * 1.85, y_txt),
                fontsize=figkit.SMALL - 0.6,
                color=figkit.OURS,
                ha="left",
                va="center",
                arrowprops={"arrowstyle": "-", "color": figkit.OURS, "lw": 0.65},
            )
        else:
            ax.text(
                x_end * 1.45,
                y_txt,
                name,
                fontsize=figkit.SMALL - 0.6,
                color=figkit.OURS,
                ha="left",
                va="center",
            )

    ax.text(
        5.8e4,
        limit - 0.008,
        "Gaussian limit",
        ha="right",
        va="top",
        fontsize=figkit.SMALL - 0.7,
        color=figkit.GREY,
    )
    ax.set_xscale("log")
    ax.set_xlim(9, 7.8e4)
    ax.set_xticks([10, 100, 1000, 10000], ["10", "100", r"$10^3$", r"$10^4$"])
    ax.set_ylim(0.0, 0.165)
    ax.set_yticks([0.0, 0.05, 0.10, 0.15])
    ax.set_xlabel("Dimension $D$")
    ax.set_ylabel(r"Rejection Rate$\,/\,c^2$")


def draw_costs(ax: axes.Axes, data: np.lib.npyio.NpzFile) -> None:
    """Fig A panel (b): cost vs D with the region of mini-batch MH rules and crossover."""
    dims = np.geomspace(10, 1.5e6, 200)
    tested_factor = tested_cost(1.386)
    untested_lvl = untested_cost()
    crossing = (untested_lvl / tested_factor) ** 4

    # Gray hatched region above y = D: every mini-batch Metropolis rule costs at least D passes
    y_top = 1.5e3
    ax.fill_between(
        dims,
        BATCH_BOUND * dims,
        y_top,
        where=(BATCH_BOUND * dims < y_top),
        facecolor="#E9E9E9",
        edgecolor=figkit.GREY,
        hatch="///",
        alpha=0.70,
        linewidth=0.4,
        zorder=1,
    )
    ax.plot(dims, BATCH_BOUND * dims, color=figkit.DARK_GREY, lw=1.1, ls=marks.DASHES, zorder=2)
    ax.plot(dims, tested_factor * dims**0.25, **LAW)
    ax.plot(dims, np.full_like(dims, untested_lvl), **LAW)
    ax.plot(dims, np.ones_like(dims), **LAW)

    # Data points: full adjusted (blue filled), full unadjusted (blue open),
    # mini-batch unadjusted (gray open)
    ax.plot(data["dim"], data["tested"][:, 0], linestyle="none", zorder=5, **TEST)
    ax.plot(data["dim"], data["full"][:, 0], linestyle="none", zorder=4, **NO_TEST)
    ax.plot(data["dim"], data["batch"][:, 0], linestyle="none", zorder=4, **BATCH_NO_TEST)

    # Crossover tick at D = 341 where adjusted crosses full unadjusted
    ax.plot(
        [crossing, crossing],
        [0.14, untested_lvl],
        color=figkit.OURS,
        lw=0.95,
        ls=":",
        zorder=3,
    )
    ax.plot(crossing, untested_lvl, "o", color=figkit.INK, ms=3.2, zorder=6)
    ax.text(
        crossing * 1.18,
        0.22,
        f"crossover\n$D = {crossing:.0f}$",
        ha="left",
        va="bottom",
        fontsize=figkit.SMALL - 1.1,
        color=figkit.OURS,
    )

    # Clean direct labels
    ax.text(
        1.25e1,
        4.2e2,
        "mini-batch MH\n" r"($\geq D$)",
        ha="left",
        va="center",
        fontsize=figkit.SMALL - 1.1,
        color=figkit.DARK_GREY,
        bbox={"facecolor": "white", "edgecolor": "none", "alpha": 0.85, "pad": 1.2},
        zorder=6,
    )
    ax.text(
        1.15e6,
        78,
        r"full, adjusted ($D^{1/4}$)",
        ha="right",
        va="bottom",
        fontsize=figkit.SMALL - 0.8,
        color=figkit.OURS,
    )
    ax.text(
        1.15e6,
        9.4,
        "full, unadjusted",
        ha="right",
        va="bottom",
        fontsize=figkit.SMALL - 0.8,
        color=figkit.OURS,
    )
    ax.text(
        1.15e6,
        1.25,
        "mini-batch, unadjusted",
        ha="right",
        va="bottom",
        fontsize=figkit.SMALL - 0.8,
        color=figkit.DARK_GREY,
    )

    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlim(10, 1.5e6)
    ax.set_ylim(0.14, y_top)
    ax.set_xticks([1e2, 1e4, 1e6], ["100", r"$10^4$", r"$10^6$"])
    ax.set_yticks([1, 10, 100, 1000], ["1", "10", "100", "1000"])
    ax.tick_params(axis="y", which="minor", left=False, right=False)
    ax.set_xlabel("Dimension $D$")
    ax.set_ylabel("Cost [Passes]")


def draw_coldstart_theory(ax: axes.Axes) -> None:
    """Fig B panel (a): radial overshoot from mode vs typical shell and outer start."""
    t = np.linspace(0.0, math.pi / 2.0, 200)
    r_mode = solve_radius(0.0, t)
    r_shell = solve_radius(1.0, t)
    r_outer = solve_radius(1.4, t)

    ax.axhline(1.0, color=figkit.LIGHT, lw=1.0, zorder=0)
    ax.axhline(math.pi / 2.0, color=figkit.DARK_GREY, lw=0.85, ls=":", zorder=1)
    ax.plot(
        t / (math.pi / 2.0),
        r_mode,
        color=figkit.DARK_GREY,
        lw=2.1,
        label=r"mode start ($r_0 = 0$)",
        zorder=4,
    )
    ax.plot(
        t / (math.pi / 2.0),
        r_shell,
        color=figkit.OURS,
        lw=2.0,
        label=r"typical shell ($r_0 = 1$)",
        zorder=5,
    )
    ax.plot(
        t / (math.pi / 2.0),
        r_outer,
        color="#969696",
        lw=1.6,
        ls="--",
        label=r"outer start ($r_0 = 1.4$)",
        zorder=3,
    )
    ax.text(
        0.04,
        math.pi / 2.0 + 0.04,
        r"overshoot $\pi/2 \approx 1.57$",
        ha="left",
        va="bottom",
        fontsize=figkit.SMALL - 0.9,
        color=figkit.DARK_GREY,
    )
    ax.legend(
        loc="lower right",
        frameon=False,
        fontsize=figkit.SMALL - 0.9,
        handlelength=1.7,
        borderpad=0.1,
        labelspacing=0.28,
    )
    ax.set_xlim(0.0, 1.03)
    ax.set_ylim(-0.07, 1.80)
    ax.set_xticks([0.0, 0.5, 1.0], ["0", r"$\pi/4$", r"$\pi/2$"])
    ax.set_yticks([0.0, 0.5, 1.0, 1.5])
    ax.set_xlabel(r"Trajectory Time $t$")
    ax.set_ylabel(r"Radius $|x(t)| / \sqrt{D}$")
    figkit.tag(ax, "ANALYTIC", x=0.03, y=0.72)


def draw_coldstart_chains(ax: axes.Axes, data: np.lib.npyio.NpzFile) -> None:
    """Fig B panel (b): 100 chains started at the mode (adjusted vs unadjusted)."""
    n_trajectories = data["tested"].shape[1]
    idx = np.arange(n_trajectories + 1)
    ax.axhline(1.0, color=figkit.LIGHT, lw=1.0, zorder=0)
    ax.axhline(math.pi / 2.0, color=figkit.DARK_GREY, lw=0.85, ls=":", zorder=1)
    ax.plot(idx, limits(n_trajectories), **LAW)
    for name, style, zord in (("tested", TEST, 5), ("untested", NO_TEST, 4)):
        distances = np.append(0.0, data[name].mean(0))
        ax.plot(idx, distances, linestyle="none", zorder=zord, **style)
    ax.text(
        12.0,
        1.42,
        "adjusted (frozen)",
        ha="right",
        va="top",
        fontsize=figkit.SMALL - 0.7,
        color=figkit.OURS,
    )
    ax.text(
        12.0,
        0.84,
        "unadjusted (equilibrates)",
        ha="right",
        va="top",
        fontsize=figkit.SMALL - 0.7,
        color=figkit.OURS,
    )
    ax.set_xlim(-0.4, 12.4)
    ax.set_xticks([0, 4, 8, 12])
    ax.set_xlabel("Trajectory")


def numbers(
    rejections: np.lib.npyio.NpzFile,
    costs: np.lib.npyio.NpzFile,
    start: np.lib.npyio.NpzFile,
) -> dict[str, str]:
    """Collect all Metropolis* macros from stored data."""
    tested = tested_cost(1.386)
    safer = tested_cost(scale_for(0.95))
    last = start["untested"][:, -1]
    changes = []
    for name in TARGETS:
        _, rates, _ = scaled_rates(rejections, name)
        changes.append(np.ptp(rates) / rates.min())
    found = {
        "RateLargestChange": macros.at_most(100 * max(changes)),
        "LargestDimension": f"{int(costs['dim'][-1]):,}".replace(",", "{,}"),
        "RateNormalLimit": f"{normal_limit():.4f}",
        "LawTested": rf"\ensuremath{{{tested:.2f}\,D^{{1/4}}}}",
        "LawTestedFactor": f"{tested:.2f}",
        "CostTestedThousand": f"{tested * 1e3**0.25:.1f}",
        "CostTestedMillion": f"{tested * 1e6**0.25:.0f}",
        "CostBatchTestedThousand": f"{BATCH_BOUND * 1e3:,.0f}".replace(
            ",", "{,}"
        ),
        "CostBatchTestedMillion": f"{BATCH_BOUND * 1e6:,.0f}".replace(
            ",", "{,}"
        ),
        "CostUntested": f"{untested_cost():.2f}",
        "CostTestedLargest": macros.uncertain(*costs["tested"][-1]),
        "CostUntestedLargest": macros.uncertain(*costs["full"][-1]),
        "CostBatchLargest": macros.uncertain(*costs["batch"][-1]),
        "AdviceRise": f"{100 * (safer / tested - 1):.0f}",
        "BestAcceptance": f"{100 * np.dot(*accepted_shares(1.386)):.0f}",
        "Crossing": f"{(untested_cost() / tested) ** 4:.0f}",
        "StartStuck": f"{start['tested'][:, -1].mean():.3f}",
        "StartLast": macros.uncertain(
            last.mean(), last.std(ddof=1) / last.size**0.5
        ),
    }
    for name in TARGETS:
        dims, rates, errors = scaled_rates(rejections, name)
        for label, row in (("First", dims.argmin()), ("Last", dims.argmax())):
            found[f"Rate{name.capitalize()}{label}"] = macros.uncertain(
                rates[row], errors[row]
            )
    return found


def main() -> None:
    """Draw Fig A (`metropolis_scaling`) and Fig B (`metropolis_coldstart`) at 6.0 in."""
    figkit.use("jmlr")
    with (
        np.load(DATA / "metropolis_acceptance.npz") as rejections,
        np.load(DATA / "metropolis_cost.npz") as costs,
        np.load(DATA / "metropolis_start.npz") as start,
    ):
        # Fig A (§7.1–7.2): scaling and mini-batch barrier
        fig_a, (ax_rej, ax_cost) = figkit.subplots(
            1, 2, height=2.50, gridspec_kw={"width_ratios": [1.0, 1.25]}
        )
        draw_rejections(ax_rej, rejections)
        draw_costs(ax_cost, costs)
        figkit.panel(ax_rej, "a", "rejection rate scales as $c^2$")
        figkit.panel(ax_cost, "b", "cost per independent sample")
        figkit.save(fig_a, FIGURES / "metropolis_scaling")

        # Fig B (§7.3): cold-start radial overshoot + 100 chains
        fig_b, (ax_th, ax_ch) = figkit.subplots(1, 2, height=2.40, sharey=True)
        draw_coldstart_theory(ax_th)
        draw_coldstart_chains(ax_ch, start)
        ax_ch.tick_params(labelleft=False)
        figkit.panel(ax_th, "a", "radial overshoot from the mode")
        figkit.panel(ax_ch, "b", r"100 chains from the mode ($D = 10^4$)")
        figkit.save(fig_b, FIGURES / "metropolis_coldstart")

        macros.write("metropolis", numbers(rejections, costs, start))


if __name__ == "__main__":
    main()
