"""Supplement companion visual (Paper 2): shuffled-epoch cancellation kernel.

Companion to Supplement Section S7 (Proposition `prop:epochs`(iii) and
Proposition `prop:s-epoch-heat`).
Panel (a) plots the exact remaining excess-variance share
S(tau) = 1 - (2 / tau^2) int_0^{tau} (tau - s) r(s) ds
against epoch duration tau = h N / B for the undamped cosine oscillator
(gamma_r = 0), default underdamped Langevin (gamma_r = 0.7), and critically
damped Langevin (gamma_r = 2.0), together with Monte Carlo verification points
from `data/order_checks.npz` and automatic-step epoch durations at
N in {10^4, 10^5, 10^6} (absorbing the former `order.pdf` panel c).
Panel (b) plots the exact position autocorrelation r(s) = (exp(s J))_{11} at
gamma_r = 0.7 alongside the triangular within-epoch pair weight (1 - s / tau)_+
for a short epoch (tau = 0.8) and a long epoch (tau = 12).
Writes figures/supp_epoch_kernel.pdf and figures/supp_epoch_kernel.png.
"""

from __future__ import annotations

import pathlib

import figkit
from matplotlib import axes
import numpy as np
from scipy import linalg

import marks
import order_exact

ROOT = pathlib.Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
SIZES = (10**4, 10**5, 10**6)
NAVY = "#003B6F"


def position_acf(t: np.ndarray | float, gamma: float) -> np.ndarray:
    """Exact position autocorrelation r(t) = (exp(t J))_{11} for unit frequency.

    Solves r'' + gamma r' + r = 0 with r(0) = 1, r'(0) = 0, where
    J = [[0, 1], [-1, -gamma]].
    """
    t_arr = np.asarray(t, dtype=np.float64)
    if gamma == 0.0:
        return np.cos(t_arr)
    half = 0.5 * gamma
    if gamma < 2.0:
        omega = np.sqrt(1.0 - half**2)
        return np.exp(-half * t_arr) * (
            np.cos(omega * t_arr) + (half / omega) * np.sin(omega * t_arr)
        )
    if gamma == 2.0:
        return np.exp(-t_arr) * (1.0 + t_arr)
    eta = np.sqrt(half**2 - 1.0)
    return np.exp(-half * t_arr) * (
        np.cosh(eta * t_arr) + (half / eta) * np.sinh(eta * t_arr)
    )


def verify_position_acf() -> float:
    """Assert `position_acf` matches `expm(t * J)[0, 0]` across all regimes."""
    times = np.array([0.0, 0.25, 1.0, 3.5, 10.0], dtype=np.float64)
    gammas = (0.0, 0.5, 0.7, 1.5, 2.0, 2.5, 4.0)
    max_error = 0.0
    for gamma in gammas:
        matrix = np.array([[0.0, 1.0], [-1.0, -gamma]], dtype=np.float64)
        expected = np.array([linalg.expm(ti * matrix)[0, 0] for ti in times])
        computed = position_acf(times, gamma)
        error = float(np.max(np.abs(computed - expected)))
        max_error = max(max_error, error)
        assert error < 1e-12, (
            f"position_acf mismatch at gamma={gamma}: max_err={error:.3e}"
        )
    print(
        f"position_acf vs expm(t*J)[0,0] verified across "
        f"gamma in {gammas}: max_err = {max_error:.3e} (< 1e-12 PASS)"
    )
    return max_error


def remaining_share(tau: np.ndarray, gamma: float) -> np.ndarray:
    """Exact share S(tau) = 1 - (2/tau^2) int_0^tau (tau - s) r(s) ds."""
    out = np.empty_like(tau, dtype=np.float64)
    for idx, t_end in enumerate(tau):
        n_pts = max(800, int(40 * t_end))
        s = np.linspace(0.0, float(t_end), n_pts, dtype=np.float64)
        integrand = (t_end - s) * position_acf(s, gamma)
        integral = np.trapezoid(integrand, s)
        out[idx] = 1.0 - 2.0 * integral / (t_end**2)
    return out


def epoch_length(n_data: float) -> float:
    """Automatic-step epoch duration tau = h N / B for N data at B = 16."""
    return float((0.4 * n_data / order_exact.BATCH) ** 0.5)


def draw_shares(ax: axes.Axes, checks: dict[str, np.ndarray]) -> None:
    """Draw panel (a): remaining excess-variance share vs epoch duration."""
    tau = np.geomspace(0.14, 220.0, 240)
    specs = (
        (0.0, r"$\gamma_r = 0$ (undamped)", figkit.INK, "--", 1.2, 3),
        (0.7, r"$\gamma_r = 0.7$ (default)", figkit.OURS, "-", 2.0, 4),
        (2.0, r"$\gamma_r = 2.0$ (critical)", NAVY, "-.", 1.5, 3),
    )
    shares_default = None
    for gamma, label, color, ls, lw, zorder in specs:
        share = remaining_share(tau, gamma)
        if gamma == 0.7:
            shares_default = share
        ax.plot(
            tau,
            share,
            color=color,
            ls=ls,
            lw=lw,
            label=label,
            zorder=zorder,
        )

    # Monte Carlo verification points at gamma_r = 0.7 from order_checks.npz
    mc_tau = checks["share_lengths"]
    mc_val, mc_err, _ = checks["shares"].T
    ax.errorbar(
        mc_tau,
        mc_val,
        yerr=mc_err,
        fmt="o",
        ms=4.0,
        color=figkit.OURS,
        mfc="white",
        mew=1.1,
        elinewidth=1.0,
        label=r"MC ($\gamma_r = 0.7$)",
        zorder=5,
    )

    # Reference epoch durations at the automatic step for N = 10^4, 10^5, 10^6
    assert shares_default is not None
    for size in SIZES:
        length = epoch_length(size)
        top = float(np.interp(length, tau, shares_default))
        ax.plot([length, length], [0.0, top], color=figkit.LIGHT, lw=0.9, zorder=1)
        power = round(np.log10(size))
        text = rf"$N=10^{power}$" if size == SIZES[0] else rf"$10^{power}$"
        ax.text(
            length * 0.90,
            0.08,
            text,
            ha="right",
            va="bottom",
            fontsize=figkit.SMALL - 0.8,
            color=figkit.DARK_GREY,
        )

    ax.axhline(1.0, color=figkit.LIGHT, lw=0.9, zorder=0)
    ax.legend(
        loc="upper left",
        bbox_to_anchor=(0.005, 0.99),
        frameon=False,
        fontsize=figkit.SMALL - 1.3,
        handlelength=1.4,
        handletextpad=0.38,
        labelspacing=0.35,
        borderpad=0.1,
    )
    ax.set_xscale("log")
    ax.set_xlim(0.14, 220.0)
    ax.set_ylim(-0.04, 1.10)
    ax.set_xticks([0.2, 1, 10, 100], ["0.2", "1", "10", "100"])
    ax.minorticks_off()
    ax.set_xlabel(r"Epoch Duration $\tau = h N / B$ [Posterior SDs]")
    ax.set_ylabel("Remaining Excess Share")


def draw_kernel(ax: axes.Axes) -> None:
    """Draw panel (b): position r(s) overlaid with short vs long epoch weights."""
    s = np.linspace(0.0, 14.0, 500)
    r = position_acf(s, 0.7)
    ax.axhline(0.0, color=figkit.LIGHT, lw=0.8, zorder=0)
    ax.plot(
        s,
        r,
        color=figkit.OURS,
        lw=2.0,
        label=r"position $r(s)$ ($\gamma_r = 0.7$)",
        zorder=4,
    )

    s_short = np.linspace(0.0, 0.8, 80)
    w_short = 1.0 - s_short / 0.8
    ax.fill_between(
        s_short, 0.0, w_short, color=figkit.HALF_ONE, alpha=0.25, lw=0, zorder=2
    )
    ax.plot(
        s_short,
        w_short,
        color=figkit.HALF_ONE,
        lw=1.4,
        ls="--",
        label=r"short epoch ($\tau = 0.8$)",
        zorder=3,
    )

    s_long = np.linspace(0.0, 12.0, 240)
    w_long = 1.0 - s_long / 12.0
    ax.plot(
        s_long,
        w_long,
        color=figkit.EPOCH,
        lw=1.6,
        ls=":",
        label=r"long epoch ($\tau = 12$)",
        zorder=3,
    )

    ax.legend(
        loc="upper right",
        frameon=False,
        fontsize=figkit.SMALL - 0.9,
        handlelength=1.7,
        handletextpad=0.45,
        borderpad=0.15,
    )
    figkit.tag(ax, "ANALYTIC", x=0.97, y=0.05, ha="right", va="bottom")
    ax.set_xlim(0.0, 14.0)
    ax.set_ylim(-0.42, 1.14)
    ax.set_xlabel("Lag Time $s$ [Posterior SDs]")
    ax.set_ylabel("Autocorrelation / Weight")


def main() -> None:
    """Verify exact position_acf, draw the companion visual, and save."""
    verify_position_acf()
    figkit.use("jmlr")
    with np.load(DATA / "order_checks.npz") as stored:
        checks = {k: stored[k] for k in stored.files}
    fig, (left, right) = figkit.subplots(1, 2, height=2.45)
    draw_shares(left, checks)
    draw_kernel(right)
    figkit.panel(left, "a", "retained excess variance vs duration")
    figkit.panel(right, "b", "triangular kernel overlap with $r(s)$")
    figkit.save(fig, ROOT / "figures" / "supp_epoch_kernel")


if __name__ == "__main__":
    main()
