"""Numerical values quoted next to res:mean-field and res:product-quartic, for L1(x) = x^2/2 + x^4/4.

The functions are those of the Lean theorems `MeanField.mean_field`, `MeanQuartic.energy_quartic`, `MeanQuartic.best_angle`,
`MeanJump.tune` and `MeanTune.best_adjusted`. Expectations over (x, v) ~ pi_1 x N(0, 1) use Gauss-Legendre nodes, the free motion
x'' = -L1'(x) a symplectic composition of order 6, and the Volterra equations the trapezoidal rule at two step sizes with one
Richardson extrapolation. The bias at positive angles solves the mean-field Poisson equation by least squares in cubic splines.
These are numerical values without rigorous error bounds. The limits themselves, the positivity of G and the digits of the bias
at small angles are proved in Lean. The limit of the bias at positive angles is not proved.

Run as a script to print the values, or with pytest to compare them with the numbers printed in the paper.
"""

import math
import os

for _k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_k, "2")

import numpy as np
from scipy.interpolate import BSpline
from scipy.sparse import csr_matrix

X_MAX, V_MAX = 5.2, 8.5  # pi_1 and N(0, 1) have mass below 1e-15 outside
_W = (0.784513610477560, 0.235573213359357, -1.17767998417887)
WEIGHTS = (*_W, 1 - 2 * sum(_W), *_W[::-1])


def L1(x):
    return x**2 / 2 + x**4 / 4


def force(x):
    return x + x**3


def phi1(x, v):
    """Shadow modifier of one coordinate."""
    return -(1 + 3 * x**2) * v**2 / 24 + force(x) ** 2 / 12


def curves(dt, t_max, n=160, splines=70, bias=True):
    """Curves on the grid `k dt`: correlation, energy variance G, jump J, bias / Var L1, and Var L1 itself."""
    gx, wx = np.polynomial.legendre.leggauss(n)  # all functions of x alone are even, so x > 0 is enough
    gx = X_MAX / 2 * (gx + 1)
    wx = wx * np.exp(-L1(gx))
    wx /= wx.sum()
    gv, wv = np.polynomial.legendre.leggauss(2 * n)
    gv = V_MAX * gv
    wv = wv * np.exp(-(gv**2) / 2)
    wv /= wv.sum()
    x0, v0 = np.meshgrid(gx, gv, indexing="ij")
    weight = np.outer(wx, wv)
    top = X_MAX + 0.6  # energy conservation keeps the motion below this value
    knots = np.r_[[0.0] * 3, np.linspace(0, top, splines), [top] * 3]
    n_b = len(knots) - 4
    mean_v = csr_matrix((np.tile(wv, n), (np.repeat(np.arange(n), 2 * n), np.arange(2 * n * n))), shape=(n, 2 * n * n))

    def basis(x):
        return BSpline.design_matrix(np.minimum(np.abs(x).ravel(), top - 1e-9), knots, 3)

    steps = round(t_max / dt)
    names = ("cll", "dcll", "cvl", "rp", "rf", "gf", "gp", "jump")
    c = {k: np.zeros(steps + 1) for k in names}
    r_b, move = np.zeros((steps + 1, n_b)), np.zeros((steps + 1, n, n_b) if bias else 0)
    p_x, f_x = np.zeros((steps + 1, n)), np.zeros((steps + 1, n))  # means over v of p and phi1 at time k dt
    m_l1, m_l2 = float(wx @ (1 + 3 * gx**2)), float(wx @ force(gx) ** 2)
    g0 = L1(gx) - float(wx @ L1(gx))
    var = float(wx @ g0**2)
    w_l, w_v = weight * g0[:, None], weight * (v0**2 - 1)
    w_f = weight * (phi1(x0, v0) + m_l1 / 24 * v0**2 - m_l2 / 12)  # phi1 minus its mean over x
    x, v = x0.copy(), v0.copy()
    for k in range(steps + 1):
        p, f1 = v * force(x), phi1(x, v)
        c["cll"][k], c["dcll"][k] = (w_l * L1(x)).sum(), (w_l * p).sum()
        c["cvl"][k], c["rp"][k], c["rf"][k] = (w_v * L1(x)).sum(), (w_v * p).sum(), (w_v * f1).sum()
        c["gf"][k], c["gp"][k], c["jump"][k] = (w_f * f1).sum(), (w_f * p).sum(), (weight * (x - x0) ** 2).sum()
        if bias:
            b = basis(x)
            r_b[k], move[k], p_x[k], f_x[k] = b.T @ w_v.ravel(), (mean_v @ b).toarray(), p @ wv, f1 @ wv
        for w in WEIGHTS:
            h = w * dt
            v = v - h / 2 * force(x)
            x = x + h * v
            v = v - h / 2 * force(x)

    def conv(a, b, i):
        """Trapezoidal value of the integral of a(t - s) b(s) over [0, t], t = i dt."""
        w = np.ones(i + 1)
        w[0] = w[-1] = 0.5
        return dt * (w * a[i::-1][: i + 1]) @ b[: i + 1] if i else 0 * b[0]

    def volterra(rhs):
        """Solution of f(t) = rhs(t) + int_0^t rp(t - s) f(s) ds."""
        out = np.zeros_like(rhs)
        out[0] = rhs[0]
        for i in range(1, steps + 1):
            w = np.ones(i)
            w[0] = 0.5
            out[i] = (rhs[i] + dt * (w * c["rp"][i:0:-1]) @ out[:i]) / (1 - dt / 2 * c["rp"][0])
        return out

    chi, chi_f = volterra(c["cvl"]), volterra(c["rf"])
    lam = (c["cll"] + np.array([conv(chi, c["dcll"], i) for i in range(steps + 1)])) / var
    gam = c["gf"] + np.array([conv(chi_f, c["gp"], i) for i in range(steps + 1)])
    out = {"lam": lam, "G": 2 * (gam[0] - gam), "J": c["jump"], "var": var}
    if not bias:
        return out
    chi_b, b0, root = volterra(r_b), basis(gx).toarray(), np.sqrt(wx)
    out["bias"], out["residual"] = np.full(steps + 1, np.nan), np.full(steps + 1, np.nan)
    for i in range(1, steps + 1):
        w = np.ones(i + 1)
        w[0] = w[-1] = 0.5
        lhs = b0 - move[i] - dt * (w[:, None] * p_x[: i + 1]).T @ chi_b[i::-1][: i + 1]  # gamma - T gamma
        coef = np.linalg.lstsq(root[:, None] * lhs, root * g0, rcond=1e-10)[0]
        gamma = b0 @ coef
        psi = f_x[i] - f_x[0] + conv(chi_f, p_x, i)  # mean of Psi over v
        out["bias"][i] = wx @ ((gamma - wx @ gamma) * psi) / var
        out["residual"][i] = math.sqrt(wx @ (lhs @ coef - g0) ** 2 / var)
    return out


def extremum(theta, f, lo, hi, sign):
    """First local extremum in (lo, hi) by a parabola through three grid values."""
    for k in range(1, len(theta) - 1):
        if lo < theta[k] < hi and sign * f[k] >= max(sign * f[k - 1], sign * f[k + 1]):
            a, b, c = f[k - 1], f[k], f[k + 1]
            d = (a - c) / (2 * (a - 2 * b + c))
            return float(theta[k] + d * (theta[1] - theta[0])), float(b - (a - c) * d / 4)
    raise ValueError("no extremum")


def extrapolated(dt=0.04, t_max=6.0):
    """Curves on the grid `k dt` after one Richardson extrapolation."""
    coarse, fine = curves(dt, t_max), curves(dt / 2, t_max)
    out = {k: (4 * fine[k][::2] - coarse[k]) / 3 for k in ("lam", "G", "J", "bias")}
    small = fine["residual"][1 : round(6 / dt)]  # relative least-squares residual of the Poisson equation for theta < 3
    return out | {"theta": dt * np.arange(len(out["J"])), "var": fine["var"], "residual": small.max()}


def values():
    s = extrapolated()
    theta = s["theta"]
    out = {"var": s["var"], "lam_min": extremum(theta, s["lam"], 0.5, 2, -1), "lam_rec": extremum(theta, s["lam"], 1.6, 3.5, 1)}
    out["G_min"] = extremum(theta, s["G"], 1.8, 3.5, -1)
    t, G, J, b = theta[1:], s["G"][1:], s["J"][1:], s["bias"][1:]
    out["G_low"] = float(G[t >= 1].min())
    out["theta_u"] = extremum(t, J / t, 0.5, 3, 1)[0]
    out["theta_a"] = extremum(t, J / (t * G**0.25), 0.5, 3, 1)[0]
    lo, hi = 0.1, 5.0
    for _ in range(80):
        w = (lo + hi) / 2
        ncdf, npdf = 0.5 * math.erfc(w / 2 / math.sqrt(2)), math.exp(-(w**2) / 8) / math.sqrt(2 * math.pi)
        lo, hi = (w, hi) if ncdf > w * npdf else (lo, w)
    out["ell"] = float(math.sqrt(lo) / np.interp(out["theta_a"], t, G) ** 0.25)
    out["bias_small"] = float(b[0])
    out["bias_min"], out["bias_peak"] = extremum(t, b, 1.8, 2.3, -1), extremum(t, b, 2.3, 3.2, 1)
    out["bias_range"] = (float(b.min()), float(b.max()))
    out["residual"] = float(s["residual"])
    return out


def test_printed_values():
    # every number printed next to res:mean-field and res:product-quartic that is not certified in Lean
    r = values()
    printed = [
        (r["lam_min"][1], -0.9041, 4), (r["lam_min"][0], 1.229, 3), (r["lam_rec"][1], 0.7478, 4), (r["lam_rec"][0], 2.517, 3),
        (r["G_min"][1], 0.260, 3), (r["G_min"][0], 2.47, 2), (r["theta_u"], 1.56, 2), (r["theta_a"], 1.836, 3), (r["ell"], 1.231, 3),
        (r["var"], 0.328061, 6), (r["bias_min"][1], -0.755, 3), (r["bias_min"][0], 2.08, 2), (r["bias_peak"][1], -0.505, 3),
        (r["bias_peak"][0], 2.65, 2),
    ]
    for value, number, digits in printed:
        assert abs(value - number) <= 0.5 * 10.0**-digits, (value, number)
    # these extrema are the smallest value of G on [1, 6] and the range of the bias on (0, 6]
    assert r["G_low"] > r["G_min"][1] - 1e-6
    assert r["bias_range"][0] > r["bias_min"][1] - 1e-4 and r["bias_range"][1] < r["bias_peak"][1] + 1e-4
    assert r["residual"] < 0.02


if __name__ == "__main__":
    for key, val in values().items():
        print(key, val)
