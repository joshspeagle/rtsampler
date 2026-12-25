"""Numbers and closed forms in the running text of section 4 and appendix D (adjusted chain).

The limit chain of res:radial-chain and the orbit-selection schemes are computed by quadrature, without Monte Carlo.
Only `test_noise_dominated_orbits` samples (the noise paths), and it states its standard errors.
"""

import json
import math
import os
import pathlib

for _k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ.setdefault(_k, "2")

import mpmath as mp
import numpy as np
import sympy as sp
from scipy.optimize import minimize, minimize_scalar

mp.mp.dps = 30
SQ2 = math.sqrt(2)


def _root(c, start):
    """Root of c Phi(-w/2) = w phi(w/2)."""
    return mp.findroot(lambda w: c * mp.ncdf(-w / 2) - w * mp.npdf(w / 2), start)


# ---------------------------------------------------------------- the profiles


def test_profile_crossings():
    # G_RT < G_HMC iff f < 0, f = 144 (G_RT - G_HMC) = 8 sin(t/sqrt2)^2 - 9 sin(t)^2 = -1/2 - 4 cos(sqrt2 t) + (9/2) cos 2t.
    t = sp.symbols("t", real=True)
    f = 8 * sp.sin(t / sp.sqrt(2)) ** 2 - 9 * sp.sin(t) ** 2
    g = -sp.Rational(1, 2) - 4 * sp.cos(sp.sqrt(2) * t) + sp.Rational(9, 2) * sp.cos(2 * t)
    assert sp.simplify(f - g) == 0
    # On (0, 1/2]: sin(x)^2 <= x^2 and sin(t)^2 >= t^2 - t^4/3 give f <= t^2 (3 t^2 - 5) < 0.
    # On [1/2, 7]: interval arithmetic. In every cell f has a sign or f' has a sign, and the cells without a sign of f form three runs.
    iv = mp.iv
    iv.dps = 20
    F = lambda x: -iv.mpf(1) / 2 - 4 * iv.cos(iv.sqrt(2) * x) + iv.mpf(9) / 2 * iv.cos(2 * x)
    dF = lambda x: 4 * iv.sqrt(2) * iv.sin(iv.sqrt(2) * x) - 9 * iv.sin(2 * x)
    n = 6500
    signs, runs = [], []
    for k in range(n):
        x = iv.mpf([mp.mpf(1) / 2 + mp.mpf(k) / 1000, mp.mpf(1) / 2 + mp.mpf(k + 1) / 1000])
        v, d = F(x), dF(x)
        s = -1 if v.b < 0 else 1 if v.a > 0 else 0
        if s == 0:
            assert d.a > 0 or d.b < 0
            slope = 1 if d.a > 0 else -1
            if runs and runs[-1][1] == k:
                assert runs[-1][2] == slope
                runs[-1][1] = k + 1
            else:
                runs.append([k, k + 1, slope])
        signs.append(s)
    assert len(runs) == 3
    left = [signs[r[0] - 1] for r in runs]
    right = [signs[r[1]] for r in runs]
    assert left == [-1, 1, -1] and right == [1, -1, 1] and [r[2] for r in runs] == [1, -1, 1]
    for r, printed in zip(runs, ("1.957", "3.660", "5.554")):
        z = mp.findroot(lambda x: 8 * mp.sin(x / mp.sqrt(2)) ** 2 - 9 * mp.sin(x) ** 2, mp.mpf(1) / 2 + mp.mpf(r[0]) / 1000)
        assert mp.mpf(1) / 2 + mp.mpf(r[0]) / 1000 <= z <= mp.mpf(1) / 2 + mp.mpf(r[1]) / 1000
        assert abs(z - mp.mpf(printed)) <= mp.mpf("5e-4")


def test_share_at_acceptance_nine_tenths():
    # E is proportional to sqrt(s) Phi(-s/2) at fixed theta. At acceptance 0.9 it reaches 0.7286 of its maximum.
    w = _root(1, 0.9)
    s = mp.findroot(lambda x: 2 * mp.ncdf(-x / 2) - mp.mpf("0.9"), 0.25)
    share = mp.sqrt(s) * mp.mpf("0.9") / (mp.sqrt(w) * 2 * mp.ncdf(-w / 2))
    assert abs(share - mp.mpf("0.7286")) <= mp.mpf("5e-5")


def test_penalty_constant_as_a_lower_bound():
    # 4 / kappa = 3.017199, so 3.0172 and 3.02 are not lower bounds. 3.0171 and 3.017 are.
    w = _root(4, 2.4)
    kappa = 2 * w**2 * mp.ncdf(-w / 2)
    assert mp.mpf("3.017") < mp.mpf("3.0171") < 4 / kappa < mp.mpf("3.0172") < mp.mpf("3.02")
    # The bound for an arbitrary rule is weaker by the factor (8/e)/kappa.
    assert abs(8 / mp.e / kappa - mp.mpf("2.22")) <= mp.mpf("5e-3")


# ---------------------------------------------------------------- the limit radial chain


def _limit_chain(theta, ell, kind, n=241, half=7.5):
    """Efficiency ell/(theta tau) of the worst of x1, x1^2, |x|^2 for the chain of res:radial-chain, with its parts.

    The kernel is discretized on a grid of n points. For x1 and x1^2 the chain multiplies by cos(theta)^k on acceptance.
    """
    x = np.linspace(-half, half, n)
    dx = x[1] - x[0]
    w = np.exp(-x * x / 2)
    w /= w.sum()
    r, k = (math.cos(SQ2 * theta), SQ2 * ell**2 / 12) if kind == "RT" else (math.cos(theta) ** 2, SQ2 * ell**2 / 8)
    s = math.sqrt(1 - r * r)
    mean = -k + (x[:, None] + k) * r
    q = np.exp(-(((x[None, :] - mean) / s) ** 2) / 2) / (s * math.sqrt(2 * math.pi)) * dx
    q = q * np.minimum(1, np.exp(k * (x[None, :] - x[:, None])))
    a = q.sum(1)
    one, eye = np.ones(n), np.eye(n)

    def tau(c):
        return -1 + 2 * w @ np.linalg.lstsq(eye - np.diag(1 - a) - c * q, one, rcond=None)[0]

    t1, t2 = tau(math.cos(theta)), tau(math.cos(theta) ** 2)
    f = np.linalg.lstsq(eye - np.diag(1 - a) - q + np.outer(one, w), x - w @ x, rcond=None)[0]
    t3 = -1 + 2 * w @ ((x - w @ x) * f) / (w @ (x * x) - (w @ x) ** 2)
    return ell / (theta * max(t1, t2, t3)), w @ a, t1, t2, t3


def test_worst_observable():
    # Ray tracer: optimum at the quarter turn with l = 1.386, acceptance 0.839, efficiency 0.5851.
    q = math.pi / 2
    r = minimize_scalar(lambda ell: -_limit_chain(q, ell, "RT")[0], bounds=(1.0, 1.9), method="bounded", options={"xatol": 1e-5})
    eff_rt, acc, t1, t2, t3 = _limit_chain(q, r.x, "RT")
    assert abs(r.x - 1.386) < 5e-4 and abs(eff_rt - 0.5851) < 5e-5 and abs(acc - 0.839) < 5e-4
    assert abs(t1 - t2) < 1e-9 and t3 < t1
    # The value falls on both sides of the quarter turn, with l optimized.
    for th in (q - 0.05, q + 0.05):
        best = minimize_scalar(lambda ell: -_limit_chain(th, ell, "RT")[0], bounds=(1.0, 1.9), method="bounded")
        assert -best.fun < eff_rt - 1e-3
    # A coarse scan of (0.3, 7) x (0.6, 4) finds no better setting.
    for kind, top in (("RT", eff_rt), ("HMC", 0.4625)):
        for th in np.arange(0.3, 7.0, 0.1):
            for ell in np.arange(0.6, 4.0, 0.2):
                rp = math.cos(SQ2 * th) if kind == "RT" else math.cos(th) ** 2
                if 1 - rp * rp > 0.03:
                    assert _limit_chain(th, ell, kind, n=121)[0] < top + 1e-4
    # HMC: theta = 1.40, l = 1.197, acceptance 0.860, efficiency 0.4624 (the optimum is 0.46248 at theta = 1.402).
    e, acc, *_ = _limit_chain(1.40, 1.197, "HMC")
    assert abs(e - 0.4624) < 6e-5 and abs(acc - 0.860) < 5e-4
    m = minimize(lambda v: -_limit_chain(v[0], v[1], "HMC")[0], (1.40, 1.197), method="Nelder-Mead", options={"xatol": 1e-4, "fatol": 1e-9})
    assert abs(m.x[0] - 1.40) < 5e-3 and abs(-m.fun - 0.46248) < 1e-5
    # Ratio 1.265, cost factors 1.71 and 2.16, K = 1.13 D^{1/4}, and the factor 2.67 against the unadjusted cost pi N/(2 h_perp).
    assert abs(eff_rt / -m.fun - 1.265) < 5e-4
    assert abs(1 / eff_rt - 1.71) < 5e-3 and abs(-1 / m.fun - 2.16) < 5e-3
    assert abs(q / r.x - 1.13) < 5e-3
    assert abs(2 * math.sqrt(6) / math.pi / eff_rt - 2.67) < 5e-3


def test_tail_setting():
    # At theta = 2.3311, l = 2 the integrated autocorrelation time of x1 is 4.93, against 0.855 for independent acceptances.
    th, ell = 2.3311, 2.0
    _, acc, t1, *_ = _limit_chain(th, ell, "RT", n=601, half=8.0)
    r = 1 - acc + acc * math.cos(th)
    assert abs(t1 - 4.93) < 5e-3 and abs((1 + r) / (1 - r) - 0.855) < 5e-4
    # theta = 2.3311 maximizes (1 - cos theta)/theta on (0, 2 pi).
    t = mp.findroot(lambda y: y * mp.sin(y) - 1 + mp.cos(y), 2.3)
    assert abs(t - mp.mpf("2.3311")) < mp.mpf("5e-5")
    # E*(theta) has a local maximum at 2.521, a local minimum at 3.568 and no maximum below sqrt2 pi, where it diverges.
    es = lambda y: (1 - mp.cos(y)) / (y * mp.sqrt(abs(mp.sin(y / mp.sqrt(2)))))
    d = lambda y: mp.diff(es, y)
    a, b = mp.findroot(d, 2.52), mp.findroot(d, 3.57)
    assert abs(a - mp.mpf("2.521")) < 1e-3 and abs(b - mp.mpf("3.568")) < 1e-3
    assert es(a) > es(b) and es(mp.sqrt(2) * mp.pi - mp.mpf("1e-6")) > 100 * es(a)


# ---------------------------------------------------------------- orbit selection


def _tree(w):
    """Selection matrices of the symmetric doubling tree without stopping, for weights w of shape (nodes, 2^m)."""
    n = w.shape[1]
    if n == 1:
        return np.ones((w.shape[0], 1, 1))
    h = n // 2
    a, b = w[:, :h], w[:, h:]
    sa, sb = a.sum(1), b.sum(1)
    pab, pba = np.minimum(1, sb / sa), np.minimum(1, sa / sb)
    k = np.empty((w.shape[0], n, n))
    k[:, :h, :h] = (1 - pab)[:, None, None] * _tree(a)
    k[:, h:, h:] = (1 - pba)[:, None, None] * _tree(b)
    k[:, :h, h:] = (pab / sb)[:, None, None] * b[:, None, :]
    k[:, h:, :h] = (pba / sa)[:, None, None] * a[:, None, :]
    return k


def _orbit_efficiency(design, ell, theta, m=5, window=40, grid=60, half=7.0, nb=22):
    """Worst-observable efficiency of a 2^m-leaf tree or a window of `window` steps on the clean limit chain.

    One orbit is zeta(phi) = -k + (zeta_0 + k) cos(sqrt2 phi) + q sin(sqrt2 phi) with weights exp(k (zeta(phi) - zeta_0)).
    The chain on zeta is expanded in nb normalized Hermite functions. The average over (zeta_0, q) uses the trapezoidal rule,
    because the selection probabilities of the tree have kinks.
    """
    k = SQ2 * ell**2 / 12
    n = 2**m if design == "tree" else window + 1
    phi = np.arange(n) * theta / (n - 1)
    x = np.linspace(-half, half, grid)
    wx = np.exp(-x * x / 2)
    wx /= wx.sum()
    t = SQ2 * (phi - phi.mean())
    c = np.cos(phi[:, None] - phi[None, :])
    factors = (c, c * c, np.ones_like(c))
    mats = [np.zeros((nb, nb)) for _ in factors]
    for z0, w0 in zip(x, wx):
        z = -k + (z0 + k) * np.cos(t)[None, :] + x[:, None] * np.sin(t)[None, :]
        mu = np.exp(k * (z - z0))
        sel = _tree(mu) if design == "tree" else np.broadcast_to((mu / mu.sum(1, keepdims=True))[:, None, :], (grid, n, n))
        flow = mu[:, :, None] * sel * (w0 * wx / n)[:, None, None]
        h = np.empty(z.shape + (nb,))
        h[..., 0], h[..., 1] = 1, z
        for j in range(1, nb - 1):
            h[..., j + 1] = (z * h[..., j] - math.sqrt(j) * h[..., j - 1]) / math.sqrt(j + 1)
        for a, f in zip(mats, factors):
            a += np.einsum("ijk,ijl->kl", h, (flow * f[None]) @ h, optimize=True)
    e0 = np.zeros(nb)
    e0[0] = 1
    t1 = -1 + 2 * np.linalg.solve(np.eye(nb) - mats[0], e0)[0]
    t2 = -1 + 2 * np.linalg.solve(np.eye(nb) - mats[1], e0)[0]
    t3 = -1 + 2 * np.linalg.solve(np.eye(nb - 1) - mats[2][1:, 1:], e0[:-1])[0]
    return ell / (theta * max(t1, t2, t3))


def test_orbit_selection():
    # Maxima over (l, theta): tree with 32 leaves 0.323 at (1.96, 2.68), window of 40 steps 0.203 at (2.17, 2.93).
    # End-point selection reaches 0.5851, which is 1.81 and 2.88 times more.
    for design, at, value, slow in (("tree", (1.96, 2.68), 0.3231, 1.81), ("window", (2.17, 2.93), 0.2030, 2.88)):
        r = minimize(lambda v: -_orbit_efficiency(design, *v), at, method="Nelder-Mead", options={"xatol": 3e-3, "fatol": 1e-6})
        assert abs(r.x[0] - at[0]) < 0.02 and abs(r.x[1] - at[1]) < 0.02, (design, r)
        best = _orbit_efficiency(design, *r.x, grid=160, nb=32)
        assert abs(best - value) < 1e-4 and abs(-r.fun - best) < 3e-4, (design, r, best)
        assert abs(0.5851 / best - slow) < 5e-3
        # Coarse scan: no better setting elsewhere.
        for ell in (0.8, 1.2, 1.6, 2.0, 2.4, 2.8):
            for th in (0.8, 1.4, 2.0, 2.6, 3.2, 3.8, 4.4):
                assert _orbit_efficiency(design, ell, th, grid=40, nb=16) < value + 2e-3


def _noisy_square(design, s2, n, size, rng):
    """s2 E[((J - I)/(n - 1))^2]/4 and its standard error, for work with increments N(lam/2, lam), lam = s2/(n - 1), away from the root."""
    lam = s2 / (n - 1)
    idx = np.arange(n)
    d2 = (idx[:, None] - idx[None, :]) ** 2 / (n - 1) ** 2
    out = []
    for _ in range(size // 4000):
        r = rng.integers(0, n, 4000)
        inc = lam / 2 + math.sqrt(lam) * rng.standard_normal((4000, n - 1))
        e = idx[None, :-1]
        w = np.zeros((4000, n))
        w[:, 1:] += np.where(e >= r[:, None], inc, 0).cumsum(1)
        w[:, :-1] += np.where(e < r[:, None], inc, 0)[:, ::-1].cumsum(1)[:, ::-1]
        mu = np.exp(-w)
        k = _tree(mu)[np.arange(4000), r] if design == "tree" else mu / mu.sum(1, keepdims=True)
        out.append((k * d2[r]).sum(1))
    v = np.concatenate(out) * s2 / 4
    return v.mean(), v.std() / math.sqrt(len(v))


def test_noise_dominated_orbits():
    # Noise-dominated limit at a small span, in units 1/(sigma_1^2 D). The end-point test has 1/3.0172 = 0.331.
    # Tree with 32 leaves: maximum 0.28 near kappa theta = 16, 1.2 times below the end point. Window of 40 steps: 0.205.
    rng = np.random.default_rng(20261222)
    tree = [_noisy_square("tree", s2, 32, 80000, rng) for s2 in (8, 12, 16, 20, 28)]
    win = [_noisy_square("window", s2, 41, 80000, rng) for s2 in (8, 12, 16, 20, 28)]
    assert all(se < 2e-3 for _, se in tree + win)
    assert abs(max(m for m, _ in tree) - 0.28) < 6e-3
    assert abs(max(m for m, _ in win) - 0.205) < 6e-3
    assert abs(0.33143 / max(m for m, _ in tree) - 1.2) < 0.04


# ---------------------------------------------------------------- experiments and small formulas


def _experiments():
    here = pathlib.Path(__file__).resolve().parent
    fixture = here / "fixtures" / "exp1_results.json"
    if fixture.exists():
        return json.loads(fixture.read_text(encoding="utf8"))
    raise FileNotFoundError(fixture)


def test_jitter_percentages():
    # Section 4 after prop:jitter: gain 29, 18 % below identity-mass NUTS, 43 % fewer gradients per transition, above jittered HMC.
    rows = {r["sampler"]: r for r in _experiments()["results"]["gauss_aniso_50d"]}
    ess = {k: r["efficiency"]["ess_per_1000_grads"] for k, r in rows.items()}
    grads = {k: r["grads_per_traj_mean"] for k, r in rows.items()}
    jit = "marts_jitter_w075_da"
    assert 28.5 < ess[jit] / ess["marts_fixed_da"] < 29.5
    assert 0.17 < 1 - ess[jit] / ess["nuts_identity"] < 0.18
    assert ess[jit] > ess["hmc_jitter_w075_da"]
    assert abs(1 - grads[jit] / grads["nuts_identity"] - 0.43) < 5e-3


def test_l1_distance_grows_with_dimension():
    # rem:outside: under N(0, I_D) the mean l1 distance to the mode is D sqrt(2/pi).
    x = sp.symbols("x", real=True)
    m = sp.integrate(sp.Abs(x) * sp.exp(-x**2 / 2) / sp.sqrt(2 * sp.pi), (x, -sp.oo, sp.oo))
    assert sp.simplify(m - sp.sqrt(2 / sp.pi)) == 0


if __name__ == "__main__":
    import time

    for name, fn in list(globals().items()):
        if name.startswith("test_"):
            t0 = time.time()
            fn()
            print(f"{name}: pass ({time.time() - t0:.1f} s)", flush=True)
