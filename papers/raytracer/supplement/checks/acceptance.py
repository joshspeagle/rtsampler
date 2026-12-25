"""Checks for the section on the acceptance on N(0, I): energy error, limit chain of the radius, best step, the two costs."""
import math
import numpy as np
from math import erf, sqrt, pi

Phi = lambda x: 0.5 * (1 + erf(x / sqrt(2)))
rng = np.random.default_rng(5)

# 1. exact reduced dynamics of a tested trajectory in equilibrium (R, Q) and its energy error, large D
def traj(D, h, K, n):
    """n trajectories from equilibrium: returns W, standardized radius before and after"""
    g1 = rng.normal(size=n); chi = rng.chisquare(D - 1, size=n)     # x.u and |P_u x|^2
    X2 = g1**2 + chi; q = g1.copy(); W = np.zeros(n); s0 = (X2 - D) / math.sqrt(2 * D)
    sD = math.sqrt(D); c = D / (D - 1) * h / sD
    for _ in range(K):
        Y2 = X2 + h * sD * q + h * h * D / 4; p = q + h * sD / 2; r = np.sqrt(Y2); om = p / r; d = c * r
        Z = np.cosh(d) - om * np.sinh(d); om1 = (om * np.cosh(d) - np.sinh(d)) / Z; p1 = r * om1
        N2 = Y2 + h * sD * p1 + h * h * D / 4; W += (N2 - X2) / 2 + (D - 1) * np.log(Z); X2 = N2; q = p1 + h * sD / 2
    return W, s0, (X2 - D) / math.sqrt(2 * D)
D = 10**6; ell = 1.2; h = ell * D**-.25
for K in (round(1.5 / h), round(math.pi / 2 / h)):
    W, s, s1 = traj(D, h, K, 200000); th = K * h; vk = math.sqrt(2) * ell**2 / 12; sw2 = ell**4 / 18 * math.sin(th / math.sqrt(2))**2
    acc = np.minimum(1, np.exp(-W)).mean()
    print(f"Kh={th:.3f}: mean W {W.mean():.4f} ({sw2 / 2:.4f}), var {W.var():.4f} ({sw2:.4f}), max |W - kappa (s - s')| {np.abs(W - vk * (s - s1)).max():.4f}, acceptance {acc:.4f} ({2 * Phi(-math.sqrt(sw2) / 2):.4f})")
    assert abs(W.mean() - sw2 / 2) < 4 * W.std() / 447 + 2e-3 and abs(acc - 2 * Phi(-math.sqrt(sw2) / 2)) < 4e-3

# 2. rejection rate over ell^2 at Kh = 1.5 and ell = 1/2
sw = .25 * math.sin(1.5 / math.sqrt(2)) / math.sqrt(18)
print("rejection rate over ell^2 at Kh = 1.5: ell = 1/2:", (1 - 2 * Phi(-sw / 2)) / .25, " leading term", math.sin(1.5 / math.sqrt(2)) / (6 * math.sqrt(math.pi)))

# 3. limit chain at quarter turns: autocorrelation times counted in trajectories, by quadrature
def limit_times(ell, th=math.pi / 2, n=801, m=9.0):
    vk = math.sqrt(2) * ell**2 / 12; c = math.cos(math.sqrt(2) * th); sd = abs(math.sin(math.sqrt(2) * th))
    x = np.linspace(-m, m, n); dx = x[1] - x[0]; w = np.exp(-x**2 / 2) / math.sqrt(2 * pi) * dx
    mean = -vk + (x + vk) * c
    P = np.exp(-(x[None, :] - mean[:, None])**2 / (2 * sd**2)) / (sd * math.sqrt(2 * pi)) * dx
    A = P * np.minimum(1, np.exp(vk * (x[None, :] - x[:, None]))); a = A.sum(1); T = A + np.diag(1 - a)
    acc = w @ a; tau1 = w @ ((2 - a) / a)
    # radius: tau = 1 + 2 sum_{k>=1} corr = 2 <x, (I - T)^{-1} x> - 1
    M = np.eye(n) - T + np.outer(np.ones(n), w); g = np.linalg.solve(M, x - w @ x); taur = 2 * (w * x) @ g / ((w * x) @ x) - 1
    return acc, tau1, taur
best = min(((math.pi / 2 / l) * max(limit_times(l, n=401)[1:]), l) for l in np.arange(1.2, 1.6, .01))
acc, t1, tr = limit_times(best[1])
print(f"quarter turns: best ell {best[1]:.2f}, acceptance {acc:.4f}, times {t1:.4f} (x_1, x_1^2) and {tr:.4f} (|x|^2), cost {best[0]:.4f} D^(1/4)")
acc, t1, tr = limit_times(1.386); cst = math.pi / 2 / 1.386 * max(t1, tr)
print(f"ell = 1.386: acceptance {acc:.4f}, times {t1:.4f}, {tr:.4f}, cost {cst:.4f} D^(1/4); D = 10^3: {cst * 1000**.25:.2f}, D = 10^6: {cst * 1e6**.25:.2f}")
# other durations are worse
for th in (1.4, 1.5, math.pi / 2, 1.65, 1.75):
    print(f"   Kh = {th:.3f}:", end=' ')
    def full(l):
        acc, _, tr = limit_times(l, th, n=301)
        # coordinate y' = y cos + xi sin on acceptance: second eigenfunction; times of y and y^2 through (I - B)^{-1}, B = (1 - a) + c A
        vk = math.sqrt(2) * l**2 / 12; c = math.cos(math.sqrt(2) * th); sd = abs(math.sin(math.sqrt(2) * th)); x = np.linspace(-9, 9, 301); dx = x[1] - x[0]
        w = np.exp(-x**2 / 2) / math.sqrt(2 * pi) * dx; mean = -vk + (x + vk) * c
        P = np.exp(-(x[None, :] - mean[:, None])**2 / (2 * sd**2)) / (sd * math.sqrt(2 * pi)) * dx
        A = P * np.minimum(1, np.exp(vk * (x[None, :] - x[:, None]))); a = A.sum(1); out = [tr]
        for cc in (math.cos(th), math.cos(th)**2):
            B = np.diag(1 - a) + cc * A; out.append(2 * w @ np.linalg.solve(np.eye(301) - B, np.ones(301)) - 1)
        return th / l * max(out)
    v = min((full(l), l) for l in np.arange(1.2, 1.7, .02)); print(f"best cost {v[0]:.4f} at ell = {v[1]:.2f}")

# 4. price without a test at a bias of one percent
h = math.sqrt(.06); lo, hi = 1e-9, 3.
for _ in range(100):
    mid = (lo + hi) / 2
    lo, hi = (lo, mid) if 2 * mid * math.tanh(mid / 2) > h * h else (mid, hi)
gd = 2 * math.atan(math.tanh(lo / 4))
for K in (6, 7):
    Th = 2 * K * gd; t2 = math.tanh(lo / 2); kap = -2 * t2**2 - lo * t2 * (1 - t2**2); al = math.acos(1 + kap)
    rs = (math.cos(Th), math.cos(Th)**2, math.cos(K * al)); print(f"h = {h:.4f}, pi/(2h) = {math.pi / 2 / h:.2f}, K = {K}: correlations {rs[0]:.4f} {rs[1]:.4f} {rs[2]:.4f}, cost {K * max((1 + r) / (1 - r) for r in rs):.3f}")
Th = 12 * gd; r = math.cos(Th); un = 6 * (1 + r) / (1 - r); print("equal prices at D =", (un / cst)**4)
