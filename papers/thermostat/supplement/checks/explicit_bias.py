"""Checks for the section on the bias at a given step (Online Appendix 2)."""
import math

import numpy as np
import sympy as sp

rng = np.random.default_rng(20261223)
count = 0


def ok(name, cond):
    global count
    assert cond, name
    count += 1
    print("ok", name)


def form(d, u, kap, c, hb):
    eta = 1 - c
    return np.sum((1 - c * kap) * (d + hb * kap / (1 - c * kap) * u) ** 2 + 3 * hb**2 / eta * u**2)


# the two bounds of the form and the difference of the positions
bad = 0
for _ in range(20000):
    D = 3
    c = rng.uniform(0.01, 0.99)
    h = 1.0
    hb = h / 2 * (1 + c)
    k0 = rng.uniform(0, 1)
    kap = rng.uniform(k0, 1, D)
    d, u = rng.normal(size=D) * 10 ** rng.uniform(-2, 2), rng.normal(size=D) * 10 ** rng.uniform(-2, 2)
    N = form(d, u, kap, c, hb)
    eta = 1 - c
    bad += not (0.75 * eta * d @ d <= N * (1 + 1e-12))
    bad += not (3 * hb**2 / eta * u @ u <= N * (1 + 1e-12))
    bad += not (N <= (9 / 8 * (1 - c * k0) * d @ d + 12 * hb**2 / eta * u @ u) * (1 + 1e-12))
    e = d - h / 2 * u
    bad += not (e @ e <= 10 / (3 * eta) * N * (1 + 1e-12))
ok("bounds of the form", bad == 0)

# one step: random admissible cases with p = K'u for a random friction and finite laws
worst = -np.inf
for _ in range(4000):
    D = 2
    lam = 1.0
    Lam = 10 ** rng.uniform(0, 1.5)
    h = 10 ** rng.uniform(-2.5, -0.8) / math.sqrt(Lam)
    c = rng.uniform(0, 1 - 5 * h * math.sqrt(Lam))
    eta, hb = 1 - c, h / 2 * (1 + c)
    k0 = rng.uniform(0.3, 1)
    kap = np.array([k0, rng.uniform(k0, 1)])
    chi = rng.uniform(0, 1) * h * math.sqrt(lam / 128)
    ls = rng.uniform(0, 1) * math.sqrt(eta * lam / 360) / h
    q = np.linalg.qr(rng.normal(size=(D, D)))[0]
    Hbar = q @ np.diag(rng.uniform(lam, Lam, D)) @ q.T
    d = rng.normal(size=D)
    u = rng.normal(size=D) * 10 ** rng.uniform(-2, 2) * math.sqrt(lam)
    a = -Hbar @ d
    # friction: mean near K, symmetric between 0 and I, two values
    pert = rng.normal(size=(D, D))
    pert = (pert + pert.T) / 2
    pert *= chi / np.linalg.norm(pert, 2)
    mean = np.diag(kap) + pert
    ev = np.linalg.eigvalsh(mean)
    if ev[0] < 0 or ev[1] > 1:
        continue
    r = min(ev[0], 1 - ev[1]) * rng.uniform(0, 1)
    s2 = rng.normal(size=(D, D))
    s2 = (s2 + s2.T) / 2
    s2 *= r / np.linalg.norm(s2, 2)
    G = rng.uniform(0, 1) * lam
    V = rng.uniform(0, 1) * h**2
    g = rng.normal(size=D)
    g *= G * np.linalg.norm(d) / np.linalg.norm(g)
    f = rng.normal(size=D)
    f *= math.sqrt((G**2 + 2 * h**2 * ls**2) * d @ d + V) / np.linalg.norm(f)
    tot = 0.0
    for e1 in (-1, 1):
        for e2 in (-1, 1):
            w = (mean + e1 * s2) @ u + g + e2 * f + h * a
            tot += form(d + hb * w, c * w, kap, c, hb) / 4
    rate = 2 * hb * h * lam / (5 * (1 - c * k0))
    assert rate <= eta / 60 * (1 + 1e-12)
    bound = (1 - rate) * form(d, u, kap, c, hb) + 18 * hb * G**2 / (h * lam) * d @ d + 36 * hb**2 / eta * V
    worst = max(worst, tot / bound)
print("   largest quotient of the two sides", worst)
ok("one coupled step", worst <= 1)

# the third condition on the noise gives the bound for the weight
bad = 0
for _ in range(20000):
    D = int(rng.integers(1, 200))
    B = 2 * int(rng.integers(2, 60))
    lam = 1.0
    Lam = 10 ** rng.uniform(0, 3)
    h = 10 ** rng.uniform(-4, -0.75) / math.sqrt(Lam)
    c = rng.uniform(0, 1 - 5 * h * math.sqrt(Lam))
    eta, hb = 1 - c, h / 2 * (1 + c)
    eb = 10 ** rng.uniform(-1, 4)
    ell = math.sqrt((B - 2) ** 2 * lam**2 / (4 * h**2 * eb**2 * (1452 * eb**2 / Lam + 10890 * D)))
    LK = 11 / 16 * 2 * h**2 * eb * ell / (B - 2)
    CE = (1 + 4 / (1 - c**2)) * h**2 * eb**2 + 1.5 * (1 - c**2) * D
    rate = 2 * hb * h * lam / (5 * eta)
    th = rate / (4 * CE)
    bad += not (24 / (eta * lam) * LK**2 <= th * (1 - c**2) / 32 * (1 + 1e-12))
    bad += not (th <= 1 / (360 * D) and 64 * th * h**2 * eb**2 <= 1 - c**2)
    bad += not (2 / (9 * h) * LK * math.sqrt(Lam) * D <= Lam * math.sqrt(Lam * D) / 680)
    bad += not (3 / 8 * rate >= 3 * h * lam / (40 * (-math.log(c) / h if c > 0 else np.inf)))
ok("weight and last term of Q", bad == 0)

# the numbers of the theorem
t0 = 51 / 32
Lx1, Lx2, Lv = 2.445, 31 / 16, 253 / 40
assert Lx1**2 >= 15 / 4 * t0 and Lx2**2 >= 15 / 4 and Lv**2 >= 40
A1, G1 = 5 * t0 * (2 * Lx1 + Lv), 5 * t0 * Lx1 / 6
A2, G2 = 7 / 5 * 5 * (2 * Lx2 + Lv), 7 / 5 * 5 * Lx2 / 6
assert A1 <= 89.4 and G1 <= 3.25 and A2 <= 71.4 + 1e-12 and G2 <= 2.27
rows = [(A1 / 15 + G1, 0.4 * A1, 0.6 * A1, 0.0, 14 * A1), (A2 * (1 / 3 + 1 / 680) / 5 + G2, 0.4 * A2, 0.6 * A2, 0.2 * A2, 14 * A2)]
print("   constants", [tuple(round(v, 3) for v in r) for r in rows])
ok("constants of the theorem", all(v <= b for r in rows for v, b in zip(r, (10, 36, 54, 15, 1260))))
ok("factor 7/5", max(math.exp(1 / 24) / (1 - math.exp(-0.375 * x)) * x / 2 for x in np.linspace(1e-6, 1 / 60, 200)) <= 7 / 5)
ok("sum of the constants of one batch", 0.5 * 1.19 + 9 / 4 * math.sqrt(3) + 45 / 8 * 1.295 <= 12)
ok("matrix M", 1 / 6 + 1 / 8 + (19 / 16) ** 2 / 4 <= 0.645 and math.sqrt(0.645 * 35 / 16) <= 1.19 and (19 / 16) ** 1.5 <= 1.295)

# the example with exact gradients
h, l, x, v = sp.symbols("h l x v", positive=True)
y = x + h * v / 2
w = v - h * l * y
xp = y + h * w / 2
a = l / (1 - l * h**2 / 4)
ok("preserved form", sp.simplify(a * xp**2 + w**2 - a * x**2 - v**2) == 0)
r = sp.symbols("r")
ok("quartic", sp.expand(r - sp.Rational(7, 8) * r**2 + sp.Rational(343, 3456) * r**4 - sp.Rational(343, 3456) * r * (r - sp.Rational(12, 7)) ** 2 * (r + sp.Rational(24, 7))) == 0)
ok("one fourteenth", sp.Rational(7, 8) - 3 * sp.Rational(343, 3456) == sp.Rational(665, 1152) and sp.Rational(665, 8 * 1152) >= sp.Rational(1, 14))

# the bound divided by the bias in this example is about 80 g / sqrt(l), and the condition on the step
D, g_, l_ = 10**5, 6.0, 1.0
h_ = 0.5 * (1 / (5 * math.sqrt(l_)) - 1 / g_)
mean_norm = math.sqrt(2) * math.exp(math.lgamma((D + 1) / 2) - math.lgamma(D / 2))
bias = (math.sqrt(1 / l_) - math.sqrt(1 / l_ - h_**2 / 4)) * mean_norm
ok("the bound is about 80 g / sqrt(l) times the bias", abs(h_**2 * 10 * g_ * l_ * math.sqrt(D) / l_ / bias / (80 * g_ / math.sqrt(l_)) - 1) < 1e-3)
u1, u2 = rng.random(10**4), rng.random(10**4)
Lam_ = 10 ** (4 * u1 - 2)
gam_ = 5 * np.sqrt(Lam_) * (1 + 3 * u2 + 1e-6)
step = rng.random(10**4) * (1 / (5 * np.sqrt(Lam_)) - 1 / gam_)
ok("range of the step", bool(np.all(5 * step * np.sqrt(Lam_) <= -np.expm1(-gam_ * step) + 1e-14)))

# friction and noise of one batch in one dimension: the error is of the third order
eps = np.array([2.0, -0.5, -1.5])
B = 4
nodes, wts = np.polynomial.hermite_e.hermegauss(160)
wts = wts / wts.sum()


def gap(hh, phi):
    tot = 0.0
    for idx in np.ndindex(3, 3, 3, 3):
        e = eps[list(idx)]
        n = e.mean()
        X = [min(1.5, 2 * hh**2 / (B * (B - 2)) * np.sum((p - p.mean()) ** 2)) for p in (e[:2], e[2:])]
        K = 1 - (X[0] + X[1]) / 4 - (X[0] - X[1]) ** 2 / 32
        tot += np.sum(wts * phi(K * nodes + hh * n)) / 81
    return tot - np.sum(wts * phi(nodes))


vals = [gap(hh, np.tanh) / hh**3 for hh in (0.2, 0.1, 0.05)]
s4 = (np.mean(eps**4) / (B - 2) ** 2) ** 0.25
print("   error divided by (h sigma)^3", [v / s4**3 for v in vals])
ok("order three", max(abs(v) for v in vals) <= 12 * s4**3)
print(count, "checks passed")
