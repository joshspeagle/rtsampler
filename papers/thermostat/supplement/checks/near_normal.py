"""Checks the section on posteriors close to a normal distribution in Online Appendix 2."""

import itertools
from math import exp, sqrt

import numpy as np

rng = np.random.default_rng(17)
count = 0


def ok(name: str, cond: bool) -> None:
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


cut = lambda m: (lambda s: (s[1] * np.minimum(s[0], 1.5)) @ s[1].T)(np.linalg.eigh(m))
least = lambda m: np.linalg.eigvalsh((m + m.T) / 2)[0]


def reference(H, eps, h, gam, B=4):
    """Batches of the reference chain: friction matrices, errors, C, W, r."""
    c = exp(-gam * h)
    Ks, ns, Cs, r = [], [], [], 0.0
    for i in itertools.product(range(len(eps)), repeat=B):
        er = eps[list(i)]
        X = [2 * h**2 / (B * (B - 2)) * (p - p.mean(0)).T @ (p - p.mean(0)) for p in (er[: B // 2], er[B // 2 :])]
        Y = [cut(m) for m in X]
        r += max(np.linalg.eigvalsh(X[0])[-1] - 1.5, 0)
        Cs.append(Y[0])
        Ks.append(np.eye(len(H)) - (Y[0] + Y[1]) / 4 - (Y[0] - Y[1]) @ (Y[0] - Y[1]) / 32)
        ns.append(er.mean(0))
    return c, Ks, ns, sum(Cs) / len(Cs), r / len(Ks)


# the comparison form: 0.8 G <= G1 <= 1.7 G and G1 - P G1 >= rho0 G + R[e] / 2
worst = 0.0
for _ in range(150):
    D = 2
    rot = np.linalg.qr(rng.normal(size=(D, D)))[0]
    H = rot @ np.diag([1, 10 ** rng.uniform(-3, 0)]) @ rot.T
    h, gam = rng.uniform(0.05, 0.4), 10 ** rng.uniform(-1.5, 0.2)
    eps = rng.normal(size=(3, D)) * 10 ** rng.uniform(-1, 1)
    eps -= eps.mean(0)
    c, Ks, ns, C, r = reference(H, eps, h, gam)
    if c < 0.5:
        continue
    I, O = np.eye(D), np.zeros((D, D))
    A = sum(Ks) / len(Ks)
    R = 2 * (I - A)
    W = sum((K - A) @ (K - A) for K in Ks) / len(Ks)
    V = np.linalg.inv(I - (R + h**2 * H) / 4)
    q = 1.94125
    zbar = min(1.5, np.linalg.eigvalsh(C)[-1])
    lam = np.linalg.eigvalsh(H)[0]
    chi = (1 - c) * (1 - c + 19 / 32 * zbar) / (h**2 * lam)
    k1 = 1 / (1 + chi)
    Hi = np.linalg.inv(H)
    G = np.block([[Hi, O], [O, V]])
    # cross term: p.(I - cA)p / (2h) - c p.(b - h a / 2), p = Hi a
    up = Hi @ (I - c * A) @ Hi / (2 * h) + c * h / 2 * Hi
    cr = np.block([[up, -c / 2 * Hi], [-c / 2 * Hi, O]])
    G1 = G + k1 * 0.8 * (1 - c) / h * cr
    E = np.block([h / 2 * I, c * I])
    PG1 = np.zeros((2 * D, 2 * D))
    for K in Ks:
        T = np.vstack([np.block([I, O]) - h * H @ E, h / 2 * np.block([I, O]) + (K - h**2 / 2 * H) @ E])
        PG1 += T.T @ G1 @ T / len(Ks)
    rho0 = 0.35 * (1 - c**2) / (1 + chi)
    root = np.linalg.inv(np.linalg.cholesky(G)).T
    worst = min(worst, least(root.T @ (G1 - 0.8 * G) @ root), least(root.T @ (1.7 * G - G1) @ root))
    worst = min(worst, least(root.T @ (G1 - PG1 - rho0 * G - E.T @ R @ E / 2) @ root))
    worst = min(worst, least(R / 2 - W / (1 - q / 4)))
    Z = h**2 * sum(np.outer(n, n) for n in ns) / len(ns)
    worst = min(worst, least(I - A - (Z - r * I) / 2))
ok("comparison form", worst > -1e-9)
ok("constants of the sizes", sqrt(6) <= 2.5 and sqrt(3 * 1.08) <= 1.9 and sqrt(3) <= 1.8 and 1.08 * 2 <= 2.16)


# two inequalities for the truncated square
u, w = rng.exponential(2, (2, 100000))
J = rng.exponential(2, 100000)
phi = lambda t: t**2 - np.maximum(t - J, 0) ** 2
ok("truncated square", bool(np.all(phi(w) <= phi(u) + 2 * np.minimum(u, J) * (w - u) + (w - u) ** 2 + 1e-9)))
ok("truncated square, decrease", bool(np.all((phi(w) <= phi(u) - np.minimum(u, J) * (u - w) + 1e-9)[w <= u])))


# drift of the truncated energy for a loss that is not quadratic
def constants(D, B, h, gam, e_max, alpha):
    """nu1 and Upsilon."""
    c = exp(-gam * h)
    nu1 = h**2 * e_max**2 / B
    return c, nu1, 49 * nu1 + 11.4 * (1 - c**2) * D


D, B = 1, 4
bad = 0.0
pts, wts = np.polynomial.hermite_e.hermegauss(40)
wts = wts / wts.sum()
used = 0
while used < 60:
    h, gam = rng.uniform(0.02, 0.4), 10 ** rng.uniform(-1.5, 1)
    e0 = rng.uniform(0.2, 1.2) / h
    k = 0.02
    # hypotheses of the proposition: c >= 1/2 and h^2 M <= 1 - c with M = 1 + k
    if exp(-gam * h) < 0.5 or h**2 * (1 + k) > 1 - exp(-gam * h):
        continue
    used += 1
    loss = lambda y: 0.5 * y**2 + k * np.log(np.cosh(y))  # convex, L(0) = 0
    score = lambda y: -y - k * np.tanh(y)
    err = np.array([-1.0, 1.0]) * e0
    amp = lambda y: 1 + 0.02 * np.tanh(y)
    e_max = e0 * 1.02
    c, nu1, ups = constants(D, B, h, gam, e_max, 0)
    fr, nn = [], []
    for i in itertools.product(range(2), repeat=B):
        er = err[list(i)]
        fr.append(er)
        nn.append(er.mean())
    var = lambda er, y: [min(1.5, 2 * h**2 / (B * (B - 2)) * (((p - p.mean()) * amp(y)) ** 2).sum()) for p in (er[:2], er[2:])]
    fric = lambda er, y: 1 - sum(var(er, y)) / 4 - (var(er, y)[0] - var(er, y)[1]) ** 2 / 32
    alpha = 1 - np.mean([fric(er, 0.0) for er in fr])
    delta = 11 * h**2 * e_max * (0.02 * e0) / (8 * (B - 2))
    assert delta <= 0.4 * alpha  # follows from eta <= 1/7 in the proposition
    kap = (1 + c) / 4
    kc = kap * (1 + (1 - c**2) / 4)
    for _ in range(20):
        y, v = rng.normal(size=2) * 10 ** rng.uniform(-1, 1.5)
        J = 10 ** rng.uniform(-1, 3)
        phi1 = lambda t: t**2 - np.maximum(t - J, 0) ** 2
        en = loss(y) + kc * v**2
        mean = 0.0
        for er in fr:
            vp = fric(er, y) * v + h * (score(y) + er.mean() * amp(y))
            vn = c * vp + sqrt(1 - c**2) * pts
            yn = y + h / 2 * vp + h / 2 * vn
            mean += (wts * phi1(loss(yn) + kc * vn**2)).sum() / len(fr)
        rhs = phi1(en) - 3 / 32 * (1 - c**2 + alpha) * min(en, J) * v**2 + ups * en + 1.5 * h**2 * e_max**2 * nu1 + ups**2 / 45
        bad = min(bad, (rhs - mean) / (1 + abs(mean)))
ok("drift of the truncated energy in 60 cases that satisfy the hypotheses", bad > -1e-9)

# size of eta in an example: D = 1, H = 1, h = 0.4, gamma = 0.7, Z = 0.3, errors that do not change
h, gam, Zz = 0.4, 0.7, 0.3
c = exp(-gam * h)
alpha = Zz / 2
chi = (1 - c) * (1 - c + 19 / 32 * Zz) / h**2
rho0 = 0.35 * (1 - c**2) / (1 + chi)
eta = lambda e: 2.1 * h * e / (2 * sqrt(rho0 * alpha)) + (1.9 * h * e) * (2 + 4 * sqrt(Zz) + 1.9 * h * e) / alpha
lo = max(e for e in np.linspace(0, 0.05, 5001) if eta(e) <= 1 / 7)
print(f"   largest relative error of the score with eta <= 1/7 in the example: {lo:.4f}")
ok("example: 0.0057", 0.0057 <= lo < 0.0058)
print(count, "checks passed")
