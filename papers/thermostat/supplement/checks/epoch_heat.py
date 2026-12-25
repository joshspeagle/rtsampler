"""Checks the subsection on epochs of a fixed duration in section S7 of Online Appendix 1."""

import itertools
from math import exp, sqrt

import numpy as np
from scipy.integrate import quad

count = 0


def ok(name: str, cond: bool) -> None:
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


def step(h: float, gam: float) -> tuple[np.ndarray, np.ndarray]:
    """Matrix and response vector of one plain step for the target N(0, 1)."""
    c = exp(-gam * h)
    return np.array([[1 - h**2 / 2, h - h**3 / 4], [-c * h, c * (1 - h**2 / 2)]]), np.array([h / 2, c])


# the step itself
rng = np.random.default_rng(7)
h, gam = 0.31, 0.8
M, be = step(h, gam)
x, v, n = rng.normal(size=3)
y = x + h / 2 * v
vp = v + h * (-y + n)
ok("matrix of the step", np.allclose([y + h / 2 * vp, exp(-gam * h) * vp], M @ [x, v] + h * n * be))

# exact stationary part of the errors for shuffled epochs, all orders of the data
for N, B in ((4, 1), (6, 2), (6, 1)):
    eps = rng.normal(size=N)
    eps -= eps.mean()
    m = N // B
    ord_ = np.array(list(itertools.permutations(range(N))))
    ns = eps[ord_].reshape(len(ord_), m, B).mean(2)  # errors of the m steps, all orders
    parts = [np.zeros((len(ord_), 2))]
    for j in range(m):
        parts.append(parts[-1] @ M.T + h * ns[:, [j]] * be)
    pw = [np.linalg.matrix_power(M, j) for j in range(m + 1)]
    Q = np.einsum("ki,kj->ij", parts[m], parts[m]) / len(ord_)
    P = np.linalg.solve(np.eye(4) - np.kron(pw[m], pw[m]), Q.reshape(-1)).reshape(2, 2)
    exact = [(pw[j] @ P @ pw[j].T + np.einsum("ki,kj->ij", parts[j], parts[j]) / len(ord_))[0, 0] for j in range(1, m + 1)]
    K = 400
    g = np.array([(np.linalg.matrix_power(M, i) @ be)[0] for i in range(K)])
    lag = np.abs(np.subtract.outer(np.arange(K), np.arange(K)))
    s2 = (eps**2).mean() / B
    form = N / (N - 1) * h**2 * s2 * ((g**2).sum() - (np.maximum(m - lag, 0) * np.outer(g, g)).sum() / m**2)
    pad = np.concatenate([np.zeros(m), g])
    single = [N / (N - 1) * h**2 * s2 * ((g**2).sum() - sum(pad[j + l * m : j + (l + 1) * m].sum() ** 2 for l in range((K - j) // m)) / m) for j in range(1, m + 1)]
    ok(f"N = {N}, B = {B}: variance after every step of an epoch", np.allclose(single, exact, rtol=1e-10))
    ok(f"N = {N}, B = {B}: average over the steps", abs(form / np.mean(exact) - 1) < 1e-10)
    r = [(g[: K - d] * g[d:]).sum() / (g**2).sum() for d in range(m)]
    frac = (N - B) / (N - 1) * (1 - 2 / (m * (m - 1)) * sum((m - d) * r[d] for d in range(1, m)))
    ok(f"N = {N}, B = {B}: exact fraction", abs(frac * h**2 * s2 * (g**2).sum() / np.mean(exact) - 1) < 1e-10)

# the identity for the refresh, and the recursion for means over m consecutive steps, from a start that is not stationary
for h, gam in ((0.31, 0.8), (1.9, 0.3), (0.05, 4.0)):
    M, be = step(h, gam)
    c2 = exp(-2 * gam * h)
    S = np.diag([1 - h**2 / 4, 1])
    ok(f"h = {h}, gamma = {gam}: fixed point for full scores", np.allclose(S, M @ S @ M.T + (1 - c2) * np.diag([0, 1]), atol=1e-13))
    ok(f"h = {h}, gamma = {gam}: stable", max(abs(np.linalg.eigvals(M))) < 1)
    N, B = 6, 2
    m = N // B
    eps = rng.normal(size=N)
    eps -= eps.mean()
    ord_ = np.array(list(itertools.permutations(range(N))))
    ns = eps[ord_].reshape(len(ord_), m, B).mean(2)
    s2 = (eps**2).mean()
    al, bet = (N - B) / (N - 1) * s2 / B, s2 / (N - 1)
    ok("alpha and beta", np.allclose(ns.T @ ns / len(ord_), (al + bet) * np.eye(m) - bet) and abs(al - (m - 1) * bet) < 1e-14)
    parts = [np.zeros((len(ord_), 2))]
    for j in range(m):
        parts.append(parts[-1] @ M.T + h * ns[:, [j]] * be)
    inner = [p.T @ p / len(ord_) for p in parts]
    K = 60000 if h < 0.1 else 3000
    P = np.array([[3.0, -1.0], [-1.0, 2.0]])
    covs = []  # second moments of z after every step
    for _ in range(K // m):
        A, T = P, np.zeros((2, 2))
        for j in range(m):
            covs.append(A + inner[j])
            A = M @ A @ M.T + (1 - c2) * np.diag([0, 1])
        P = A + inner[m]
    covs = np.array(covs)
    mean = np.stack([covs[k : k + m].mean(0) for k in range(12)])
    good = True
    for l in rng.normal(size=(5, 2)):
        gl = [l @ np.linalg.matrix_power(M, d) @ be * h for d in range(m)]
        gain = (1 - c2) * l[1] ** 2 + al * gl[0] ** 2 - 2 * bet / m * sum((m - d) * gl[0] * gl[d] for d in range(1, m))
        for k in range(11):
            good &= abs(l @ mean[k + 1] @ l - (l @ M) @ mean[k] @ (l @ M) - gain) < 1e-10
    ok("recursion for the means over m steps", bool(good))
    g, z = np.zeros(K), be * h
    for i in range(K):
        g[i], z = z[0], M @ z
    r = [(g[: K - d] * g[d:]).sum() / (g**2).sum() for d in range(m)]
    heat = s2 / B * (g**2).sum()
    frac = (N - B) / (N - 1) * (1 - 2 / (m * (m - 1)) * sum((m - d) * r[d] for d in range(1, m)))
    ok("limit of the means over m steps", abs(covs[-m:, 0, 0].mean() - (1 - h**2 / 4 + frac * heat)) < 1e-9)

# the limit
for gam, tau in ((0.7, 1.0), (0.7, 5.0), (2.5, 3.0)):
    w = np.emath.sqrt(1 - gam**2 / 4)
    rho = lambda t: (np.exp(-gam * t / 2) * (np.cos(w * t) + gam / (2 * w) * np.sin(w * t))).real
    gf = lambda t: (np.exp(-gam * t / 2) * np.sin(w * t) / w).real
    R0 = quad(lambda r: gf(r) ** 2, 0, 60, limit=400)[0]
    R1 = quad(lambda r: gf(r) * gf(r + 0.9), 0, 60, limit=400)[0]
    assert abs(R0 - 1 / (2 * gam)) < 1e-9 and abs(R1 / R0 - rho(0.9)) < 1e-8
    limit = 1 - 2 / tau**2 * quad(lambda t: (tau - t) * rho(t), 0, tau)[0]
    err = []
    for m in (100, 200, 400):
        h = tau / m
        M, be = step(h, gam)
        K = int(40 / min(gam / 2, (gam / 2 - sqrt(max(gam**2 / 4 - 1, 0))).real) / h) if gam < 2 else int(60 / (gam / 2 - sqrt(gam**2 / 4 - 1)) / h)
        g, z = np.zeros(K), be
        for i in range(K):
            g[i], z = z[0], M @ z
        cs = np.concatenate([[0], np.cumsum(np.concatenate([np.zeros(m - 1), g, np.zeros(m)]))])
        win = ((cs[m:] - cs[:-m]) ** 2).sum()
        err.append(1 - win / m**2 / (g**2).sum() - limit)
    print(f"   gamma = {gam}, tau = {tau}: fraction {limit:.4f}, errors", [f"{e:.1e}" for e in err])
    ok(f"limit of the fraction for gamma = {gam}, tau = {tau}", abs(err[-1]) < 0.01 and abs(err[-1]) < 0.6 * abs(err[-2]))
for gam in (0.7, 2.5):
    w = np.emath.sqrt(1 - gam**2 / 4)
    rho = lambda t: (np.exp(-gam * t / 2) * (np.cos(w * t) + gam / (2 * w) * np.sin(w * t))).real
    frac = lambda tau: 1 - 2 / tau**2 * quad(lambda t: (tau - t) * rho(t), 0, tau, limit=2000)[0]
    far = []
    for h in (0.02, 0.01, 0.005):
        M, be = step(h, gam)
        Y, z, zs = np.zeros((2, 2)), be * h, []
        for i in range(int(60 / h)):
            Y += np.outer(z, z) / h
            z = M @ z
        big = max(abs((np.linalg.matrix_power(M, d) @ Y)[0, 0] / Y[0, 0] - rho(d * h)) for d in range(0, int(4 / h), 7))
        far.append((abs(Y - np.eye(2) / (2 * gam)).max(), big))
    print(f"   gamma = {gam}: distance of Y from I / (2 gamma) and of r_d from rho", [f"{a:.1e} {b:.1e}" for a, b in far])
    ok("Y and r_d converge", all(far[i + 1][k] < 0.6 * far[i][k] for i in range(2) for k in range(2)))
    ok("short epochs", all(abs(frac(t) - t**2 / 12) < t**3 for t in (0.05, 0.1, 0.2)))
    ok("long epochs", all(abs(frac(t) - 1 + 2 * gam / t) < 20 / t**2 for t in (30, 100, 300)))
# the bound for every duration and friction, and the unit of time on other normal targets
for gam in (0.05, 0.7, 2.5, 6.0):
    w = np.emath.sqrt(1 - gam**2 / 4)
    rho = lambda t: (np.exp(-gam * t / 2) * (np.cos(w * t) + gam / (2 * w) * np.sin(w * t))).real
    t = np.linspace(0, 40, 4001)
    ok(f"gamma = {gam}: 1 - t^2 / 2 <= rho <= 1", bool(np.all(rho(t) <= 1 + 1e-12) and np.all(rho(t) >= 1 - t**2 / 2 - 1e-12)))
    taus = np.geomspace(0.05, 60, 25)
    q = np.array([1 - 2 / a**2 * quad(lambda t: (a - t) * rho(t), 0, a, limit=2000)[0] for a in taus])
    ok(f"gamma = {gam}: fraction at most tau^2 / 12", bool(np.all(q <= taus**2 / 12 + 1e-10)))
for h, gam, sig in ((0.31, 0.8, 0.4), (0.9, 0.2, 3.0)):
    c, T = exp(-gam * h), np.diag([1 / sig, 1])
    drift = np.array([[1, h / 2], [0, 1]])
    full = np.diag([1, c]) @ drift @ np.array([[1, 0], [-h / sig**2, 1]]) @ drift
    resp = np.diag([1, c]) @ drift @ np.array([0, h])
    M, be = step(h / sig, gam * sig)
    ok(f"sigma = {sig}: the step on another target", np.allclose(T @ full @ np.linalg.inv(T), M) and np.allclose(T @ resp, h / sig * be * sig))
print(count, "checks passed")
