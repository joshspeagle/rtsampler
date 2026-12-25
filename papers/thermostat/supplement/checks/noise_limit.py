"""Checks the section on noise limits for an estimated friction and on the autocorrelation in Online Appendix 2."""

import itertools
from math import exp, log

import numpy as np

rng = np.random.default_rng(14)
count = 0


def ok(name: str, cond: bool) -> None:
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


def state_map(H, K, n, h, c):
    """One step as an affine map of (x, v) for the target N(0, H^{-1}); matrix and shift."""
    I, O = np.eye(len(H)), np.zeros_like(H)
    half = np.block([[I, h / 2 * I], [O, I]])
    kick = np.block([[I, O], [-h * H, K]])
    drift = np.block([[I, h / 2 * I], [O, c * I]])
    return drift @ kick @ half, np.concatenate([h**2 / 2 * n, c * h * n])


def limit(maps, ref):
    """Fixed point of the second moments for equally likely affine maps with mean zero shifts."""
    k = len(ref)
    lin = sum(np.kron(M, M) for M, _ in maps) / len(maps)
    con = sum(np.outer(f, f) for _, f in maps) / len(maps) + ref
    return np.linalg.solve(np.eye(k * k) - lin, con.reshape(-1)).reshape(k, k)


def least(m):
    return np.linalg.eigvalsh((m + m.T) / 2)[0]


root = lambda m: np.linalg.cholesky(m + 1e-300 * np.eye(len(m)))
worst, done = 0.0, 0
while done < 200:
    D = 2
    rot = np.linalg.qr(rng.normal(size=(D, D)))[0]
    H = rot @ np.diag([1, rng.uniform(0.05, 1)]) @ rot.T
    h, c = rng.uniform(0.1, 1.2), rng.uniform(0, 0.98)
    nb = 4
    Zb = []
    for _ in range(nb):
        a = rng.normal(size=(D, rng.integers(1, 3))) * rng.uniform(0.1, 1.0)
        Zb.append(a @ a.T)
    Z = sum(Zb) / nb
    zeta = max(np.linalg.eigvals(np.linalg.solve(Z, sum((m - Z) @ (m - Z) for m in Zb) / nb)).real)
    q = np.linalg.eigvalsh(Z + h**2 * H)[-1]
    if q + zeta >= 4:
        continue
    r = root(Z) / h  # errors +- sqrt(D) r_i, independent of the estimate, covariance Z / h^2
    maps = [state_map(H, np.eye(D) - m / 2, s * np.sqrt(D) * r[:, i], h, c) for m in Zb for i in range(D) for s in (-1, 1)]
    ref = np.zeros((2 * D, 2 * D))
    ref[D:, D:] = (1 - c**2) * np.eye(D)
    S = limit(maps, ref)[:D, :D]
    a = 1 / (1 - zeta / (4 - q))
    Hi = np.linalg.inv(H)
    worst = min(worst, least(a * Hi - S) / a, least(S - (1 - q / 4) * Hi))
    done += 1
ok("band of the noise limit in 200 random cases", worst > -1e-9)

# increments of the martingale in part (iii)
gap = 0.0
for _ in range(50):
    D = 3
    m = rng.normal(size=(D, D))
    H = m @ m.T
    m = rng.normal(size=(D, D))
    Z = m @ m.T
    m = rng.normal(size=(D, D))
    Zh = m + m.T
    h = rng.uniform(0.1, 1)
    x, v, n, w = rng.normal(size=(4, D))
    y = x + h / 2 * v
    v1 = (np.eye(D) - Zh / 2) @ v - h * H @ y + h * n
    x1 = y + h / 2 * v1
    e = np.linalg.solve(H, w)
    lin = lambda x_, v_: Z @ e @ x_ / (2 * h) + (e - Z @ e / 4) @ v_
    inc = h * w @ y + lin(x1, v1) - lin(x, v)
    gap = max(gap, abs(inc - (h * e @ n - (Zh - Z) @ e @ v / 2)) / (1 + abs(inc)))
ok("increment of the martingale", gap < 1e-9)
ok("example: factors 0.86 and 1.14", abs(1 / (1 - 0.4 / 3.44) - 1.1316) < 1e-3 and 1 - 0.56 / 4 == 0.86)

# memory: exact autocorrelations of linear functions
B = 4
cut = lambda m: (lambda s: (s[1] * np.minimum(s[0], 1.5)) @ s[1].T)(np.linalg.eigh(m))
ratio = 0.0
for _ in range(40):
    D = 2
    rot = np.linalg.qr(rng.normal(size=(D, D)))[0]
    H = rot @ np.diag([1, 10 ** rng.uniform(-3, 0)]) @ rot.T
    h, gam = rng.uniform(0.05, 0.4), 10 ** rng.uniform(-1.5, 1)
    eps = rng.normal(size=(3, D)) * 10 ** rng.uniform(-1, 1)
    eps -= eps.mean(0)
    c = exp(-gam * h)
    maps, xs, exc = [], [], 0.0
    for i in itertools.product(range(3), repeat=B):
        er = eps[list(i)]
        X = [2 * h**2 / (B * (B - 2)) * (p - p.mean(0)).T @ (p - p.mean(0)) for p in (er[:2], er[2:])]
        Y = [cut(m) for m in X]
        xs.append(Y[0])
        exc += max(np.linalg.eigvalsh(X[0])[-1] - 1.5, 0)
        maps.append(state_map(H, np.eye(D) - (Y[0] + Y[1]) / 4 - (Y[0] - Y[1]) @ (Y[0] - Y[1]) / 32, er.mean(0), h, c))
    exc /= len(maps)
    zbar = min(1.5, np.linalg.eigvalsh(sum(xs) / len(xs))[-1])
    lam = np.linalg.eigvalsh(H)[0]
    chi = (1 - c) * (1 - c + 19 / 32 * zbar) / (h**2 * lam)
    nu = (1 - c**2) / (4.375 + 2.5 * chi)
    q = 19 / 16 * zbar + 0.16
    Gp = 361 / 256 / (1 - q / 4) - 1
    tau = max(1 / (1 - 3 / 16 * Gp), 1 + exc / (4 * (1 - q / 4) ** 2 * np.tanh(gam * h / 2)))
    taup = min(1 - q / 4, 0.94)
    ref = np.zeros((2 * D, 2 * D))
    ref[D:, D:] = (1 - c**2) * np.eye(D)
    Gam = limit(maps, ref)
    M = sum(m for m, _ in maps) / len(maps)
    w = rng.normal(size=D)
    f = np.concatenate([w, np.zeros(D)])
    total, vec = 1.0, f.copy()
    for k in range(int(12 / nu)):
        vec = M.T @ vec
        total += 2 * abs(vec @ Gam @ f) / (f @ Gam @ f)
    bound = 3 + 4 / nu + 2 / nu * log(5 * tau * (1.1 + 0.4 * chi) / (3 * taup))
    ratio = max(ratio, total / bound)
print(f"   largest ratio of the sum of the autocorrelations to its bound: {ratio:.3f}")
ok("bound for the autocorrelations", ratio <= 1)
# size of 1 / nu for a small friction
dev = 0.0
for gh, zb, hl in itertools.product((0.005, 0.02), (0.1, 0.5, 1.5), (1e-4, 1e-2, 0.16)):
    c = exp(-gh)
    nu = (1 - c * c) / (4.375 + 2.5 * (1 - c) * (1 - c + 19 / 32 * zb) / hl)
    dev = max(dev, abs(nu * (2.2 / gh + (1.25 * gh + 0.74 * zb) / hl) - 1))
ok("size of 1 / nu for a small friction", dev < 0.02)
print(count, "checks passed")
