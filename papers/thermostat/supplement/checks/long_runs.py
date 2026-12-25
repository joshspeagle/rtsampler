"""Checks for the section on runs of any length (Online Appendix 2).

Loss with Cauchy errors, L_i(x) = log(1 + (x - t_i)^2) with t_i = +-1/2, which is not convex.
"""
import itertools
import math

import numpy as np

rng = np.random.default_rng(20261223)
count = 0


def ok(name, cond):
    global count
    assert cond, name
    count += 1
    print("ok", name)


# the inequality for the energy with the safeguard, a = c_2 / N, b = C / N, d = C delta
bad = 0
for _ in range(100000):
    a = 10 ** rng.uniform(-6, -1)
    b = a * 10 ** rng.uniform(-2, 2)
    d = a * rng.uniform(0, 0.25)
    V = 10 ** rng.uniform(-3, 6)
    inside = (1 + d) * ((1 - a) * V + b) + d
    outside = d * (V + 1)
    bound = (1 - a / 2) * V + 2 * b + a
    bad += not (max(inside, outside) <= bound * (1 + 1e-12))
ok("energy with the safeguard", bad == 0)

# the algorithm with the safeguard and the reference chain, same batches and refresh vectors
B, gam = 4, 0.7


def friction(e, h):
    """Friction for one coordinate, e has the shape (chains, B)."""
    Z = []
    for part in (e[:, : B // 2], e[:, B // 2:]):
        X = 2 * h**2 / (B * (B - 2)) * ((part - part.mean(1, keepdims=True)) ** 2).sum(1)
        Z.append(np.minimum(X, 1.5))
    return 1 - (Z[0] + Z[1]) / 4 - (Z[0] - Z[1]) ** 2 / 32


N = 10000
h, H = 1 / N, 0.96 * N
c = math.exp(-gam * h)
sg = math.sqrt(1 - c * c)
rho = N ** (-0.2)
n = 1000
score = lambda x, t: -2 * N * (x - t) / (1 + (x - t) ** 2)
x = np.zeros(n)
v = rng.normal(size=n)
xr, vr = x.copy(), v.copy()
acts = np.zeros(n)
far = []
second = []
for k in range(8 * N):
    t = np.where(rng.random((n, B)) < 0.5, 0.5, -0.5)
    xi = rng.normal(size=n)
    y = x + h / 2 * v
    g = score(y[:, None], t)
    w = friction(g, h) * v + h * g.mean(1)
    v = c * w + sg * xi
    x = y + h / 2 * w
    out = np.abs(x + h / 2 * v) > rho
    acts += out
    x[out], v[out] = 0.0, 0.0
    yr = xr + h / 2 * vr
    e = score(0.0, t)
    wr = friction(e, h) * vr + h * (e.mean(1) - H * yr)
    vr = c * wr + sg * xi
    xr = yr + h / 2 * wr
    if k >= 4 * N and k % (N // 4) == 0:
        far.append(np.mean(np.sqrt(N) * np.abs(x - xr) >= 0.1))
        second.append(np.mean(N * x * x))
print("   part of the runs with a distance of at least 0.1:", max(far), " safeguard used:", acts.sum())
ok("coupling with the reference chain", max(far) <= 0.1 and acts.sum() == 0)

# exact stationary second moments of the reference chain over the 16 possible batches
M = np.zeros((3, 3))
b0 = np.zeros(3)
for signs in itertools.product((0.5, -0.5), repeat=B):
    e = score(0.0, np.array(signs))[None, :]
    K, m1 = friction(e, h)[0], e.mean()
    # w = K v + h (m1 - H (x + h v / 2)), v' = c w + sg xi, x' = x + h v / 2 + h w / 2
    wx, wv, w0 = -h * H, K - h * h * H / 2, h * m1
    X = np.array([1 + h / 2 * wx, h / 2 + h / 2 * wv, h / 2 * w0])
    W = np.array([c * wx, c * wv, c * w0])
    for i, (P, Q) in enumerate(((X, X), (X, W), (W, W))):
        M[i] += np.array([P[0] * Q[0], P[0] * Q[1] + P[1] * Q[0], P[1] * Q[1]]) / 16
        b0[i] += P[2] * Q[2] / 16
b0[2] += sg * sg
stat = np.linalg.solve(np.eye(3) - M, b0)
ratio = np.mean(second) / (N * stat[0])
print("   N E x^2 of the runs / exact value of the reference chain:", ratio, " S H:", stat[0] * H)
ok("second moment", abs(ratio - 1) <= 0.1)
ok("bounds of the rule", 0.841 <= stat[0] * H <= 1.146)
print(count, "checks passed")
