"""Checks for the section on errors of linear growth (Online Appendix 2)."""
import math

import numpy as np

rng = np.random.default_rng(20261223)
count = 0


def ok(name, cond):
    global count
    assert cond, name
    count += 1
    print("ok", name)


def friction(e, h, B):
    """Friction matrix of the two halves for the errors e (B x D)."""
    out = []
    for part in (e[: B // 2], e[B // 2:]):
        c = part - part.mean(0)
        X = 2 * h**2 / (B * (B - 2)) * c.T @ c
        lam, Q = np.linalg.eigh(X)
        out.append(Q @ np.diag(np.minimum(lam, 1.5)) @ Q.T)
    diff = out[0] - out[1]
    return np.eye(e.shape[1]) - (out[0] + out[1]) / 4 - diff @ diff / 32


# the friction inequality
delta = 23 / 128
bad = 0
for _ in range(20000):
    B, D = 2 * int(rng.integers(2, 6)), int(rng.integers(1, 5))
    h = 10 ** rng.uniform(-3, 1)
    y2 = 10 ** rng.uniform(-2, 4)
    size = (1 + math.sqrt(y2)) * rng.uniform(0, 1, (B, 1)) ** 0.3
    e = rng.normal(size=(B, D))
    e = size * e / np.linalg.norm(e, axis=1, keepdims=True)
    v = rng.normal(size=D)
    hv = v - friction(e, h, B) @ v
    q = v @ hv
    bad += not (hv @ hv <= (1 - delta) * q * (1 + 1e-10) + 1e-14)
    bad += not (hv @ hv <= 35 / 64 * h**2 * (1 + y2) * q * (1 + 1e-10) + 1e-14)
ok("friction", bad == 0)

# the change of the energy in one step, for L(y) = |y|^2 / 2, alpha = 1, zeta = 0
gam, eps = 1.0, 1e-4
g1 = delta**2 * gam / 12
worst = -np.inf
for _ in range(200000):
    D, B = 2, 4
    h = 10 ** rng.uniform(-5, -3)
    c = math.exp(-gam * h)
    sg = math.sqrt(1 - c * c)
    y = rng.normal(size=D) * 10 ** rng.uniform(-2, 6)
    v = rng.normal(size=D) * 10 ** rng.uniform(-2, 6)
    xi = rng.normal(size=D)
    e = rng.normal(size=(B, D))
    e = (1 + np.linalg.norm(y)) * rng.uniform(0, 1, (B, 1)) * e / np.linalg.norm(e, axis=1, keepdims=True)
    n = e.mean(0)
    s = -y
    vp = friction(e, h, B) @ v + h * (s + n)
    v1 = c * vp + sg * xi
    y1 = y + h / 2 * (vp + v1)
    chi = lambda u: eps * u / (1 + h * u @ u)
    A = eps * y @ y / (1 + h * y @ y)
    # differences are written so that large terms cancel exactly
    dy, dv = h / 2 * (vp + v1), v1 - v
    lhs = 2 * y @ dy + dy @ dy + (v1 + v) @ dv + 2 * chi(y1) @ v1 - 2 * chi(y) @ v
    beta = 2 * sg * (c * vp - h / 2 * s + chi(y))
    rhs = (2 * h * (v + c * chi(y)) @ n + (2 + 1 / delta) * h**2 * n @ n - g1 * h * v @ v - h**2 * s @ s / 2
           - 0.5 * h * A + xi @ beta + 4 * gam * h * xi @ xi)
    scale = h * (v @ v) + h * h * (y @ y) + h * A + h * xi @ xi + abs(xi @ beta)
    worst = max(worst, (lhs - rhs) / scale)
print("   largest value of (left - right) / size of the terms", worst)
ok("one step of the energy", worst <= 1e-9)

# the exponential inequality and the comparison of the weights
u = np.linspace(-1, 1, 2001)
ok("exp(x) <= x + exp(x^2)", (np.exp(u) <= u + np.exp(u * u) + 1e-15).all())
t = np.linspace(1e-6, 1, 1000)
ok("weights", (np.log1p(t) / t >= 0.5).all())
print(count, "checks passed")
