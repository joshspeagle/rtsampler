"""Checks the subsection on skewed errors in section S4 of Online Appendix 1.

The order of the moves is that of the published schemes. mCCAdL makes the kick, half a drift, half of a friction and refresh with a scalar
friction, multiplies the velocity by exp(-Zhat / 2), and repeats the second and the third move. NOGIN makes half a drift, adds a = h/2 gbar +
sqrt(t) xi, multiplies by f(Zhat), adds a again and makes half a drift. The stationary means solve linear equations if the scalar friction is
fixed, because the errors do not depend on the position. The last part shows that an adaptive scalar friction changes the factor. All batches are enumerated.
"""

import itertools
from math import exp, sqrt, tanh

import numpy as np

count = 0


def ok(name: str, cond: bool) -> None:
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


def fun(Z: np.ndarray, f) -> np.ndarray:
    """The function f of a symmetric matrix."""
    w, U = np.linalg.eigh(Z)
    return (U * f(w)) @ U.T


rng = np.random.default_rng(3)
D, B = 2, 4
eps = np.array([[3.0, 0.5], [-1.0, 0.4], [-0.6, -1.3]])
p = np.array([0.2, 0.5, 0.3])
eps -= p @ eps
kappa = (p[:, None] * eps * (eps**2).sum(1, keepdims=True)).sum(0)  # E[e |e|^2]
H = np.array([[1.0, 0.3], [0.3, 0.5]])
batches = [(np.prod(p[list(i)]), eps[list(i)]) for i in itertools.product(range(3), repeat=B)]


def Zhat(e: np.ndarray, h: float) -> np.ndarray:
    """The unbiased estimate of the covariance of the noise in one kick."""
    d = e - e.mean(0)
    return h**2 / (B * (B - 1)) * d.T @ d


h = 0.37
ok("mean of Zhat times the noise", np.allclose(sum(q * Zhat(e, h) @ (h * e.mean(0)) for q, e in batches), h**3 * kappa / B**2, atol=1e-13))


def mean_shift(scheme: str, h: float, gam: float) -> np.ndarray:
    """Stationary mean of the recorded positions minus m, solved exactly for the mean of the state (x - m, v)."""
    I = np.eye(D)
    A, b = np.zeros((2 * D, 2 * D)), np.zeros(2 * D)
    for q, e in batches:
        n = e.mean(0)
        Z = Zhat(e, h)

        def step(x, v):
            if scheme == "mccadl":
                c = exp(-gam * h / 2)
                v = v + h * (-H @ x + n)
                x = x + h / 2 * v
                v = c * (fun(Z, lambda z: np.exp(-z / 2)) @ (c * v))
                return x + h / 2 * v, v
            y = x + h / 2 * v
            if scheme == "nogin":
                t = tanh(gam * h / 2)
                a = h / 2 * (-H @ y + n)
                w = fun(Z, lambda z: (1 - t - z / 4) / (1 + t + z / 4)) @ (v + a) + a
                return y + h / 2 * w, w
            X = [fun(2 * h**2 / (B * (B - 2)) * (g - g.mean(0)).T @ (g - g.mean(0)), lambda z: np.minimum(z, 1.5)) for g in (e[:2], e[2:])]
            w = (I - (X[0] + X[1]) / 4 - (X[0] - X[1]) @ (X[0] - X[1]) / 32) @ v + h * (-H @ y + n)
            return y + h / 2 * w, exp(-gam * h) * w

        z0 = np.concatenate(step(np.zeros(D), np.zeros(D)))
        b += q * z0
        for j in range(2 * D):
            u = np.eye(2 * D)[j]
            A[:, j] += q * (np.concatenate(step(u[:D], u[D:])) - z0)
    return np.linalg.solve(np.eye(2 * D) - A, b)[:D]


lead = -np.linalg.solve(H, kappa) / B**2
for scheme, factor in (("mccadl", 0.5), ("nogin", 0.25)):
    err = [np.abs(mean_shift(scheme, h, 0.7) / (factor * h**2 * lead) - 1).max() for h in (0.08, 0.04, 0.02, 0.01)]
    print("  ", scheme, "relative errors of the leading term", [f"{e:.4f}" for e in err])
    ok(f"leading term of the shift for {scheme}", err[-1] < 0.02 and err[-1] < 0.6 * err[-2])
ok("no shift for the algorithm, also with the cut", max(np.abs(mean_shift("ours", h, 0.7)).max() for h in (0.1, 0.5, 0.9)) < 1e-12)

# mCCAdL with its adaptive friction A + eta on N(0, 1) with D = 1, where eta is standard normal in equilibrium. With the derivatives f1, f2, f3
# of f in v, the terms of third order in the kick are (kappa / B^2) h^3 [-f1 / 2 - v f2 / 2 + f3 / 6]. The solution phi of L phi = x satisfies
# E[phi1] = E[phi v] = -1 and E[v phi2] = E[phi3] = E[phi H_3(v)], so the shift is h^2 (kappa / B^2) (-1/2 + E[phi H_3(v)] / 3). We solve for
# phi in the Hermite basis of (x, v, eta), in the space of the functions that are odd in (x, v), which the generator L maps to itself.
def adaptive_factor(A: float, deg: int) -> float:
    """Shift divided by h^2 kappa / B^2, that is -1/2 + E[phi H_3(v)] / 3."""
    idx = {k: i for i, k in enumerate(k for k in itertools.product(range(deg + 1), repeat=3) if sum(k) <= deg and (k[0] + k[1]) % 2 == 1)}
    M = np.zeros((len(idx), len(idx)))

    def low(k, j):
        return (sqrt(k[j]), tuple(k[i] - (i == j) for i in range(3)))

    def up(k, j):
        return (sqrt(k[j] + 1), tuple(k[i] + (i == j) for i in range(3)))

    def apply(ops, k):
        """Product of ladder operators, the last one first."""
        c = 1.0
        for o, j in reversed(ops):
            f, k = o(k, j)
            c *= f
            if c == 0:
                return 0.0, k
        return c, k

    for k, i in idx.items():
        out = [(1.0, [(up, 1), (low, 0)]), (-1.0, [(up, 0), (low, 1)])]  # v d_x - x d_v = v^* d_x - x^* d_v for normal weights
        # -eta v d_v + (v^2 - 1) d_eta = -(eta^* + d_eta)(v^* + d_v) d_v + (v^*^2 + 2 v^* d_v + d_v^2) d_eta
        for a in (up, low):
            for c in (up, low):
                out.append((-1.0, [(a, 2), (c, 1), (low, 1)]))
        out += [(1.0, [(up, 1), (up, 1), (low, 2)]), (2.0, [(up, 1), (low, 1), (low, 2)]), (1.0, [(low, 1), (low, 1), (low, 2)])]
        out.append((-A, [(up, 1), (low, 1)]))
        for f, ops in out:
            c, l = apply(ops, k)
            if c and l in idx:
                M[idx[l], i] += f * c
    rhs = np.zeros(len(idx))
    rhs[idx[(1, 0, 0)]] = 1.0
    phi = np.linalg.solve(M, rhs)
    assert abs(phi[idx[(0, 1, 0)]] + 1) < 1e-9  # E[phi v] = -1
    return -0.5 + sqrt(6) * phi[idx[(0, 3, 0)]] / 3


for A in (0.7, 2.0, 5.0, 20.0):
    f = [adaptive_factor(A, d) for d in (9, 13, 17, 21)]
    print(f"   adaptive friction, D = 1, A = {A}: factor", [f"{x:.4f}" for x in f])
    ok("the truncated solutions agree", abs(f[-1] - f[-2]) < 2e-4)
    ok("the factor differs from -1/2 and lies between -1/2 and -0.44", -0.5 < f[-1] < -0.44)
print(count, "checks passed")
