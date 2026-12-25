"""Checks the section on the heat from a single estimate in Online Appendix 2."""

import itertools

import numpy as np

rng = np.random.default_rng(13)
count = 0


def ok(name: str, cond: bool) -> None:
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


# exact moments of normal vectors with a product rule that is exact up to degree 11
nod, wei = np.polynomial.hermite_e.hermegauss(6)
wei = wei / wei.sum()


def grid(dim: int) -> tuple[np.ndarray, np.ndarray]:
    """Points, shape (6**dim, dim), and weights of the product rule."""
    pts = np.array(list(itertools.product(nod, repeat=dim)))
    w = np.array([np.prod(q) for q in itertools.product(wei, repeat=dim)])
    return pts, w


D = 2
A = rng.normal(size=(D, D))
S1 = A @ A.T
e = rng.normal(size=D)
tr = np.trace(S1)
v = tr * e @ S1 @ e + (S1 @ e) @ (S1 @ e)
pts, w = grid(D)
eps = pts @ A.T
Y = (eps @ e)[:, None] * eps - S1 @ e
sixth = (w * (eps**2).sum(1) * (Y**2).sum(1)).sum()
form = (tr**2 + 2 * np.trace(S1 @ S1)) * e @ S1 @ e + 3 * tr * (S1 @ e) @ (S1 @ e) + 4 * e @ S1 @ S1 @ S1 @ e
ok("second moment of Y", abs((w * (Y**2).sum(1)).sum() / v - 1) < 1e-10)
ok("sixth moments", abs(sixth / form - 1) < 1e-10)
ok("w <= 7 tr(Sigma_1) v", form <= 7 * tr * v)
for d in (1, 2):
    p2, w2 = grid(d * D)
    G = p2.reshape(len(p2), d, D) @ A.T  # M = sum of d outer products has the law of the scatter matrix
    M = np.einsum("kia,kib->kab", G, G)
    X = M @ e - d * S1 @ e
    third = (w2 * np.trace(M, axis1=1, axis2=2) * (X**2).sum(1)).sum()
    ok(f"third moment for {d} degrees of freedom", abs(third / (d * (form + (d - 1) * tr * v)) - 1) < 1e-10)
    ok(f"second moment for {d} degrees of freedom", abs((w2 * (X**2).sum(1)).sum() / (d * v) - 1) < 1e-10)

# bounds for one batch
low, high = 1.0, 1.0
for _ in range(20000):
    k = int(rng.integers(1, 4))
    a1, a2 = rng.normal(size=(2, 3, k)) * rng.exponential(1, size=(2, 1, 1))
    Z, Zh = a1 @ a1.T, a2 @ a2.T
    a = rng.normal(size=3)
    P = np.linalg.inv(np.eye(3) + Zh / 4)
    b = np.linalg.solve(np.eye(3) + Z / 4, a)
    u = (Z - Zh) @ b
    mid = P @ a @ (Z - Zh) @ P @ a
    scale = 1e-9 * (1 + abs(mid) + u @ u * (1 + np.trace(Zh)))
    low = min(low, (mid - (u @ b + u @ u / 2 - 3 / 16 * u @ Zh @ u) + scale) / scale)
    high = min(high, (u @ b + (0.5 + np.linalg.eigvalsh(Z)[-1] / 16) * u @ u - mid + scale) / scale)
ok("bounds for one batch", low >= 0 and high >= 0)

# the proposition: D = 1 by quadrature (chi-square law), D = 3 by simulation with a control variate
from scipy.integrate import quad
from scipy.stats import chi2

for B in (2, 3, 16):
    for z in (0.02, 0.2, 0.5):
        d = B - 1
        f = lambda q: (z - z * q / d) / (1 + z * q / d / 4) ** 2 * chi2.pdf(q, d)
        heat = sum(quad(f, lo, hi, limit=400, epsabs=1e-13)[0] for lo, hi in ((0, 1e-3), (1e-3, 1), (1, 20), (20, 400)))
        ell = z**2 / d
        assert (1 - (7 / 8 + 9 / (4 * d)) * z) * ell <= heat * (1 + 1e-9) and heat <= (1 + z / 8) * ell
ok("proposition in one dimension", True)
B, D, d = 6, 3, 5
A = rng.normal(size=(D, D)) * 0.12
Z = A @ A.T
a = rng.normal(size=D)
G = rng.normal(size=(400000, d, D)) @ A.T / np.sqrt(d)
Zh = np.einsum("kia,kib->kab", G, G)
P = np.linalg.inv(np.eye(D) + Zh / 4)
Pa = P @ a
vals = np.einsum("ki,kij,kj->k", Pa, Z - Zh, Pa) - np.einsum("i,kij,j->k", a, Z - Zh, a)
ell = a @ (Z @ Z + Z * np.trace(Z)) @ a / (2 * d)
mean, err = vals.mean(), vals.std() / len(vals) ** 0.5
lo, hi = (1 - (7 / 8 + 9 / (4 * d)) * np.trace(Z)) * ell, (1 + np.linalg.eigvalsh(Z)[-1] / 8) * ell
print(f"   heat {mean:.3e} +- {err:.1e}, bounds {lo:.3e} and {hi:.3e}")
ok("proposition in three dimensions", lo - 4 * err <= mean <= hi + 4 * err)
# noise of the same size z in all directions
z, m, a = 0.3, 5, np.arange(1.0, 6.0)
ell = a @ (z**2 * np.eye(m) + z * np.eye(m) * z * m) @ a / (2 * d)
ok("factor 2 (D + 1) / (B - 1)", abs(ell / (z**2 / 4 * a @ a) - 2 * (m + 1) / d) < 1e-12)
print(count, "checks passed")
