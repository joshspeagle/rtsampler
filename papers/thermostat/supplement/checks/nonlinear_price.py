"""Checks the section on the cost of nonlinear functions in Online Appendix 2.

Normal target N(0, H^{-1}), quadratic f, constant covariance Sigma: all quantities are polynomials of
degree two, so the Poisson equation of the Langevin generator is a finite linear system.
"""

import itertools

import numpy as np
import sympy as sp

rng = np.random.default_rng(16)
count = 0


def ok(name: str, cond: bool) -> None:
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


def sym_basis(n: int) -> list[np.ndarray]:
    """Basis of the symmetric n x n matrices."""
    out = []
    for i in range(n):
        for j in range(i, n):
            m = np.zeros((n, n))
            m[i, j] = m[j, i] = 1
            out.append(m)
    return out


def dissipation(H: np.ndarray, Sig: np.ndarray, gam: float, F: np.ndarray) -> float:
    """E[grad_v phi . Gamma grad_v phi] for f = x.Fx, friction Gamma = gam * Sig."""
    D = len(H)
    Gam = gam * Sig
    # generator on u = z.Mz: drift matrix A with dz = A z, noise 2 Gamma in v
    A = np.block([[np.zeros((D, D)), np.eye(D)], [-H, -Gam]])
    basis = sym_basis(2 * D)
    cols = [(m @ A + A.T @ m)[np.triu_indices(2 * D)] for m in basis]
    tgt = np.zeros((2 * D, 2 * D))
    tgt[:D, :D] = F
    sol = np.linalg.solve(np.array(cols).T, tgt[np.triu_indices(2 * D)])
    M = sum(c * m for c, m in zip(sol, basis))
    # grad_v phi = 2 (M_vx x + M_vv v)
    Cx = np.linalg.inv(H)
    g = 4 * (M[D:, :D] @ Cx @ M[D:, :D].T + M[D:, D:] @ M[D:, D:].T)
    return float(np.trace(Gam @ g))


def gradient_value(H: np.ndarray, Sig: np.ndarray, F: np.ndarray) -> float:
    """E[grad psi . Sig grad psi] with Delta psi + s . grad psi = f - E f, psi = -x.Px / 2."""
    lam, U = np.linalg.eigh(H)
    P = U @ ((2 * U.T @ F @ U) / (lam[:, None] + lam[None, :])) @ U.T
    return float(np.trace(Sig @ P @ np.linalg.inv(H) @ P))


def best_value(H: np.ndarray, Sig: np.ndarray, F: np.ndarray) -> float:
    """Minimum of E[X . Sig X] over linear fields X = -N x with sym(H N) = F."""
    D = len(H)
    Hi = np.linalg.inv(H)
    N0 = Hi @ F
    skew = []
    for i in range(D):
        for j in range(i + 1, D):
            m = np.zeros((D, D))
            m[i, j], m[j, i] = 1, -1
            skew.append(Hi @ m)
    r = np.linalg.cholesky(Sig).T
    q = np.linalg.cholesky(Hi)
    lin = np.array([(r @ m @ q).reshape(-1) for m in skew]).T
    rhs = -(r @ N0 @ q).reshape(-1)
    t = np.linalg.lstsq(lin, rhs, rcond=None)[0]
    res = lin @ t - rhs
    return float(res @ res)


gap, order = 0.0, 0.0
for _ in range(50):
    D = 2
    a = rng.normal(size=(D, D))
    H = a @ a.T + 0.3 * np.eye(D)
    a = rng.normal(size=(D, D))
    Sig = a @ a.T + 0.3 * np.eye(D)
    a = rng.normal(size=(D, D))
    F = (a + a.T) / 2
    best, grad = best_value(H, Sig, F), gradient_value(H, Sig, F)
    lim = dissipation(H, Sig, 1e4, F) / 1e4
    order = min(order, (grad - best) / grad)
    gap = max(gap, abs(lim / best - 1))
    assert dissipation(H, Sig, 1.0, F) >= best * (1 - 1e-9)
    iso = dissipation(H, 2.0 * np.eye(D), 1e4, F) / 1e4
    assert abs(iso / gradient_value(H, 2.0 * np.eye(D), F) - 1) < 1e-4
ok("the limit is the smallest value over the fields", gap < 1e-4)
ok("the gradient field is never better", order > -1e-12)
H = np.diag([1.0, 0.1])
w = np.array([1.0, 1.0])
Sig = np.array([[1.0, 0.9], [0.9, 1.0]])
F = np.outer(w, w)
print(f"   example: gradient field {gradient_value(H, Sig, F):.4f}, best field {best_value(H, Sig, F):.4f}, limit {dissipation(H, Sig, 1e4, F) / 1e4:.4f}")
Sig = np.diag([1.0, 0.1])
print(f"   Sigma = H: gradient field {gradient_value(H, Sig, F):.4f}, best field {best_value(H, Sig, F):.4f}, variance {2 * (w @ np.linalg.inv(H) @ w) ** 2:.4f}")
w = np.array([0.0, 1.0])
F = np.outer(w, w)
print(f"   Sigma = H, axis: gradient field {gradient_value(H, Sig, F):.4f}, best field {best_value(H, Sig, F):.4f}, variance {2 * (w @ np.linalg.inv(H) @ w) ** 2:.4f}")

# the example of the text: H = I, f = x_1^2, Sigma with entries a, d and b
worst = 0.0
for _ in range(50):
    q = rng.normal(size=(2, 2))
    Sig = q @ q.T + 0.1 * np.eye(2)
    a, b, d = Sig[0, 0], Sig[0, 1], Sig[1, 1]
    F = np.diag([1.0, 0.0])
    worst = max(worst, abs(best_value(np.eye(2), Sig, F) - (a - b * b / (a + d))), abs(gradient_value(np.eye(2), Sig, F) - a))
ok("the example with correlated errors", worst < 1e-10)

# the quadratic form of the proof for the friction matrix
t, h, p, q, r = sp.symbols("t h p q r", real=True)
lam = lambda t, p, q: 17 * t * q**2 - 2 * t**2 * p * q + t**3 * p**2 / 8
ok("two expressions of the form", sp.expand(lam(t, p, q) - (t * q**2 + t**3 * p**2 / 16 + t * (16 * q - t * p) ** 2 / 16)) == 0)
gapf = lam(t, p, r - h * p) + 306 * h * r**2 - lam(t + h, p, r)
rhs = h * ((289 * r + (h - 15 * t) * p) ** 2 + (1957 * t**2 + 38677 * h * t - 297 * h**2) * p**2 / 8) / 289
ok("the shift of the form", sp.expand(gapf - rhs) == 0)
ok("the start of the form", all(lam(1.0, *z) <= 20 for z in [(1, 1), (1, -1), (-1, 1), (-1, -1)]))

# third moments of a batch, by enumeration: B = 4 draws from three errors in one dimension
eps = np.array([2.0, -0.5, -1.5])
k3 = float(np.mean(eps**3))
B = 4
s3 = e3 = 0.0
for idx in itertools.product(range(3), repeat=B):
    e = eps[list(idx)]
    S1 = 2 / (B * (B - 2)) * np.sum((e[:2] - e[:2].mean()) ** 2)
    e3 += e.mean() ** 3 / 3**B
    s3 += S1 * e.mean() / 3**B
ok("third moments of the batch", abs(e3 - k3 / B**2) < 1e-12 and abs(s3 - k3 / B**2) < 1e-12)

# the variance along a common axis w of H and Sigma: a / (2 lam) gradients per draw, half of the cost of the mean
worst = 0.0
for _ in range(50):
    U = np.linalg.qr(rng.normal(size=(3, 3)))[0]
    q1, q2 = rng.normal(size=(2, 2)), rng.normal(size=(2, 2))
    lam1, a = rng.uniform(0.2, 3, 2)
    H, Sig = np.zeros((3, 3)), np.zeros((3, 3))
    H[0, 0], Sig[0, 0] = lam1, a
    H[1:, 1:], Sig[1:, 1:] = q1 @ q1.T + 0.2 * np.eye(2), q2 @ q2.T + 0.2 * np.eye(2)
    H, Sig, w = U @ H @ U.T, U @ Sig @ U.T, U[:, 0]
    F, Hi = np.outer(w, w), np.linalg.inv(H)
    cw = w @ Hi @ Sig @ Hi @ w / (w @ Hi @ w)
    price = best_value(H, Sig, F) / (2 * np.trace(F @ Hi @ F @ Hi))
    worst = max(worst, abs(cw - a / lam1), abs(price - a / (2 * lam1)), abs(gradient_value(H, Sig, F) - a / lam1**3))
ok("the variance along a common axis costs half as much as the mean", worst < 1e-9)
print(count, "checks passed")
