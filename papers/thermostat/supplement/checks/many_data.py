"""Checks identities, inequalities and numbers of section S9 of Online Appendix 1 (many data)."""

import itertools
from fractions import Fraction as F
from math import log, sqrt, tanh

import numpy as np

rng = np.random.default_rng(9)
count = 0


def ok(name: str, cond: bool) -> None:
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


# ----------------------------------------------------------------- numbers
def g_plus(q: F) -> F:
    return F(361, 256) / (1 - q / 4) - 1


q = F(19, 16) * F(3, 2) + F(16, 100)
ok("zbar = 3/2, g = 0.16: 1 - q/4 >= 0.514", 1 - q / 4 >= F(514, 1000))
ok("1.485 (1 - 3/16 G+) >= 1", F(1485, 1000) * (1 - F(3, 16) * g_plus(q)) >= 1)
q = F(19, 16) * F(8, 15) + F(2, 1000)
ok("zbar = 8/15, g = 0.002: 1 - q/4 >= 0.841", 1 - q / 4 >= F(841, 1000))
ok("1.146 (1 - 3/16 G+) >= 1 + 1/1600", F(1146, 1000) * (1 - F(3, 16) * g_plus(q)) >= 1 + F(1, 1600))
ok("4096/4357 >= 0.94", F(4096, 4357) >= F(94, 100))
ok("0.32/0.4... nu (1.4 + 0.8 chi) = 0.32 (1 - c^2)", F(32, 100) * F(4375, 1000) == F(14, 10) and F(32, 100) * F(25, 10) == F(8, 10))
ok("3/4 of 8/15 is 0.4", F(3, 4) * F(8, 15) == F(4, 10))

# ----------------------------------------------------------------- friction and one step
B = 4


def cut(m: np.ndarray) -> np.ndarray:
    val, vec = np.linalg.eigh(m)
    return (vec * np.minimum(val, 1.5)) @ vec.T


def halves(errs: np.ndarray, h: float) -> tuple[np.ndarray, np.ndarray]:
    """Estimates (X_1, X_2) of h^2 Sigma_1 / B from the errors of one batch, shape (B, D)."""
    out = []
    for part in (errs[: B // 2], errs[B // 2 :]):
        dev = part - part.mean(0)
        out.append(2 * h**2 / (B * (B - 2)) * dev.T @ dev)
    return out[0], out[1]


def friction(errs: np.ndarray, h: float) -> np.ndarray:
    x1, x2 = (cut(m) for m in halves(errs, h))
    return np.eye(errs.shape[1]) - (x1 + x2) / 4 - (x1 - x2) @ (x1 - x2) / 32


D = 2
worst = 0.0
for _ in range(300):
    errs = rng.normal(size=(B, D)) * rng.uniform(0.1, 6)
    k = friction(errs, 1.0)
    val = np.linalg.eigvalsh(k)
    assert val[0] >= -1e-12 and val[-1] <= 1 + 1e-12
    top = max(np.linalg.eigvalsh(m)[-1] for m in halves(errs, 1.0))
    worst = max(worst, top / ((errs**2).sum(1).max() / (B - 2)))
ok("0 <= K <= I, largest eigenvalue of X_a <= max|eps|^2/(B - 2)", worst <= 1 + 1e-12)

# recursion of the corrected positions, exact step, position-dependent K, s, n
N = 50.0
gap = 0.0
for _ in range(20):
    c, h = rng.uniform(0.6, 1), rng.uniform(0.1, 1)
    sig = sqrt(1 - c**2)

    def a_of(y):
        t = np.tanh(y @ np.array([0.3, -0.7]))
        return np.array([[0.5 + 0.2 * t, 0.1], [0.1, 0.4 - 0.1 * t]])

    m, y, v, xi, n, s = (rng.normal(size=D) for _ in range(6))
    A, K = a_of(y), a_of(y) + np.array([[0.05, 0.02], [0.02, -0.03]])
    w = K @ v + h * (s + n)
    v1 = c * w + sig * xi
    y1 = y + h * (1 + c) / 2 * w + h * sig / 2 * xi
    th = 0.5 * sqrt(N) * h * (1 + c)
    Y = lambda p: np.linalg.inv(np.eye(D) - c * a_of(p))
    Psi = lambda p: Y(p) @ a_of(p)
    P0 = sqrt(N) * (y - m) + th * Psi(y) @ v
    P1 = sqrt(N) * (y1 - m) + th * Psi(y1) @ v1
    Xi = th * sig * Psi(y) @ xi + 0.5 * sqrt(N) * h * sig * xi
    rhs = P0 + th * Y(y) @ ((K - A) @ v + h * (s + n)) + th * (Psi(y1) - Psi(y)) @ v1 + Xi
    gap = max(gap, np.abs(P1 - rhs).max())
    x_ = rng.normal(size=D)
    gap = max(gap, np.abs(Psi(x_) - Psi(y) - Y(x_) @ (a_of(x_) - a_of(y)) @ Y(y)).max())
    gap = max(gap, np.abs(Y(y) - np.eye(D) - c * Psi(y)).max())
ok("recursion of the corrected position and the formulas for Y and Psi", gap < 1e-11)

# decomposition of zeta and of the difference p'
gap = 0.0
for _ in range(20):
    Ky = [np.diag(rng.uniform(0, 1, D)) for _ in range(3)]
    K0 = [np.diag(rng.uniform(0, 1, D)) for _ in range(3)]
    ny = rng.normal(size=(3, D))
    n0 = rng.normal(size=(3, D))
    ny, n0 = ny - ny.mean(0), n0 - n0.mean(0)
    Ay, A0 = sum(Ky) / 3, sum(K0) / 3
    Yy, Y0 = rng.normal(size=(2, D, D))
    v, vt = rng.normal(size=(2, D))
    h = 0.3
    z1 = [Ky[b] @ (v - vt) + (Ky[b] - K0[b]) @ vt + h * (ny[b] - n0[b]) for b in range(3)]
    z2 = [(K0[b] - A0) @ vt + h * n0[b] for b in range(3)]
    mean = sum(z1) / 3
    for b in range(3):
        left = Yy @ ((Ky[b] - Ay) @ v + h * ny[b]) - Y0 @ ((K0[b] - A0) @ vt + h * n0[b])
        right = Yy @ (z1[b] - mean) + (Yy - Y0) @ z2[b]
        gap = max(gap, np.abs(left - right).max())
ok("decomposition of zeta", gap < 1e-12)

# elementary inequalities
P, X = rng.normal(size=(2, 100000, 3)) * rng.exponential(1, size=(2, 100000, 1))
p2, x2, px = (P**2).sum(1), (X**2).sum(1), (P * X).sum(1)
ok("fourth power of a sum", bool(np.all(((P + X) ** 2).sum(1) ** 2 <= p2**2 + 4 * p2 * px + 8 * p2 * x2 + 3 * x2**2 + 1e-9 * (1 + p2 + x2) ** 2)))
eta, tau = rng.exponential(1, size=(2, 200000)) * 10.0 ** rng.uniform(-3, 3, size=(2, 200000))
zeta = np.sqrt(eta * tau) * rng.uniform(-1, 1, 200000)
for pw in (1, 2, 5):
    lhs = (eta + 2 * zeta + tau) ** (pw + 1) - eta ** (pw + 1) - 2 * (pw + 1) * eta**pw * zeta
    ratio = (lhs / (tau * (eta + tau) ** pw)).max()
    ok(f"power inequality for p = {pw}, largest ratio {ratio:.2f}", np.isfinite(ratio) and ratio < 4 ** (pw + 1))
xx = 2 * zeta + tau
ok("x^2 <= 8 tau (eta + tau) and |x| <= 2 (eta + tau)", bool(np.all(xx**2 <= 8 * tau * (eta + tau) * (1 + 1e-12)) and np.all(abs(xx) <= 2 * (eta + tau) * (1 + 1e-12))))


# ----------------------------------------------------------------- the reference chain, all batches
def forms(H: np.ndarray, eps: np.ndarray, h: float, gam: float):
    """Quadratic forms on R^{2D} for a normal target and constant errors `eps`, shape (n, D)."""
    D = H.shape[0]
    c = np.exp(-gam * h)
    idx = list(itertools.product(range(len(eps)), repeat=B))
    ks, xs, excess = [], [], 0.0
    for i in idx:
        errs = eps[list(i)]
        ks.append(friction(errs, h))
        x1, x2 = halves(errs, h)
        xs.append(cut(x1))
        excess += 0.5 * sum(max(np.linalg.eigvalsh(m)[-1] - 1.5, 0) for m in (x1, x2))
    A = sum(ks) / len(ks)
    C1 = sum(xs) / len(xs)
    R = 2 * (np.eye(D) - A)
    V = np.linalg.inv(np.eye(D) - (R + h**2 * H) / 4)
    O = np.zeros((D, D))
    G = np.block([[np.linalg.inv(H), O], [O, V]])
    E = np.hstack([h / 2 * np.eye(D), c * np.eye(D)])  # e = E z

    def T(k):
        return np.vstack([np.hstack([np.eye(D), O]) - h * H @ E, np.hstack([h / 2 * np.eye(D), O]) + k @ E - h**2 / 2 * H @ E])

    Ts = [T(k) for k in ks]
    Pop = lambda f: sum(t.T @ f @ t for t in Ts) / len(Ts)
    Z = h**2 / B * eps.T @ eps / len(eps)
    U = lambda f: Pop(f) + E.T @ Z @ E + (1 - c**2) * np.block([[O, O], [O, np.eye(D)]])
    return dict(c=c, A=A, C1=C1, R=R, V=V, G=G, E=E, P=Pop, U=U, Z=Z, r=excess / len(idx), D=D)


def least(m: np.ndarray) -> float:
    return np.linalg.eigvalsh((m + m.T) / 2)[0]


gap, bad_rate, bad_cmp, bad_tau, tried = 0.0, 0.0, 0.0, 0.0, 0
for trial in range(40):
    H = np.diag([1.0, rng.uniform(0.01, 1)])
    rot = np.linalg.qr(rng.normal(size=(2, 2)))[0]
    H = rot @ H @ rot.T
    eps = rng.normal(size=(3, 2)) * 10 ** rng.uniform(-1, 1.6)
    eps -= eps.mean(0)
    h, gam = rng.uniform(0.02, 0.4), 10 ** rng.uniform(-2, 1)
    d = forms(H, eps, h, gam)
    c, A, G, E = d["c"], d["A"], d["G"], d["E"]
    I, O = np.eye(2), np.zeros((2, 2))
    Hi = np.linalg.inv(H)
    p = np.hstack([Hi, O])  # p = H^{-1} a
    b = np.hstack([O, I]) - np.hstack([h / 2 * I, O])  # b - h a / 2
    cross = p.T @ (I - c * A) @ p / (2 * h) - c * (p.T @ b + b.T @ p) / 2
    U0 = np.block([[Hi, O], [O, O]])
    right = cross - h * (1 + c) / 2 * U0 + h / 2 * E.T @ (I + c * A) @ E
    gap = max(gap, np.abs(d["P"](cross) - right).max() / (1 + np.abs(right).max()))
    zbar = min(np.linalg.eigvalsh(d["C1"])[-1], 1.5)
    chi = (1 - c) * (1 - c + 19 / 32 * zbar) / (h**2 * np.linalg.eigvalsh(H)[0])
    nu = (1 - c**2) / (4.375 + 2.5 * chi)
    form = G + 0.8 * (1 - c) / h * cross
    scale = np.linalg.norm(form)
    bad_rate = min(bad_rate, least((1 - nu) * form - d["P"](form)) / scale)
    bV = np.block([[O, O], [O, d["V"]]])
    low = form - U0 - 0.6 * bV
    high = (1.1 + 0.8 * chi) * U0 + 1.4 * bV - form
    start = (1.1 + 0.4 * chi) * Hi - form[:2, :2]
    bad_cmp = min(bad_cmp, least(low) / scale, least(high) / scale, least(start) / scale)
    # the covariance when the noise has full rank
    al1 = least(d["C1"])
    if al1 > 1e-6:
        tried += 1
        gg = h**2 * np.linalg.eigvalsh(H)[-1]
        q = 19 / 16 * zbar + gg
        Gp = 361 / 256 / (1 - q / 4) - 1
        tau = max(1.0, (1 + d["r"] / al1) / (1 - 3 / 16 * Gp))
        bad_tau = min(bad_tau, least(tau * G - d["U"](tau * G)) / np.linalg.norm(tau * G))
ok("identity for the cross term", gap < 1e-10)
ok("P G <= (1 - nu) G for the contracting form", bad_rate > -1e-10)
ok("comparison of the two forms", bad_cmp > -1e-10)
ok(f"U(tau G) <= tau G for noise of full rank ({tried} cases)", bad_tau > -1e-10 and tried > 20)

# ----------------------------------------------------------------- data sets
a = F(1, 2)
ok("Cauchy example: gradient 4/5, curvature 24/25", 2 * a / (1 + a**2) == F(4, 5) and 2 * (1 - a**2) / (1 + a**2) ** 2 == F(24, 25))
ok("0.41 tanh(t/2) <= 0.21 t", all(0.41 * tanh(t / 2) <= 0.21 * t for t in np.linspace(1e-3, 5, 50)))
ok("log(2/eps) <= 2 log(1/eps) for eps <= 1/2", all(log(2 / e) <= 2 * log(1 / e) + 1e-15 for e in np.linspace(0.001, 0.5, 200)))
# the cap does not increase the distance of two symmetric matrices
bad = 0.0
for _ in range(500):
    m1, m2 = (lambda q: q @ q.T)(rng.standard_normal((4, 3))), (lambda q: q @ q.T)(rng.standard_normal((4, 3)))
    (n1, w1), (n2, w2) = np.linalg.eigh(m1), np.linalg.eigh(m2)
    g2 = (w1.T @ w2) ** 2
    c1, c2 = np.minimum(n1, 1.5), np.minimum(n2, 1.5)
    bad = max(bad, abs(((n1[:, None] - n2) ** 2 * g2).sum() - ((m1 - m2) ** 2).sum()), abs(((c1[:, None] - c2) ** 2 * g2).sum() - ((cut(m1) - cut(m2)) ** 2).sum()))
    ok_ = ((cut(m1) - cut(m2)) ** 2).sum() <= ((m1 - m2) ** 2).sum() + 1e-12
    assert ok_
ok("the cap in two eigenbases", bad < 1e-9)
print(count, "checks passed")
