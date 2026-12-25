"""Checks for sections S2 and S3: the turn, the balance of push and friction, and the 1/12 of one noisy step.

All formulas are in the units of the paper (|v| = sqrt(D), step h, c_D = D/(D-1)).
"""
import math

import numpy as np
import sympy as sp

rng = np.random.default_rng(1)


def turn(w, u):
    d = np.linalg.norm(w)
    e = w / d
    q = u @ e
    Z = math.cosh(d) + q * math.sinh(d)
    return (u + (math.sinh(d) + (math.cosh(d) - 1) * q) * e) / Z, Z


# 1. closed form against a numerical solution of dU = w - (U.w)U, and the bounds of the lemma
D = 5
u = rng.normal(size=D); u /= np.linalg.norm(u)
for scale in (0.05, 0.4, 2.0):
    w = rng.normal(size=D) * scale
    f = lambda U: w - (U @ w) * U
    U, n, lz = u.copy(), 4000, 0.0
    for _ in range(n):
        k1 = f(U); k2 = f(U + k1 / (2 * n)); k3 = f(U + k2 / (2 * n)); k4 = f(U + k3 / n)
        lz += (w @ U + 4 * w @ (U + k2 / (2 * n)) + w @ (U + k3 / n)) / (6 * n)
        U = U + (k1 + 2 * k2 + 2 * k3 + k4) / (6 * n)
    T, Z = turn(w, u)
    q = u @ w; a = np.linalg.norm(w); P = w - q * u; b = (2 * q * q - a * a) * u - q * w
    print(f"|w| = {np.linalg.norm(w):.2f}: error of the turn {np.abs(T - U).max():.1e}, of log Z {abs(math.log(Z) - lz):.1e}")
    assert np.abs(T - U).max() < 1e-10 and abs(math.log(Z) - lz) < 1e-7
    assert np.linalg.norm(T - u - P) <= a**2 / 2 and np.linalg.norm(T - u - P - b / 2) <= a**3 / 3
    assert abs(math.log(Z) - q) <= a * a / 2
    back, _ = turn(-w, T); assert np.abs(back - u).max() < 1e-12
print("turn: closed form, log Z, inverse and bounds agree")

# 2. mean and square of a component after a noisy turn, eq:s-mean-turn and eq:s-square-turn (Gauss-Hermite in D = 2)
D = 2; cD = D / (D - 1)
x, g = np.polynomial.hermite_e.hermegauss(60); g = g / g.sum()
Z1, Z2 = np.meshgrid(x, x); W = np.outer(g, g)
s = np.array([0.7, -0.4]); gn = 0.8; ang = 0.6; u = np.array([math.cos(ang), math.sin(ang)]); v = math.sqrt(D) * u
prev = None
for h in (4e-3, 2e-3, 1e-3):
    sig = math.sqrt(2 * gn / h)
    m = np.zeros(2); m2 = np.zeros(2)
    for i in range(len(x)):
        for j in range(len(x)):
            w = cD * h / math.sqrt(D) * (s + sig * np.array([x[i], x[j]]))
            T, _ = turn(w, u); vn = math.sqrt(D) * T
            m += g[i] * g[j] * vn; m2 += g[i] * g[j] * vn**2
    f = s - (u @ s) * u
    e1 = np.abs(m - v - cD * h * (f - gn * v)).max(); e2 = np.abs(m2 - v**2 - 2 * cD * h * (f * v + cD * gn * (1 - v**2))).max()
    print(f"h={h}: error/h^2 of the mean {e1 / h**2:.3f}, of the square {e2 / h**2:.3f}")

# 3. averages over a noisy turn, N[1] and N[a.U], and the 1/12
n, t = sp.symbols('n t', positive=True)
q, al, be = sp.symbols('q alpha beta')  # q = u.w, alpha = a.u, beta = a.w as linear functions of w
# Laplacians in w of the Taylor terms: |u| = 1, w in R^(n+1)
Dm = n + 1
# second order of J: (n^2 q^2 - n p)/2 with p = |w|^2 - q^2
lap_q2, lap_p = 2, 2 * Dm - 2
assert sp.simplify((n**2 * lap_q2 - n * lap_p) / 2) == 0
# third order of J: (-n^3 q^3 + (3n^2+2n) q p)/6; Laplacian of q^3 = 6q, of q p = (4 + 2 Dm - 6) q
lap3 = (-n**3 * 6 + (3 * n**2 + 2 * n) * (2 * Dm - 2)) / 6
assert sp.simplify(lap3 - sp.Rational(2, 3) * n**2) == 0
# second order of (a.U)J: b.a/2 - n q (beta - q alpha) + alpha (n^2 q^2 - n p)/2, a.b = (q^2 - p) alpha - q beta
lap2 = ((lap_q2 - lap_p) * al - 2 * al) / 2 - n * (2 * al - 2 * al) + al * 0
assert sp.simplify(lap2 + n * al) == 0
h, sg, vs = sp.symbols('h sigma vs', positive=True)
c = Dm / n
t2 = c**2 * h**2 * sg**2 / Dm
noise = sp.Rational(1, 2) * t2 * (lap3 * c * h / Dm * vs - n * h / 2 * vs)  # u.W = c h (v.s)/D, (h/2) sqrt(D) s.u = (h/2) v.s
assert sp.simplify(noise - c * sg**2 * h**3 * vs / 12) == 0
print("noise part of the mean weight: c_D sigma^2 h^3 (v.s)/12")

# 4. energy error of an exact step: W = -h^3 G phi with phi = -v'Hv/24 + c_D |P s|^2/12, on a random cubic-plus-quartic target
D = 3; cD = D / (D - 1)
A = rng.normal(size=(D, D)); A = A @ A.T / 3 + np.eye(D); B3 = rng.normal(size=(D, D, D)) * 0.1
B3 = sum(np.transpose(B3, p) for p in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]) / 6
Lf = lambda x: x @ A @ x / 2 + np.einsum('ijk,i,j,k', B3, x, x, x) / 6
sf = lambda x: -(A @ x + np.einsum('ijk,j,k', B3, x, x) / 2)
Hf = lambda x: A + np.einsum('ijk,k', B3, x)
def phi(x, v):
    u = v / math.sqrt(D); s = sf(x); P = s - (u @ s) * u
    return -v @ Hf(x) @ v / 24 + cD * (P @ P) / 12
def field(x, v):
    u = v / math.sqrt(D); s = sf(x); return v, cD * (s - (u @ s) * u)
x0 = rng.normal(size=D); u0 = rng.normal(size=D); u0 /= np.linalg.norm(u0); v0 = math.sqrt(D) * u0
eps = 1e-5
dx, dv = field(x0, v0)
Gphi = (phi(x0 + eps * dx, v0 + eps * dv) - phi(x0 - eps * dx, v0 - eps * dv)) / (2 * eps)
s = sf(x0); P = s - (u0 @ s) * u0; T3 = np.einsum('ijk,i,j,k', B3, v0, v0, v0)
closed = -(cD / 4 * v0 @ Hf(x0) @ P + T3 / 24 + cD**2 / (6 * D) * (s @ v0) * (P @ P))
print("G phi:", Gphi, "closed form:", closed)
for h in (0.02, 0.01, 0.005):
    y = x0 + h / 2 * v0; w = cD * h / math.sqrt(D) * sf(y); T, Z = turn(w, u0); v1 = math.sqrt(D) * T; x1 = y + h / 2 * v1
    W = Lf(x1) - Lf(x0) + (D - 1) * math.log(Z)
    print(f"h={h}: W/h^3 = {W / h**3:.5f}, -G phi = {-Gphi:.5f}")
