"""Checks the section on errors outside of the warm-up in Online Appendix 2."""

import numpy as np
import sympy as sp

count = 0


def ok(name: str, cond: bool) -> None:
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


a, b, c, h, Z, k1, k2, k = sp.symbols("a b c h Z k1 k2 k")
d = 4 - (1 + c) * h**2 + c * (1 + c) * h**2 * k1 - 4 * c**2 * k2
P = (1 + c * k1) * (2 * (1 + k1) - h**2) ** 2 + 4 * (k2 - k1**2) * (1 + 2 * c + c * k1 - c * h**2)
V = (4 * Z * ((1 + c) * (1 + c * k1) - c * h**2) + (1 - c) * P) / (4 * d)
V1 = c * h * (1 - c) * (2 * Z - h**2 * k1 + h**2 + 2 * k2 - 2) / (2 * d)
V2 = (4 * c**2 * Z + (1 - c) * (c * h**2 * k1 - 2 * c * h**2 + 4 * c - h**2 + 4)) / d
Gam = lambda p, q: V * p**2 + 2 * V1 * p * q + V2 * q**2
e = h / 2 * a + c * b
img = sp.expand(Gam(a - h * e, h / 2 * a + k * e - h**2 / 2 * e))
mean = sp.expand(img).subs(k**2, k2).subs(k, k1)
ok("fixed point of the second moments", sp.simplify(mean + Z * e**2 + (1 - c**2) * b**2 - Gam(a, b)) == 0)
kk = sp.symbols("kk")
lhs = 4 * (1 + kk) ** 2 * ((1 + c) * (1 + c * kk) - c * h**2) - (1 + c) * (1 + c * kk) * (2 * (1 + kk) - h**2) ** 2
rhs = h**2 * ((1 + c) * (1 + c * kk) * (2 * (1 + kk) - h**2) + 2 * (1 + kk) * (1 - c) * (1 - c * kk))
ok("identity for part (ii)", sp.expand(lhs - rhs) == 0)
ok("P without errors", sp.expand(P.subs({k1: kk, k2: kk**2}) - (1 + c * kk) * (2 * (1 + kk) - h**2) ** 2) == 0)
ok("derivatives of P", sp.expand(sp.diff(P, k1) - (c * (2 - h**2) ** 2 + 4 * (2 - h**2) + 4 * c * k2)) == 0 and sp.expand(sp.diff(P, k2) - 4 * (1 + 2 * c + c * k1 - c * h**2)) == 0)
ok("values of the lower bound for d", sp.expand((4 - (1 + c) * h**2 + c * (1 + c) * h**2 - 4 * c**2) - (1 - c**2) * (4 - h**2)) == 0)
ok("V without errors for the algorithm", sp.simplify(V.subs({Z: 0, k1: 1, k2: 1}) - (1 - h**2 / 4)) == 0)

f = sp.lambdify((h, c, Z, k1, k2), V)
fd = sp.lambdify((h, c, k1, k2), d)
rng = np.random.default_rng(15)
n = 200000
hh = rng.uniform(0, 2**0.5, n)
cc = rng.uniform(0, 1, n)
q1 = rng.uniform(0, 1, n)
q2 = q1**2 + (q1 - q1**2) * rng.uniform(0, 1, n)
ok("d > 0", bool(np.all(fd(hh, cc, q1, q2) > 0)))
zz = rng.exponential(1, n)
v0 = f(hh, cc, 0, q1, q1**2)
ok("part (ii) for unchanged friction", bool(np.all(v0 > 0) and np.all(f(hh, cc, zz, q1, q1**2) >= (1 + zz / 4 * (1 + cc) / (1 - cc)) * v0 * (1 - 1e-12))))
# part (iii): worst change of the friction within eta
hh = rng.uniform(0, 1, n)
gh = rng.uniform(0, 1, n)
cc = np.exp(-gh)
eta = gh / 32 * rng.uniform(0, 1, n)
k0 = rng.uniform(0, 1, n)
q1 = np.clip(k0 + eta * rng.uniform(-1, 1, n), 0, 1)
q2 = np.clip(k0**2 + eta * rng.uniform(-1, 1, n), q1**2, q1)
near = abs(q2 - k0**2) <= eta
ok("part (iii)", bool(np.all((f(hh, cc, 128 * eta, q1, q2) >= (1 + 8 * eta / (1 - cc)) * f(hh, cc, 0, k0, k0**2) * (1 - 1e-12))[near])) and near.mean() > 0.3)
ok("example: more than 70 percent", 0.1 / np.tanh(0.14) > 0.71)
dl = rng.uniform(0, 3, n)
z = rng.exponential(3, n)
cd = np.where(dl > 0, dl**dl, 1) * (1 + dl) ** (-1 - dl)
ok("bound for the excess", bool(np.all(np.maximum(z - 1.5, 0) <= cd * 1.5**-dl * z ** (1 + dl) * (1 + 1e-12))))
x = rng.uniform(0, 1.5, (2, n))
fr = 1 - x.sum(0) / 4 - (x[0] - x[1]) ** 2 / 32
ok("friction of the algorithm in one dimension", bool(np.all(fr >= 0.25) and np.all(fr <= 1)))
print(count, "checks passed")
