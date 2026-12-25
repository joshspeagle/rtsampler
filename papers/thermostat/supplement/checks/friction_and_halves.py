"""Checks the algebra of sections S2 to S4 of Online Appendix 1 with SymPy.

S2: fixed point, trace and determinant of the covariance recursion of SGHMC, and an exact run of the recursion.
S3: the identities behind the balanced kick and the stationary law of the positions.
S4: the identity for two halves with matrices that do not commute, the friction to third order, the spread of one estimate.
"""

import itertools

import sympy as sp

count = 0


def check(name: str, value: object) -> None:
    """Stops unless `value` (an expression or a matrix) simplifies to zero."""
    global count
    entries = list(value) if isinstance(value, sp.MatrixBase) else [value]
    assert entries, name
    for e in entries:
        assert sp.simplify(sp.expand(e)) == 0, (name, sp.simplify(e))
    count += 1
    print("ok", name)


# S2. One friction.
h, a = sp.symbols("h a", positive=True)
b = a + h**2 / 2
V = 1 / (1 - b / 2)
A = sp.Matrix([[1 - h**2 / 2, h / 2 * (2 - b)], [-h, 1 - b]])
beta = sp.Matrix([h / 2, 1])
check("S2 fixed point", A * sp.diag(1, V) * A.T + 2 * a * beta * beta.T - sp.diag(1, V))
check("S2 trace", A.trace() - (2 - a - h**2))
check("S2 determinant", A.det() - (1 - a))
z = sp.symbols("z")
p = z**2 - (2 - a - h**2) * z + 1 - a
check("S2 p(-1)", p.subs(z, -1) - (4 - 2 * a - h**2))
check("S2 p for z >= 1", p - ((z - 1) * (z - 1 + a) + h**2 * z))
check("S2 p for z <= -1", p - ((z + 1) * (z + 1 - a) - p.subs(z, -1) * z))

# The step itself, x' = x + h v, v' = (1 - G h) v + h (-x' + n) + e, in terms of the midpoints.
x, v, eta = sp.symbols("x v eta")
q = x + h / 2 * v
x1 = x + h * v
v1 = (1 - a) * v - h * x1 + eta
q1 = x1 + h / 2 * v1
check("S2 step", sp.Matrix([q1, v1]) - (A * sp.Matrix([q, v]) + beta * eta))

# An exact run of the recursion in two dimensions from a start that is not diagonal.
G, hh = sp.Rational(7, 5), sp.Rational(1, 2)
Sig = sp.Matrix([[3, 1], [1, sp.Rational(1, 2)]])
s2 = Sig.trace() / 2
assert G >= hh * s2 / 2 and hh**2 + 2 * G * hh < 4
Q = hh**2 * Sig + (2 * G * hh - hh**2 * s2) * sp.eye(2)
AA = sp.kronecker_product(A.subs({a: G * hh, h: hh}), sp.eye(2))
bb = sp.kronecker_product((beta * beta.T).subs(h, hh), Q)
C = sp.Matrix(4, 4, lambda i, j: sp.Rational(1, 1 + i + j) * 5)
AN, bN, CN = AA.evalf(40), bb.evalf(40), C.evalf(40)
for _ in range(400):
    CN = AN * CN * AN.T + bN
r = hh * s2 / (2 * G)
S = (1 - r) * sp.eye(2) + r * Sig / s2
err = max(abs(e) for e in (CN[:2, :2] - S.evalf(40)))
assert err < sp.Float("1e-25"), err
VV = V.subs({a: G * hh, h: hh})
err = max(abs(e) for e in (CN[2:, 2:] - (VV * S).evalf(40)))
assert err < sp.Float("1e-25"), err
count += 2
print("ok S2 run of the recursion, r =", r)

# S3. The balanced kick, for one eigenvalue zz of Z and one eigenvalue l of H.
zz, l = sp.symbols("zz l", positive=True)
P = 1 / (1 + zz / 4)
K = (1 - zz / 4) / (1 + zz / 4)
check("S3 K = 2P - 1", K - (2 * P - 1))
check("S3 P Z P = 1 - K^2", P * zz * P - (1 - K**2))
M = 1 / (1 - h**2 * l / 4)
check("S3 Cov(y)", 1 / l + h**2 / 4 * M - M / l)
check("S3 Cov(w, y)", h / 2 * M - h / 2 * l * M / l)
check("S3 Cov(w)", M - h**2 / 4 * l * M - 1)

# S4. Two halves: X1, X2 take two values each, independently, with matrices that do not commute.
ent = sp.symbols("p0:3 q0:3")
U1 = sp.Matrix([[ent[0], ent[1]], [ent[1], ent[2]]])
U2 = sp.Matrix([[ent[3], ent[4]], [ent[4], ent[5]]])
w = sp.symbols("w")  # probability of the first value
I2 = sp.eye(2)
vals = [(U1, w), (U2, 1 - w)]
Z = sum((X * pr for X, pr in vals), sp.zeros(2))
lhs, rhs = sp.zeros(2), (I2 - Z / 2) ** 2
for (X1, p1), (X2, p2) in itertools.product(vals, vals):
    lhs += p1 * p2 * (I2 - (X1 + X2) / 4) ** 2
    rhs += p1 * p2 * (X1 - X2) ** 2 / 16
check("S4 two halves", lhs - rhs)
X1, X2 = sp.symbols("X1 X2", commutative=False)
D2 = (X1 - X2) ** 2
B0 = 1 - (X1 + X2) / 4
full = sp.expand((B0 - D2 / 32) ** 2)
split = sp.expand(B0**2 - D2 / 16 + ((X1 + X2) * D2 + D2 * (X1 + X2)) / 128 + D2**2 / 1024)
assert sp.expand(full - split) == 0
count += 1
print("ok S4 friction to third order")

# S4. Spread of one estimate: exact mean over all batches of n draws from a law on four points in the plane.
pts = [sp.Matrix([1, 2]), sp.Matrix([-2, 1]), sp.Matrix([3, -1]), sp.Matrix([-2, -2])]
assert sum(pts, sp.zeros(2, 1)) == sp.zeros(2, 1)
S1 = sum((u * u.T for u in pts), sp.zeros(2)) / 4
e = sp.Matrix([2, -3])
for n in (2, 3, 4):
    tot, mean = 0, sp.zeros(2)
    for batch in itertools.product(pts, repeat=n):
        m = sum(batch, sp.zeros(2, 1)) / n
        Zh = sum(((u - m) * (u - m).T for u in batch), sp.zeros(2)) / (n * (n - 1))
        mean += Zh
        tot += ((Zh - S1 / n) * e).dot((Zh - S1 / n) * e)
    tot, mean = sp.Rational(tot) / 4**n, mean / 4**n
    four = sum((u.dot(u) * u.dot(e) ** 2 for u in pts)) / sp.Integer(4)
    se = S1 * e
    form = (four - se.dot(se) + (S1.trace() * e.dot(se) + se.dot(se)) / (n - 1)) / sp.Integer(n) ** 3
    assert mean == S1 / n and sp.nsimplify(tot - form) == 0, (n, tot, form)
    count += 1
    print("ok S4 spread, n =", n)

# S4. The kicks of the two other methods to second order: Zh = z + t d with E d = 0, E d^2 = vz, W = h^2 n^2 with mean z independent of d.
# mCCAdL damps after the kick, so its factor exp(-Zh / 2) also multiplies the noise.
t, d, vz, zs = sp.symbols("t d vz zs")


def second_order(expr: sp.Expr) -> sp.Expr:
    """Mean over d of an expression in t up to order two, where z = t zs."""
    ser = sp.series(expr, t, 0, 3).removeO()
    pol = sp.Poly(sp.expand(ser), d)
    moments = {0: 1, 1: 0, 2: vz}
    return sum(c * moments[k[0]] for k, c in pol.terms())


Zh = t * (zs + d)
ex = second_order(sp.exp(-Zh) * (1 + t * zs))
check("S4 mCCAdL", sp.expand(ex - (1 - t**2 * zs**2 / 2 + t**2 * vz / 2)))
Zn, Wn = sp.symbols("Zn Wn", commutative=False)
half = 1 - t * Zn / 2 + t**2 * Zn**2 / 8
prod = sp.expand(half * (1 + t * Wn) * half)
main = 1 - t * Zn + t * Wn + t**2 * Zn**2 / 2 - t**2 * (Zn * Wn + Wn * Zn) / 2
assert all(sp.expand(prod - main).coeff(t, k) == 0 for k in range(3))
count += 1
print("ok S4 mCCAdL with matrices that do not commute")
Ph = 1 / (1 + Zh / 4)
ex = second_order((2 * Ph - 1) ** 2 + Ph**2 * t * zs)
check("S4 NOGIN", sp.expand(ex - (1 + t**2 * vz / 2)))
ex = second_order((1 - Zh / 2) ** 2) + t * zs
check("S4 one estimate", sp.expand(ex - (1 + t**2 * zs**2 / 4 + t**2 * vz / 4)))
print(count, "checks passed")
