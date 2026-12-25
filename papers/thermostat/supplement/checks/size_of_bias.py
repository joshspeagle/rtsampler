"""Checks the algebra of section S6 of Online Appendix 1 (size of the bias).

1. Terms of third order in the symmetric step without noise, with operators that do not commute.
2. The commutators of drift and kick for a general loss in two dimensions.
3. The mean of the third-order term under the target for a loss that is not quadratic, by quadrature.
4. Third moments of a batch and of its two halves, by enumeration.
5. The recursion for two copies of the auxiliary chain.
"""

import itertools

import numpy as np
import sympy as sp

count = 0


def ok(name: str, cond: bool) -> None:
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


# 1. exp(hO/2) exp(hA/2) exp(hB) exp(hA/2) exp(hO/2) to third order.
A, B, O = sp.symbols("A B O", commutative=False)
h = sp.symbols("h")


def expo(X: sp.Expr) -> list:
    """Coefficients of 1, h, h^2, h^3 in exp(h X)."""
    return [sp.Integer(1), X, X**2 / 2, X**3 / 6]


def mul(p: list, q: list) -> list:
    """Product of two series that are cut after h^3."""
    return [sp.expand(sum(p[i] * q[k - i] for i in range(k + 1))) for k in range(4)]


ser = expo(O / 2)
for X in (A / 2, B, A / 2, O / 2):
    ser = mul(ser, expo(X))
L0 = A + B + O
C = A + B


def com(P: sp.Expr, Q: sp.Expr) -> sp.Expr:
    """Commutator."""
    return sp.expand(P * Q - Q * P)


ok("first order", sp.expand(ser[1] - L0) == 0)
ok("second order", sp.expand(ser[2] - L0**2 / 2) == 0)
T0 = (
    L0 * L0**2 / 6
    + O * (C**2 / 12 + C * O / 12 - O * C / 24)
    + C * (C * O / 12 - O**2 / 24 - O * C / 6)
    - com(A, com(A, B)) / 24
    - com(B, com(A, B)) / 12
)
ok("third order", sp.expand(ser[3] - T0) == 0)

# 2. The commutators for a general loss of two variables.
x1, x2, v1, v2 = sp.symbols("x1 x2 v1 v2")
X, V = sp.Matrix([x1, x2]), sp.Matrix([v1, v2])
Lf = sp.Function("L")(x1, x2)
ph = sp.Function("phi")(x1, x2, v1, v2)
s = -sp.Matrix([Lf.diff(t) for t in X])
H = sp.hessian(Lf, X)


def opA(f: sp.Expr) -> sp.Expr:
    """Drift, v . grad_x."""
    return sum(V[i] * sp.diff(f, X[i]) for i in range(2))


def opB(f: sp.Expr) -> sp.Expr:
    """Kick, s . grad_v."""
    return sum(s[i] * sp.diff(f, V[i]) for i in range(2))


def opE(f: sp.Expr) -> sp.Expr:
    """The commutator of drift and kick."""
    return opA(opB(f)) - opB(opA(f))


gx, gv = sp.Matrix([ph.diff(t) for t in X]), sp.Matrix([ph.diff(t) for t in V])
vHv = (V.T * H * V)[0]
ok("[A, B]", sp.simplify((opE(ph) + s.dot(gx) + (H * V).dot(gv)).doit()) == 0)
lhs = opA(opE(ph)) - opE(opA(ph))
rhs = 2 * (H * V).dot(gx) - sum(sp.diff(vHv, X[i]) * gv[i] for i in range(2))
ok("[A, [A, B]]", sp.simplify((lhs - rhs).doit()) == 0)
lhs = opB(opE(ph)) - opE(opB(ph))
ok("[B, [A, B]]", sp.simplify((lhs + 2 * (H * s).dot(gv)).doit()) == 0)

# 3. The mean of T0 phi for L = x^2/2 + x^4/4 in one dimension.
x, v, g = sp.symbols("x v g")
L1 = x**2 / 2 + x**4 / 4
s1, H1 = -L1.diff(x), L1.diff(x, 2)


def op(word: str, f: sp.Expr) -> sp.Expr:
    """Applies a product of operators, the last letter first."""
    for c in reversed(word):
        if c == "A":
            f = v * f.diff(x)
        elif c == "B":
            f = s1 * f.diff(v)
        else:
            f = g * (f.diff(v, 2) - v * f.diff(v))
        f = sp.expand(f)
    return f


def apply(expr: sp.Expr, f: sp.Expr) -> sp.Expr:
    """Applies a noncommutative polynomial in A, B, O to f."""
    tot = 0
    for term in sp.Add.make_args(sp.expand(expr)):
        cf, nc = term.args_cnc()
        word = "".join(str(b.args[0]) * int(b.args[1]) if b.is_Pow else str(b) for b in nc)
        tot += sp.Mul(*cf) * op(word, f)
    return sp.expand(tot)


grid = np.linspace(-6, 6, 4001)
w = np.exp(-(grid**2 / 2 + grid**4 / 4))
w /= w.sum()
mom = [float((w * grid**k).sum()) for k in range(40)]
vm = [float(sp.factorial2(k - 1)) if k % 2 == 0 and k > 0 else float(k == 0) for k in range(40)]


def mean(f: sp.Expr) -> float:
    """Mean over the target, for polynomials in x and v at g = 0.7."""
    pol = sp.Poly(sp.expand(f.subs(g, sp.Rational(7, 10))), x, v)
    return sum(float(c) * mom[a] * vm[b] for (a, b), c in pol.terms())


W0 = H1 * s1 / 4 + sp.diff(L1, x, 3) / 12 + sp.diff(v**2 * H1, x) / 24
for f in (x * v, x**3 * v, x**2 * v**2 + x * v**3, x**5 * v + v**3 * x):
    a, b = mean(apply(ser[3], f)), mean(f.diff(v) * W0)
    ok(f"mean of T0 on {f}: {a:.10f}", abs(a - b) < 1e-9 * (1 + abs(a)) and abs(b) > 1e-3)

# 4. Third moments of a batch: scalar errors p = e . eps and q = u . eps from three points.
pts = [(sp.Integer(1), sp.Integer(2)), (sp.Integer(-3), sp.Integer(1)), (sp.Integer(2), sp.Integer(-3))]
T3 = sum(p**2 * q for p, q in pts) / 3
for Bs in (4, 6):
    m = Bs // 2
    m1, m2 = 0, 0
    for half in itertools.product(pts, repeat=m):
        nu_e, nu_u = sum(p for p, _ in half) / sp.Integer(m), sum(q for _, q in half) / sp.Integer(m)
        Xa = sp.Rational(2, Bs * (Bs - 2)) * sum((p - nu_e) ** 2 for p, _ in half)
        m1 += nu_e**2 * nu_u
        m2 += Xa * nu_u
    m1, m2 = m1 / 3**m, m2 / 3**m
    ok(f"third moments of a half, B = {Bs}", m1 == sp.Rational(4, Bs**2) * T3 and m2 == sp.Rational(2, Bs**2) * T3)

# 5. Two copies of the auxiliary chain.
d, e, p, Hb, gam = sp.symbols("d e p Hb gamma")
hh = (1 - p**2) / gam  # gamma h = 1 - p^2
e1 = p**2 * e - hh * Hb * d
d1 = d + hh * e1
u = (1 - p) * d + hh * p * e
wv = (1 - p) ** 2 * d - hh**2 * Hb * d
u1 = (1 - p) * d1 + hh * p * e1
ok("u after one step", sp.simplify(u1 - (p * u + wv)) == 0)
ok("d after one step", sp.simplify(d1 - (p * d + u1)) == 0)
ok("sign", sp.factor((1 - p) ** 2 - gam**2 * hh**2 / 4 - (1 - p) ** 3 * (3 + p) / 4) == 0)
print(count, "checks passed")
