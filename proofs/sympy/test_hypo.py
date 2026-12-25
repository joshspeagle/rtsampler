"""Exact checks for the bounds on a solution of the Poisson equation at every friction (SymPy).

L0 = v.grad_x + s.grad_v + gamma (Lap_v - v.grad_v), s = -grad L, Lam = Lap + s.grad, H = Hess L.
"""
import itertools
import sympy as sp

D = 2
x = sp.symbols("x0:%d" % D)
v = sp.symbols("v0:%d" % D)
g, m = sp.symbols("gamma m", positive=True)


def poly(name, var, deg):
    """A generic polynomial with symbolic coefficients."""
    out = 0
    for p in itertools.product(range(deg + 1), repeat=len(var)):
        if 0 < sum(p) <= deg:
            out += sp.Symbol(name + "_" + "".join(map(str, p))) * sp.prod([a**k for a, k in zip(var, p)])
    return out


U = poly("u", x, 4)
s = [-sp.diff(U, a) for a in x]
H = sp.hessian(U, x)


def lam(f):
    return sum(sp.diff(f, a, 2) + s[i] * sp.diff(f, a) for i, a in enumerate(x))


def gen(f):
    return sum(v[i] * sp.diff(f, x[i]) + s[i] * sp.diff(f, v[i]) + g * (sp.diff(f, v[i], 2) - v[i] * sp.diff(f, v[i])) for i in range(D))


def gauss(p, var, scale=1):
    """Mean of a polynomial over independent centered normal variables with variance `scale`."""
    out = 0
    for mon, c in sp.Poly(sp.expand(p), *var).terms():
        for k in mon:
            c *= 0 if k % 2 else (sp.factorial2(k - 1) if k else 1) * scale ** sp.Rational(k, 2)
        out += c
    return sp.expand(out)


def test_commutator():
    """Lam d_i psi = d_i Lam psi + (H grad psi)_i."""
    psi = poly("p", x, 4)
    for i in range(D):
        d = lam(sp.diff(psi, x[i])) - sp.diff(lam(psi), x[i]) - sum(H[i, j] * sp.diff(psi, x[j]) for j in range(D))
        assert sp.expand(d) == 0


def test_square():
    """L0 (chi^2) = 2 chi L0 chi + 2 gamma |grad_v chi|^2."""
    chi = poly("c", x + v, 2)
    assert sp.expand(gen(chi**2) - 2 * chi * gen(chi) - 2 * g * sum(sp.diff(chi, a) ** 2 for a in v)) == 0


def test_field():
    """The identity E[phi Lam psi] = -E[phi_v . W] with W = gamma grad psi + Hess psi v, and the mean square of W over v.

    With G = v.grad psi: L0 G = v.Hess psi v + s.grad psi - gamma G, and integration by parts in v moves v from phi G and
    phi (v.Hess psi v - Lap psi) to phi_v."""
    psi, phi = poly("p", x, 3), poly("q", x + v, 3)
    G = sum(v[i] * sp.diff(psi, x[i]) for i in range(D))
    P = sp.hessian(psi, x)
    quad = sum(v[i] * P[i, j] * v[j] for i in range(D) for j in range(D))
    drift = sum(s[i] * sp.diff(psi, x[i]) for i in range(D))
    assert sp.expand(gen(G) - quad - drift + g * G) == 0
    assert gauss(phi * G - sum(sp.diff(phi, v[i]) * sp.diff(psi, x[i]) for i in range(D)), v) == 0
    assert gauss(phi * (quad - P.trace()) - sum(sp.diff(phi, v[i]) * P[i, j] * v[j] for i in range(D) for j in range(D)), v) == 0
    a = sp.symbols("a0:%d" % D)
    A = sp.Matrix(D, D, lambda i, j: sp.Symbol("A%d%d" % (min(i, j), max(i, j))))
    W = [g * a[i] + sum(A[i, j] * v[j] for j in range(D)) for i in range(D)]
    square = g**2 * sum(b * b for b in a) + sum(A[i, j] ** 2 for i in range(D) for j in range(D))
    assert sp.expand(gauss(sum(w * w for w in W), v) - square) == 0


def Csq(eta, lp):
    return (1 + sp.Max(g**2 - eta, 0) / lp) / g**2


def test_constant():
    """For eta = lambda_pi = m the constant is max(1 / gamma, 1 / sqrt(m)). It is below 1.43 at gamma = 0.7, m = 1."""
    for a in (sp.Rational(1, 9), sp.Rational(1, 2), 1, 2, 3, 10):
        for b in (sp.Rational(1, 7), sp.Rational(1, 2), 1, 2, 5):
            assert Csq(m, m).subs({g: a, m: b}) == max(1 / sp.Rational(a) ** 2, 1 / sp.Rational(b))
    c = Csq(m, m).subs({g: sp.Rational(7, 10), m: 1})
    assert c == sp.Rational(10, 7) ** 2 and sp.Rational(10, 7) < sp.Rational(143, 100)
    assert 2 * sp.Rational(7, 10) * c == sp.Rational(20, 7) and sp.Rational(20, 7) < sp.Rational(286, 100)


def test_equality():
    """L = m |x|^2 / 2, f = e.x: phi = -(gamma / m) e.x - e.v / m attains both bounds with C^2 = 1 / m, if gamma^2 >= m."""
    e = sp.symbols("e0:%d" % D)
    ex, ev = sum(a * b for a, b in zip(e, x)), sum(a * b for a, b in zip(e, v))
    phi = -g / m * ex - ev / m
    L0 = sum(v[i] * sp.diff(phi, x[i]) - m * x[i] * sp.diff(phi, v[i]) + g * (sp.diff(phi, v[i], 2) - v[i] * sp.diff(phi, v[i])) for i in range(D))
    assert sp.expand(L0 - ex) == 0
    E = lambda q: gauss(gauss(q, v), x, 1 / m)
    var, c2 = E(ex**2), 1 / m
    assert E(phi) == 0
    assert sp.simplify(E(sum(sp.diff(phi, a) ** 2 for a in v)) - c2 * var) == 0
    assert sp.simplify(E(phi**2) - (1 + g**2 * c2) * c2 * var) == 0


def test_two_sided():
    """L = m |x|^2 / 2, f = (e.x)^2: the solutions psi and phi, phi_v = W / gamma, V(f) = |e|^4 / m^3, E|Hess psi|^2 = |e|^4 / m^2,
    and equality in the upper bound. At gamma = 0.7, m = 1 the leading term is less than 7% above its minimum at gamma = 1."""
    e = sp.symbols("e0:%d" % D)
    ex, ev = sum(a * b for a, b in zip(e, x)), sum(a * b for a, b in zip(e, v))
    e2 = sum(a * a for a in e)
    E = lambda q: gauss(gauss(q, v), x, 1 / m)
    psi = -(ex**2) / (2 * m)
    phi = -(1 / (2 * g) + g / (2 * m)) * ex**2 - ex * ev / m - ev**2 / (2 * g * m)
    F = ex**2 - e2 / m
    lap = sum(sp.diff(psi, a, 2) - m * a * sp.diff(psi, a) for a in x)
    L0 = sum(v[i] * sp.diff(phi, x[i]) - m * x[i] * sp.diff(phi, v[i]) + g * (sp.diff(phi, v[i], 2) - v[i] * sp.diff(phi, v[i])) for i in range(D))
    assert sp.expand(lap - F) == 0 and sp.expand(L0 - F) == 0
    P = sp.hessian(psi, x)
    W = [g * sp.diff(psi, x[i]) + sum(P[i, j] * v[j] for j in range(D)) for i in range(D)]
    assert all(sp.expand(sp.diff(phi, v[i]) - W[i] / g) == 0 for i in range(D))
    value, hess, var = E(sum(sp.diff(psi, a) ** 2 for a in x)), sum(c * c for c in P), E(F**2)
    assert sp.simplify(value - e2**2 / m**3) == 0 and sp.simplify(hess - e2**2 / m**2) == 0
    assert sp.simplify(hess - var + m * value) == 0
    lead = E(sum(sp.diff(phi, a) ** 2 for a in v))
    assert sp.simplify(lead - value - hess / g**2) == 0
    term = sp.simplify(2 * g * lead.subs(m, 1) / e2**2)
    assert sp.simplify(term - 2 * (g + 1 / g)) == 0
    assert term.subs(g, sp.Rational(7, 10)) / term.subs(g, 1) < sp.Rational(107, 100)


def test_best_friction():
    """The upper bound 2 gamma V + 2 (var - eta V) / gamma is smallest at gamma^2 = var / V - eta, with the value 4 gamma V.
    Twice this friction makes the lower bound 2 gamma V equal to that value."""
    V, w = sp.symbols("V w", positive=True)  # w = var - eta V
    up = 2 * g * V + 2 * w / g
    best = sp.sqrt(w / V)
    assert sp.simplify(sp.diff(up, g).subs(g, best)) == 0 and sp.simplify(sp.diff(up, g, 2) - 4 * w / g**3) == 0
    assert sp.simplify(up.subs(g, best) - 4 * best * V) == 0
    assert sp.simplify((2 * g * V).subs(g, 2 * best) - up.subs(g, best)) == 0


def test_coin():
    """Logistic regression with coin tosses: the likelihood of a label, the range of its negative logarithm and the curvature."""
    t = sp.Symbol("t", real=True)
    q = sp.Symbol("q", positive=True)
    z = sp.Symbol("z", positive=True)  # z = exp(-t)
    r = q / (2 - q)  # exp(-c)
    assert sp.simplify(q / 2 + (1 - q) / (1 + z) - (1 - q / 2) * (1 + r * z) / (1 + z)) == 0
    ratio = (1 + z) / (1 + r * z)  # exp of the negative logarithm
    assert sp.limit(ratio, z, 0) == 1 and sp.simplify(sp.limit(ratio.subs(q, sp.Rational(1, 3)), z, sp.oo) - 1 / r.subs(q, sp.Rational(1, 3))) == 0
    assert sp.simplify(sp.diff(ratio, z) - (1 - r) / (1 + r * z) ** 2) == 0  # increasing in z because r < 1
    c = sp.Symbol("c", positive=True)
    sg = lambda a: 1 / (1 + sp.exp(-a))
    f = sp.log(1 + sp.exp(-t)) - sp.log(1 + sp.exp(-t - c))
    sl = lambda a: sg(a) * (1 - sg(a))  # lies in [0, 1/4]
    assert sp.simplify(sp.expand(sp.diff(f, t, 2) - sl(t) + sl(t + c)).rewrite(sp.exp)) == 0
    y = sp.Symbol("y")
    assert sp.expand(sp.Rational(1, 4) - y * (1 - y) - (y - sp.Rational(1, 2)) ** 2) == 0


if __name__ == "__main__":
    k = 0
    for name, f in list(globals().items()):
        if name.startswith("test_"):
            f()
            k += 1
            print("ok", name)
    print(k, "checks")
