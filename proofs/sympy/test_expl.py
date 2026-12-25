"""Constants of the bound for the leading bias coefficient (SymPy).

L0 = v.grad_x + s.grad_v + gamma (Lap_v - v.grad_v), s = -grad L, rho = exp(-L) N(0, I).
"""
import itertools
import sympy as sp

D = 2
x = sp.symbols("x0:%d" % D)
v = sp.symbols("v0:%d" % D)
g, h = sp.symbols("gamma h")


def poly(name, var, deg):
    """A generic polynomial with symbolic coefficients."""
    out = 0
    for p in itertools.product(range(deg + 1), repeat=len(var)):
        if 0 < sum(p) <= deg:
            out += sp.Symbol(name + "_" + "".join(map(str, p))) * sp.prod([a**k for a, k in zip(var, p)])
    return out


def test_series():
    """The h^3 coefficient of the palindromic step minus L0^3/6, in a free algebra."""
    O, A, F = sp.symbols("O A F", commutative=False)

    def ex(X, c):
        return [sp.Integer(1), c * X, c**2 * X * X / 2, c**3 * X * X * X / 6]

    def mul(a, b):
        return [sp.expand(sum(a[i] * b[k - i] for i in range(k + 1))) for k in range(4)]

    hf = sp.Rational(1, 2)
    step = [sp.Integer(1), 0, 0, 0]
    for fac in (ex(O, hf), ex(A, hf), ex(F, 1), ex(A, hf), ex(O, hf)):
        step = mul(step, fac)
    L = O + A + F
    com = lambda a, b: a * b - b * a
    B = A + F
    C1 = -com(A, com(A, F)) / 24 + com(F, com(F, A)) / 12
    C2 = -com(O, com(O, B)) / 24 + com(B, com(B, O)) / 12
    assert sp.expand(step[1] - L) == 0
    assert sp.expand(step[2] - L * L / 2) == 0
    assert sp.expand(step[3] - L * L * L / 6 - C1 - C2) == 0


def test_words():
    """The h^3 coefficient as words with mean zero and two nested commutators, as in the paper."""
    O, A, F = sp.symbols("O A F", commutative=False)
    com = lambda a, b: a * b - b * a
    C, L = A + F, O + A + F
    P1 = L * L / 6
    P2 = (C * C + C * O) / 12 - O * C / 24
    P3 = C * O / 12 - O * O / 24 - O * C / 6
    C1 = -com(A, com(A, F)) / 24 + com(F, com(F, A)) / 12
    C2 = -com(O, com(O, C)) / 24 + com(C, com(C, O)) / 12
    val = L * P1 + O * P2 + C * P3 - com(A, com(A, F)) / 24 - com(F, com(A, F)) / 12
    assert sp.expand(val - L * L * L / 6 - C1 - C2) == 0


def setup():
    U = poly("u", x, 4)
    s = [-sp.diff(U, a) for a in x]
    H = sp.hessian(U, x)
    return U, s, H


def test_fields():
    """The commutators as first-order operators."""
    U, s, H = setup()
    phi = sp.Function("phi")(*x, *v)
    A = lambda f: sum(v[i] * sp.diff(f, x[i]) for i in range(D))
    F = lambda f: sum(s[i] * sp.diff(f, v[i]) for i in range(D))
    com = lambda P, Q: (lambda f: P(Q(f)) - Q(P(f)))
    C1 = -com(A, com(A, F))(phi) / 24 + com(F, com(F, A))(phi) / 12
    Hv = [sum(H[i, j] * v[j] for j in range(D)) for i in range(D)]
    Hs = [sum(H[i, j] * s[j] for j in range(D)) for i in range(D)]
    vHv = sum(v[i] * Hv[i] for i in range(D))
    X = [-Hv[i] / 12 for i in range(D)]
    Y = [sp.diff(vHv, x[i]) / 24 + Hs[i] / 6 for i in range(D)]
    field = sum(X[i] * sp.diff(phi, x[i]) + Y[i] * sp.diff(phi, v[i]) for i in range(D))
    assert sp.simplify(sp.expand(C1.doit() - field)) == 0
    # adjoint of the field at the constant function, and the field in the velocity alone
    adj = -sum(sp.diff(X[i], x[i]) + sp.diff(Y[i], v[i]) for i in range(D)) + sum(-X[i] * s[i] + Y[i] * v[i] for i in range(D))
    lapU = sum(sp.diff(U, a, 2) for a in x)
    W0 = [Hs[i] / 4 + sp.diff(lapU, x[i]) / 12 + sp.diff(vHv, x[i]) / 24 for i in range(D)]
    adjW = sum(-sp.diff(W0[i], v[i]) + W0[i] * v[i] for i in range(D))
    assert sp.expand(adj - adjW) == 0


def gauss(p):
    """Mean over v ~ N(0, I) of a polynomial in v."""
    P = sp.Poly(sp.expand(p), *v)
    out = 0
    for mon, c in P.terms():
        t = c
        for k in mon:
            t *= 0 if k % 2 else sp.factorial2(k - 1) if k else 1
        out += t
    return sp.expand(out)


def test_second_moment():
    """E|W|^2 for W_k = d_k + v.G_k v - tr G_k is |d|^2 + 2 sum |G_k|^2."""
    d = sp.symbols("d0:%d" % D)
    tot, val = 0, 0
    for k in range(D):
        G = sp.Matrix(D, D, lambda i, j: sp.Symbol("G%d%d%d" % (k, min(i, j), max(i, j))))
        q = d[k] + sum(v[i] * G[i, j] * v[j] for i in range(D) for j in range(D)) - G.trace()
        tot += gauss(q * q)
        val += d[k] ** 2 + 2 * sum(G[i, j] ** 2 for i in range(D) for j in range(D))
    assert sp.expand(tot - val) == 0


def test_noise_parts():
    """Gaussian integration by parts for the two noise terms, with a polynomial a . n = psi(v)."""
    n = sp.symbols("n0:%d" % D)
    Sg = sp.Matrix(D, D, lambda i, j: sp.Symbol("S%d%d" % (min(i, j), max(i, j))))
    phi = poly("c", v, 5)
    dn = lambda f: sum(n[i] * sp.diff(f, v[i]) for i in range(D))
    nv = sum(n[i] * v[i] for i in range(D))
    nn = sum(a * a for a in n)
    lhs = gauss(dn(dn(dn(phi))))
    assert sp.expand(lhs - gauss((nv**2 - nn) * dn(phi))) == 0
    Sv = [sum(Sg[i, j] * v[j] for j in range(D)) for i in range(D)]
    psi = dn(phi)
    lhs = gauss(sum(Sv[i] * sp.diff(psi, v[i]) for i in range(D)))
    assert sp.expand(lhs - gauss((sum(v[i] * Sv[i] for i in range(D)) - Sg.trace()) * psi)) == 0


def test_halves():
    """Third moments of the halves estimate: B draws with a two-point law, exact enumeration."""
    p = sp.Rational(1, 3)
    law = {sp.Rational(2): p, sp.Rational(-1): 1 - p}  # mean zero
    assert sum(a * w for a, w in law.items()) == 0
    T2 = sum(a**2 * w for a, w in law.items())
    T3 = sum(a**3 * w for a, w in law.items())
    for m in (2, 3):
        B = 2 * m
        n3 = Sn = S1 = n2 = 0
        for e in itertools.product(law, repeat=B):
            w = sp.prod([law[a] for a in e])
            nb = sum(e) / B
            Sb = 0
            for half in (e[:m], e[m:]):
                mean = sum(half) / m
                Sb += sp.Rational(1, 2) * sum((a - mean) ** 2 for a in half) / (m * (m - 1)) / 2
            n3 += w * nb**3
            Sn += w * Sb * nb
            S1 += w * Sb
            n2 += w * nb**2
        assert n2 == T2 / B and S1 == T2 / B
        assert n3 == T3 / B**2
        assert Sn == T3 / B**2
    # the contribution G = E[(n n / 6 - S / 2) n] = - T3 / (3 B^2)
    assert sp.Rational(1, 6) - sp.Rational(1, 2) == -sp.Rational(1, 3)


if __name__ == "__main__":
    k = 0
    for name, f in list(globals().items()):
        if name.startswith("test_"):
            f()
            k += 1
            print("ok", name)
    print(k, "checks")
