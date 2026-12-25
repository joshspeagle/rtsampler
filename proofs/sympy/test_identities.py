"""Exact checks of closed forms and algebraic identities in Appendices A to H."""

import itertools

import sympy as sp


def test_kick_solves_the_kick_equation():
    # thm:kick(i),(iv): cosine and normalizer along the kick at |g| = 1.
    t, s0 = sp.symbols("t s0", real=True)
    z = sp.cosh(t) + s0 * sp.sinh(t)
    cos_t = (s0 * sp.cosh(t) + sp.sinh(t)) / z
    assert sp.simplify(sp.diff(cos_t, t) - (1 - cos_t**2)) == 0
    assert sp.simplify(sp.diff(sp.log(z), t) - cos_t) == 0


def test_splitting_lemma_divergences():
    # lem:splitting, with X, Y noncommuting and div X = q = -div Y.
    X, Y = sp.symbols("X Y", commutative=False)

    def br(a, b):
        """Bracket of (operator, divergence) pairs; divergences act on q."""
        return (sp.expand(a[0] * b[0] - b[0] * a[0]), sp.expand(a[0] * b[1] - b[0] * a[1]))

    x, y = (X, sp.Integer(1)), (Y, sp.Integer(-1))
    xxy, yyx = br(x, br(x, y)), br(y, br(y, x))
    assert sp.expand(xxy[1] - (-X**2 - 2 * X * Y + Y * X)) == 0
    assert sp.expand(yyx[1] - (Y**2 + 2 * Y * X - X * Y)) == 0
    r = sp.Rational
    for al, be, bra, tail in [
        (r(-1, 24), r(1, 12), X / 24 + Y / 12, -r(1, 12)),
        (r(1, 12), r(-1, 24), -X / 12 - Y / 24, None),
    ]:
        div = al * xxy[1] + be * yyx[1]
        rest = sp.expand(div - (X + Y) * bra)
        k = sp.symbols("k")
        sol = sp.solve(sp.Poly(sp.expand((rest - k * (X * Y - Y * X)).subs(
            {X * Y: sp.Symbol("a"), Y * X: sp.Symbol("b")})), sp.Symbol("a"),
            sp.Symbol("b")).coeffs(), k, dict=True)
        assert sol, "remainder is not a multiple of [X, Y] q"
        if tail is not None:
            assert sol[0][k] == tail


def test_limit_map_fixed_point_and_trace():
    # thm:limit-chain(i),(ii).
    hp, dl = sp.symbols("h delta", positive=True)
    r, j = sp.symbols("r j", real=True)
    s = sp.symbols("s", positive=True)  # s = tanh(delta/2)
    A = lambda a, b: (a + hp * b + hp**2 / 4, b + hp / 2)
    r1, j1 = A(r, j)
    kick = sp.sqrt(r1) * sp.tanh(sp.atanh(j1 / sp.sqrt(r1)) - hp * sp.sqrt(r1))
    F = sp.Matrix(A(r1, kick))
    J = F.jacobian([r, j])
    for hv in (sp.Rational(1, 2), sp.Rational(3, 2), sp.Rational(21, 10)):
        d = sp.nsolve(2 * dl * sp.tanh(dl / 2) - hv**2, dl, float(hv), prec=40)
        rc = d / sp.sinh(d)
        at = {hp: hv, r: rc, j: sp.Float(0, 40)}
        assert max(abs(x) for x in (F - sp.Matrix([r, j])).subs(at).evalf(30)) < 1e-25
        Jn = J.subs(at).evalf(30)
        assert abs(Jn.det() - 1) < 1e-22
        assert abs(Jn.trace() - (-2 + (4 - hv**2) / sp.cosh(d / 2) ** 2)) < 1e-22


def test_circular_orbit_series():
    # R_c = 1 - h^2/6 + h^4/180 + h^6/3780 + O(h^8), x = h^2.
    x, d = sp.symbols("x d", positive=True)
    a = sp.symbols("a1:5")
    d2 = sum(k * x ** (i + 1) for i, k in enumerate(a))  # delta^2 as a series in x
    e = sp.symbols("e")
    two_d_tanh = sp.series(2 * d * sp.tanh(d / 2), d, 0, 10).removeO()
    eq = sp.expand(two_d_tanh.subs({d**8: e**4, d**6: e**3, d**4: e**2, d**2: e}).subs(e, d2) - x)
    sol = {}
    for n in range(1, 5):
        coeff = eq.coeff(x, n).subs(sol)
        sol[a[n - 1]] = sp.solve(coeff, a[n - 1])[0]
    rc = sp.series(d / sp.sinh(d), d, 0, 8).removeO()
    rc = rc.subs({d**6: e**3, d**4: e**2, d**2: e}).subs(e, d2).subs(sol)
    got = [sp.expand(rc).coeff(x, n) for n in range(4)]
    assert got == [1, sp.Rational(-1, 6), sp.Rational(1, 180), sp.Rational(1, 3780)]


def test_local_lyapunov_matrix():
    # lem:apx-local.
    g = sp.symbols("gamma", positive=True)
    A = sp.Matrix([[0, 2], [-1, -g]])
    P = sp.Matrix([[g / 4 + 3 / (4 * g), sp.Rational(1, 2)], [sp.Rational(1, 2), 3 / (2 * g)]])
    assert sp.simplify(A.T * P + P * A + sp.eye(2)) == sp.zeros(2)


def test_transverse_moment_polynomial():
    # res:collapse: characteristic polynomial of (E X^2, E XU, E U^2).
    k, G, om, mu = sp.symbols("k Gamma omega mu", positive=True)
    p, qq = (k - 2) * G, 2 * (k - 3) * G
    M = sp.Matrix([[0, 2, 0], [-(om**2), -p, 1], [0, -2 * om**2, -2 * p + 2 * G]])
    want = mu**3 + (p + qq) * mu**2 + (p * qq + 4 * om**2) * mu + 2 * om**2 * qq
    assert sp.expand((mu * sp.eye(3) - M).det() - want) == 0


def test_radial_autocorrelation_time():
    # res:radial.
    g = sp.symbols("gamma", positive=True)
    A = sp.Matrix([[0, 2], [-1, -g]])
    Sig = sp.diag(2, 1)
    assert sp.simplify(A * Sig + Sig * A.T + sp.diag(0, 2 * g)) == sp.zeros(2)
    assert sp.simplify(2 * (-A.inv() * Sig)[0, 0] / Sig[0, 0] - g) == 0


def test_ula_and_full_refresh_variances():
    h, s, V, a, b, C = sp.symbols("h sigma V a b C", positive=True)
    sol = sp.solve(sp.Eq(V, (1 - h**2 / 2) ** 2 * V + h**2 + h**4 * s**2 / 4), V)[0]
    assert sp.simplify(sol - (4 + s**2 * h**2) / (4 - h**2)) == 0
    var = (b**2 + C * (1 - a**2 - b**2)) / (1 - a**2)
    assert sp.simplify(var - (1 + (C - 1) * (1 - a**2 - b**2) / (1 - a**2))) == 0


def test_jitter_sums():
    # prop:jitter: the discrete identity at integer K, and the sinc averages.
    ph = sp.symbols("phi", positive=True)
    for K in (1, 2, 3, 5):
        lhs = sum(sp.cos(k * ph) for k in range(1, 2 * K + 1)) / (2 * K)
        rhs = sp.sin(K * ph) * sp.cos((2 * K + 1) * ph / 2) / (2 * K * sp.sin(ph / 2))
        for v in (sp.Rational(1, 3), sp.Rational(17, 10), sp.Rational(29, 10)):
            assert abs((lhs - rhs).subs(ph, v).evalf(40)) < 1e-35
    t, om, T, wd = sp.symbols("t omega T w", positive=True)
    lo, hi = (1 - wd) * T, (1 + wd) * T
    avg = sp.integrate(sp.cos(om * t), (t, lo, hi)) / (2 * wd * T)
    assert sp.simplify(sp.expand_trig(sp.expand(avg - sp.cos(om * T) * sp.sin(wd * om * T) / (wd * om * T)))) == 0


def test_sphere_fourth_moment_identity():
    # thm:aniso: E[u'Mu (D u'Cu - tr C)] for diagonal M, C in D = 4.
    D = 4
    M, C = sp.symbols("M1:5"), sp.symbols("C1:5")
    mom = lambda i, j: sp.Rational(3 if i == j else 1, D * (D + 2))
    lhs = sum(M[i] * D * C[j] * mom(i, j) for i, j in itertools.product(range(D), repeat=2))
    lhs -= sum(M) * sum(C) / sp.Integer(D)
    rhs = (sum(M) * sum(C) + 2 * sum(a * b for a, b in zip(M, C))) / sp.Integer(D + 2)
    rhs -= sum(M) * sum(C) / sp.Integer(D)
    assert sp.expand(lhs - rhs) == 0
