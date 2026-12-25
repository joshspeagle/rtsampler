"""Checks for claims in the running text of Sections 1 to 3 and Appendices A to C2."""

import itertools

import pytest
import sympy as sp

# ---------------------------------------------------------------- units and noise scalings


def test_eta_units():
    # eq:intro-eta and Section 1.2: eta = sigma^2 c h^2 / 12 = D/(D-1) sigma^2 h_perp^2 / 12, and the mean square of the
    # noisy tangent vector, (D-1)(c h sigma)^2 = c sigma^2 h^2 = D/(D-1) sigma^2 h_perp^2.
    D, sigma, hp = sp.symbols("D sigma h_perp", positive=True)
    c, h = 1 / (D - 1), hp * sp.sqrt(D)
    assert sp.simplify(sigma**2 * c * h**2 / 12 - D / (D - 1) * sigma**2 * hp**2 / 12) == 0
    square = (D - 1) * (c * h * sigma) ** 2
    assert sp.simplify(square - c * sigma**2 * h**2) == 0
    assert sp.simplify(square - D / (D - 1) * sigma**2 * hp**2) == 0
    # half of it per step over 1/h_perp steps is gamma_n = sigma^2 h_perp / 2 at large D
    assert sp.limit(square / 2 / hp, D, sp.oo) == sigma**2 * hp / 2


def test_noise_scalings():
    # Section 1.2: a budget eps for the shift gives sigma_c ~ h_perp^{-1} for ray tracing (shift sigma^2 h_perp^2 / 12)
    # and sigma_c ~ h_perp^{-1/2} for unadjusted HMC (shift k sigma^2 h_perp with a constant k at fixed trajectory angle).
    sigma, hp, eps, k = sp.symbols("sigma h_perp epsilon k", positive=True)
    rts = sp.solve(sp.Eq(sigma**2 * hp**2 / 12, eps), sigma)
    hmc = sp.solve(sp.Eq(k * sigma**2 * hp, eps), sigma)
    assert len(rts) == len(hmc) == 1
    assert sp.simplify(sp.diff(sp.log(rts[0]), hp) * hp) == -1
    assert sp.simplify(sp.diff(sp.log(hmc[0]), hp) * hp) == -sp.Rational(1, 2)


def test_direction_temperature():
    # Section 1.2: T_i = (gamma_r + gamma_n C_ii) / (gamma_r + gamma_n) is prop:temperatures(ii).
    gn, gr, C = sp.symbols("gamma_n gamma_r C", positive=True)
    upsilon = gn / (gn + gr)
    assert sp.simplify(1 + (C - 1) * upsilon - (gr + gn * C) / (gr + gn)) == 0


def test_kick_rapidity():
    # Section 2.3: delta = c h |y| at the typical radius sqrt(D-1) tends to h_perp.
    D, hp = sp.symbols("D h_perp", positive=True)
    delta = hp * sp.sqrt(D) * sp.sqrt(D - 1) / (D - 1)
    assert sp.simplify((delta / hp) ** 2 - D / (D - 1)) == 0
    assert sp.limit(delta, D, sp.oo) == hp


# ---------------------------------------------------------------- the penalty test with a wrong variance


def test_penalty_wrong_variance():
    # tab:synthesis: the penalty test is biased if the assumed variance is wrong. The estimate of the log ratio is
    # w + s Z, the test accepts with min(1, exp(w + s Z - r^2/2)), and r^2 is the assumed variance.
    # a(w) = E min(1, exp(w + s Z - r^2/2)) = Phi(t) + exp(w + (s^2 - r^2)/2) Phi(-t - s), t = (w - r^2/2)/s.
    w, z = sp.symbols("w z", real=True)
    s, r, x = sp.symbols("s r x", positive=True)
    phi = lambda y: sp.exp(-(y**2) / 2) / sp.sqrt(2 * sp.pi)
    Phi = lambda y: (1 + sp.erf(y / sp.sqrt(2))) / 2
    t = (w - r**2 / 2) / s
    a = Phi(t) + sp.exp(w + (s**2 - r**2) / 2) * Phi(-t - s)
    # the two parts of the integral: Z > -t gives Phi(t), Z < -t gives the tilted tail
    tilted = sp.exp(w + s * z - r**2 / 2) * phi(z) - sp.exp(w + (s**2 - r**2) / 2) * phi(z - s)
    assert sp.simplify(tilted) == 0
    # with the right variance the acceptance satisfies a(w) = e^w a(-w), which is detailed balance
    b = a.subs(r, s)
    assert sp.simplify(sp.expand((b - sp.exp(w) * b.subs(w, -w)).rewrite(sp.erf))) == 0
    # with a wrong variance it fails near w = 0: detailed balance needs a'(0)/a(0) = 1/2, and a'(0)/a(0) = B/(A + B)
    A, B = Phi(-r**2 / (2 * s)), sp.exp((s**2 - r**2) / 2) * Phi(r**2 / (2 * s) - s)
    assert sp.simplify(a.subs(w, 0) - A - B) == 0
    assert sp.simplify(sp.diff(a, w).subs(w, 0) - B) == 0
    # A = B at r = s. In k = r^2/(2s), log(B/A) has the derivative H(k) + H(s - k) - s with the hazard rate
    # H(y) = phi(y)/Phi(-y). H(y) > y for every y, so the derivative is positive and A = B only at r = s.
    assert sp.simplify((A - B).subs(r, s)) == 0
    k, y = sp.symbols("k y", real=True)
    H = lambda v: phi(v) / Phi(-v)
    logratio = s**2 / 2 - k * s + sp.log(Phi(k - s)) - sp.log(Phi(-k))
    assert sp.simplify(sp.diff(logratio, k) - (H(k) + H(s - k) - s)) == 0
    m = phi(y) - y * Phi(-y)  # H(y) > y says m > 0: m decreases to 0
    assert sp.simplify(sp.diff(m, y) + Phi(-y)) == 0
    assert sp.limit(m, y, sp.oo) == 0
    for q in (sp.Rational(1, 2), sp.Rational(9, 10), sp.Rational(11, 10), 2):
        gap = (B / (A + B)).subs({r: q, s: 1}).evalf(30) - sp.Rational(1, 2)
        assert (gap > 0) == (q > 1) and abs(gap) > sp.Rational(1, 100)


# ---------------------------------------------------------------- the clean bias on the Gaussian


def test_two_biases():
    # Section 3.2: static shadow marginal and refreshed chain at small S, at D = 3 and as D -> oo at fixed h_perp.
    D, h, hp = sp.symbols("D h h_perp", positive=True)
    static = -(h**2) / (6 * D) / (1 + h**2 / (6 * (D - 1)))
    lead = sp.series(static, h, 0, 4).removeO()
    refreshed = -(h**2) / (6 * (D - 1))
    assert sp.simplify(lead + h**2 / (6 * D)) == 0
    assert lead.subs(D, 3) == -(h**2) / 18 and refreshed.subs(D, 3) == -(h**2) / 12
    for f in (lead, refreshed):
        assert sp.limit(f.subs(h, hp * sp.sqrt(D)), D, sp.oo) == -(hp**2) / 6
    # Appendix C: the static bias is (D-1)/D times the refreshed one
    assert sp.simplify(lead / refreshed - (D - 1) / D) == 0


def test_shadow_marginal_from_the_tilt():
    # eq:shadow-marginal: under rho_0 the invariant m = R - q^2 is chi^2_{D-1} and independent of q ~ N(0, 1), and the
    # factor exp(-h^2 c m / 12) rescales it.
    D, h = sp.symbols("D h", positive=True)
    c = 1 / (D - 1)
    rescale = 1 / (1 + h**2 * c / 6)  # chi^2 density exp(-m/2) times exp(-h^2 c m / 12)
    second = (D - 1) * rescale + 1
    stated = 1 - h**2 / (6 * D) / (1 + h**2 / (6 * (D - 1)))
    assert sp.simplify(second / D - stated) == 0


def test_shadow_limit_differs_from_the_chain():
    # Appendix C: as D -> oo the shadow marginal tends to 1/(1 + h^2/6) and the chain to R_c = delta/sinh(delta) with
    # 2 delta tanh(delta/2) = h^2. The two agree through h^2 and differ by h^4/45 + O(h^6).
    D, hp, d = sp.symbols("D h_perp delta", positive=True)
    marginal = 1 - hp**2 / 6 / (1 + D * hp**2 / (6 * (D - 1)))
    assert sp.simplify(sp.limit(marginal, D, sp.oo) - 1 / (1 + hp**2 / 6)) == 0
    x = 2 * d * sp.tanh(d / 2)
    gap = sp.series(1 / (1 + x / 6) - d / sp.sinh(d) - x**2 / 45, d, 0, 6).removeO()
    assert sp.simplify(gap) == 0
    rc = sp.series(d / sp.sinh(d) - (1 - x / 6 + x**2 / 180), d, 0, 6).removeO()
    assert sp.simplify(rc) == 0


def test_first_correction():
    # Appendix C, simulations: at D = 8 and vartheta = 1 the S^2 term of eq:clean-series is -8/490 of the leading term,
    # so the magnitude of the bias is 1.6 per cent smaller than the law of res:largeD-bias at small steps.
    D, S = sp.symbols("D S", positive=True)
    lead = -1 / (6 * (D - 1))
    second = S**2 / (6 * (D - 1) ** 3 * (D + 2))
    ratio = sp.simplify((second / lead).subs(S, sp.sqrt(D)).subs(D, 8))
    assert ratio == -sp.Rational(8, 490)
    law = -D / (6 * (D - 1)) / D  # res:largeD-bias at small steps, in units of h^2
    assert sp.simplify(law - lead) == 0


def test_leapfrog_trace():
    # Section 3.3: leapfrog HMC on N(0, I_D) is stable for h < 2 and loses stability by period doubling at h = 2.
    h = sp.symbols("h", positive=True)
    drift, kick = sp.Matrix([[1, h / 2], [0, 1]]), sp.Matrix([[1, 0], [-h, 1]])
    M = (drift * kick * drift).expand()
    assert sp.expand(M.det()) == 1 and sp.expand(M.trace() - (2 - h**2)) == 0
    assert sp.solve(sp.Eq(M.trace(), -2), h) == [2]
    assert M.subs(h, 2).eigenvals() == {-1: 2}
    lam = sp.symbols("lambda")
    disc = sp.discriminant(M.charpoly(lam).as_expr(), lam)
    assert sp.simplify(disc - h**2 * (h**2 - 4)) == 0  # complex pair of modulus one for h < 2, real pair for h > 2


def test_epicyclic_ratio():
    # Appendix C: r'' = l^2/r^3 - Phi'(r) near a circular orbit. A flat rotation curve (Phi = v^2 log r) has the epicyclic
    # ratio sqrt 2, a harmonic potential (HMC on the Gaussian) the ratio 2. The ray flow has 2c against c.
    r, v, c = sp.symbols("r v c", positive=True)

    def ratio(potential):
        l2 = r**3 * sp.diff(potential, r)
        kappa2 = 3 * l2 / r**4 + sp.diff(potential, r, 2)
        return sp.sqrt(sp.simplify(kappa2 / (l2 / r**4)))

    assert ratio(v**2 * sp.log(r)) == sp.sqrt(2)
    assert ratio(r**2 / 2) == 2
    assert sp.sqrt(2 * c) / sp.sqrt(c) == sp.sqrt(2)


# ---------------------------------------------------------------- splitting coefficients


def _mul(p, q, n=3):
    out = {}
    for (a, x), (b, y) in itertools.product(p.items(), q.items()):
        if len(a) + len(b) <= n:
            out[a + b] = out.get(a + b, 0) + x * y
    return out


def _exp(letter, a, n=3):
    return {letter * k: a**k / sp.factorial(k) for k in range(n + 1)}


def _third(word):
    """Third-order part of a word of flows minus the flow of A + B, as a combination of words of length three."""
    p = {"": sp.Integer(1)}
    for letter, a in word:
        p = _mul(p, _exp(letter, a))
    target = {"".join(w): sp.Rational(1, sp.factorial(k)) for k in range(4) for w in itertools.product("AB", repeat=k)}
    diff = {w: sp.simplify(p.get(w, 0) - target[w]) for w in target}
    assert all(diff[w] == 0 for w in diff if len(w) < 3)
    return {w: v for w, v in diff.items() if len(w) == 3}


def _pair(word):
    """alpha_2 and beta_2 with third-order part alpha_2 [A,[A,B]] + beta_2 [B,[B,A]]."""
    d = _third(word)
    alpha, beta = d["AAB"], d["BBA"]
    want = {"AAB": alpha, "ABA": -2 * alpha, "BAA": alpha, "BBA": beta, "BAB": -2 * beta, "ABB": beta, "AAA": 0, "BBB": 0}
    assert all(sp.simplify(d[w] - want[w]) == 0 for w in want)
    return alpha, beta


def test_yoshida_pair():
    # Appendix C: c_disc = 12 beta_2 is 1 for DKD, -1/2 for KDK and 0 for the triple composition of DKD.
    half, one = sp.Rational(1, 2), sp.Integer(1)
    dkd = lambda w: [("A", w * half), ("B", w * one), ("A", w * half)]
    kdk = [("B", half), ("A", one), ("B", half)]
    assert _pair(dkd(one)) == (-sp.Rational(1, 24), sp.Rational(1, 12))
    assert _pair(kdk) == (sp.Rational(1, 12), -sp.Rational(1, 24))
    w1 = 1 / (2 - sp.cbrt(2))
    w0 = 1 - 2 * w1
    assert sp.simplify(2 * w1**3 + w0**3) == 0
    assert tuple(sp.simplify(x) for x in _pair(dkd(w1) + dkd(w0) + dkd(w1))) == (0, 0)
    assert [12 * b for b in (sp.Rational(1, 12), -sp.Rational(1, 24), 0)] == [1, -half, 0]


# ---------------------------------------------------------------- no pure temperature shift


def test_gaussian_not_affine():
    # Section 3.4: a pure temperature shift needs a_0 affine in L. On N(0, I_D) a_0 is quadratic in L = |x|^2/2.
    D, L = sp.symbols("D L", positive=True)
    a0 = -((2 * L) ** 2 - D * (D + 2)) / (24 * (D - 1) * (D + 2))
    assert sp.simplify(sp.diff(a0, L, 2) + 1 / (3 * (D - 1) * (D + 2))) == 0


class _Sums:
    """Polynomials in the sums s(a, k) = sum_i a(x_i) u_i^k along the flow x' = u, u' = c P_u s(x) of a product target."""

    def __init__(self, L1, y, c):
        self.y, self.c, self.g = y, c, sp.diff(L1, y)  # g = L_1'
        self.syms = {}

    def s(self, a, k):
        a = sp.expand(a)
        if a == 0:
            return sp.Integer(0)
        key = (a, k)
        if key not in self.syms:
            self.syms[key] = sp.Symbol(f"s{len(self.syms)}")
        return self.syms[key]

    def dt(self, f):
        # u_i' = c (-g(x_i) + Q u_i) with Q = sum_i g(x_i) u_i, since P_u s = s - (u.s) u and s = -g
        Q = self.s(self.g, 1)
        out = 0
        for (a, k), sym in list(self.syms.items()):
            part = sp.diff(f, sym)
            if part == 0:
                continue
            rate = self.s(sp.diff(a, self.y), k + 1)
            if k > 0:
                rate += k * self.c * (Q * sym - self.s(a * self.g, k - 1))
            out += part * rate
        return sp.expand(out)

    def on_axis(self, f, t, u, T4, D):
        # x = (t, 0, ..., 0): sum_i a(x_i) u_i^k = a(t) u^k + a(0) sum_{i>1} u_i^k
        rest = {0: D - 1, 2: 1 - u**2, 4: T4}
        sub = {}
        for (a, k), sym in self.syms.items():
            a0 = a.subs(self.y, 0)
            assert a0 == 0 or k in rest
            sub[sym] = a.subs(self.y, t) * u**k + (a0 * rest[k] if a0 != 0 else 0)
        return sp.expand(f.subs(sub))


def test_product_not_affine():
    # Section 3.4: on the product quartic a_0 is not affine in L at any D >= 2, so the bias is no pure temperature shift.
    # a_0 solves Lang a_0 = -D E_u[(A + B)^2 phi]. If a_0 = -k L + const, then Lang a_0 = -k (Lap L - |grad L|^2). Both
    # sides are compared on the axis x = (t, 0, ..., 0).
    y, t, u, T4 = sp.symbols("y t u T4")
    D = sp.symbols("D", positive=True)
    c = 1 / (D - 1)
    L1 = y**2 / 2 + y**4 / 4
    F = _Sums(L1, y, c)
    g, g1 = sp.diff(L1, y), sp.diff(L1, y, 2)
    # phi = -u'Hu/24 + c |P_u s|^2/12 for DKD
    phi = -F.s(g1, 2) / 24 + c * (F.s(g**2, 0) - F.s(g, 1) ** 2) / 12
    second = F.on_axis(F.dt(F.dt(phi)), t, u, T4, D)
    # moments of the uniform direction: E u_1^2, E u_1^4, E sum_{i>1} u_i^4
    mom = {0: sp.Integer(1), 2: 1 / D, 4: 3 / (D * (D + 2))}
    poly = sp.Poly(second, u, T4)
    mean = 0
    for (i, j), coef in poly.terms():
        if j == 0:
            mean += coef * (mom[i] if i % 2 == 0 else 0)
        else:
            assert (i, j) == (0, 1)
            mean += coef * (D - 1) * mom[4]
    source = sp.Poly(sp.together(sp.simplify(-D * mean)), t)
    lap = sp.Poly(g1.subs(y, t) + (D - 1) * g1.subs(y, 0) - g.subs(y, t) ** 2, t)
    # sixth and constant coefficient determine k in two ways
    k6 = sp.simplify(-source.coeff_monomial(t**6) / lap.coeff_monomial(t**6))
    k0 = sp.simplify(-source.coeff_monomial(1) / lap.coeff_monomial(1))
    assert sp.simplify(k6 - k0 - (25 * D - 59) / (12 * (D - 1) * (D + 2))) == 0  # nonzero at every integer D


def test_product_source_matches_a_direct_average():
    # The same source at D = 2 by direct integration over the circle, as a check of the bookkeeping.
    x1, x2, th = sp.symbols("x1 x2 theta", real=True)
    X, U = sp.Matrix([x1, x2]), sp.Matrix(sp.symbols("u1 u2", real=True))
    L = sum(z**2 / 2 + z**4 / 4 for z in X)
    s = -sp.Matrix([sp.diff(L, z) for z in X])
    H = sp.hessian(L, list(X))
    phi = -(U.T * H * U)[0] / 24 + (s.dot(s) - (U.dot(s)) ** 2) / 12  # c = 1 at D = 2

    def dt(f):
        return sp.expand(sum(sp.diff(f, X[i]) * U[i] + sp.diff(f, U[i]) * (s[i] - U.dot(s) * U[i]) for i in range(2)))

    f = dt(dt(phi)).subs({U[0]: sp.cos(th), U[1]: sp.sin(th)})
    direct = sp.expand(sp.integrate(sp.expand(f.subs(x2, 0)), (th, 0, 2 * sp.pi)) / (2 * sp.pi))
    y, t, u, T4 = sp.symbols("y t u T4")
    D = sp.Integer(2)
    F = _Sums(y**2 / 2 + y**4 / 4, y, sp.Integer(1))
    g, g1 = y + y**3, 1 + 3 * y**2
    p = -F.s(g1, 2) / 24 + (F.s(g**2, 0) - F.s(g, 1) ** 2) / 12
    second = F.on_axis(F.dt(F.dt(p)), t, u, T4, D)
    second = second.subs({T4: sp.sin(th) ** 4, u: sp.cos(th), t: x1})
    ours = sp.expand(sp.integrate(sp.expand(second), (th, 0, 2 * sp.pi)) / (2 * sp.pi))
    assert sp.simplify(direct - ours) == 0


@pytest.mark.parametrize("D", [2, 3, 5])
def test_radial_quartic_identity(D):
    # Section 2.4: the integration by parts behind the O(1/D) bound of the radial quartic, for the density
    # r^{D-1} exp(-r^2/2 - r^4/(4D)): E[(1 - rho - rho^2) h] = -(2/D) E[rho h'], rho = r^2/D, for h = rho^k.
    r, k = sp.symbols("r k", positive=True)
    rho = r**2 / D
    w = r ** (D - 1) * sp.exp(-(r**2) / 2 - r**4 / (4 * D))
    total = sp.diff(r * rho**k * w, r)
    claim = (D * (1 - rho - rho**2) * rho**k + 2 * k * rho**k) * w
    assert sp.simplify((total - claim) / (rho**k * w)) == 0
