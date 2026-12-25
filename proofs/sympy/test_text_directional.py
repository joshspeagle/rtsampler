"""Formulas in the running text of sections 7 to 10 and appendices H and I.

Every test states a formula of the paper and derives it from the definition of the object it describes.
"""

from fractions import Fraction

import pytest
import sympy as sp

half = sp.Rational(1, 2)


def _gauss_mean(expr, zs, cov):
    """Mean of a polynomial of degree at most four in centred Gaussian variables with covariance `cov`."""
    total = 0
    for powers, c in sp.Poly(sp.expand(expr), *zs).terms():
        idx = [i for i, p in enumerate(powers) for _ in range(p)]
        if len(idx) % 2:
            continue
        if not idx:
            total += c
        elif len(idx) == 2:
            total += c * cov[idx[0], idx[1]]
        elif len(idx) == 4:
            a, b, d, e = idx
            total += c * (cov[a, b] * cov[d, e] + cov[a, d] * cov[b, e] + cov[a, e] * cov[b, d])
        else:
            raise ValueError("degree above four")
    return sp.expand(total)


@pytest.mark.parametrize("D", [2, 3])
def test_aniso_kick(D):
    # eq:aniso-kick and the two expectations after it. The exact kick is expanded to second order in w = t*z,
    # with a = u.w/|w| and Z = cosh|w| + a sinh|w|. On the sphere the last entry of u is eliminated.
    t = sp.symbols("t", positive=True)
    z = sp.symbols(f"z1:{D + 1}", real=True)
    u = sp.symbols(f"u1:{D + 1}", real=True)
    c = sp.symbols(f"c1:{D + 1}", positive=True)
    q = sum(a * b for a, b in zip(u, z, strict=True))  # u.z
    r2 = sum(a**2 for a in z)
    # sinh(t r)/r and (cosh(t r) - 1)/r^2 are even in r, so the kick is analytic in z.
    sh = t + t**3 * r2 / 6
    ch1 = t**2 / 2 + t**4 * r2 / 24
    Z = 1 + ch1 * r2 + q * sh
    kick = [(u[i] + (sh + q * ch1) * z[i]) / Z for i in range(D)]
    second = [sp.expand(sp.series(k, t, 0, 3).removeO()) for k in kick]
    for i in range(D):
        # Exact second order: u + P_u w - |P_u w|^2 u/2 - (u.w) P_u w/2.
        pz = z[i] - q * u[i]
        claim = u[i] + t * pz - t**2 * (half * (r2 - q**2) * u[i] + half * q * pz)
        gap = sp.expand(second[i] - claim)
        sphere = {u[-1] ** 2: 1 - sum(a**2 for a in u[:-1])}
        assert sp.expand(gap.subs(sphere)) == 0
        # The text keeps u_i(1 - |w|^2/2) + w_i. Every dropped term carries the factor u.w.
        dropped = sp.expand(claim - (u[i] * (1 - half * t**2 * r2) + t * z[i]))
        assert sp.rem(sp.Poly(dropped, *z, *u, t), sp.Poly(q, *z, *u, t)).is_zero
    # Means for w ~ N(0, t^2 diag(c)): the factor depends on tr C, the additive part on C_ii.
    cov = sp.diag(*c)
    trace = sum(c)
    assert _gauss_mean(1 - half * t**2 * r2, z, cov) == sp.expand(1 - half * t**2 * trace)
    assert _gauss_mean((t * z[0]) ** 2, z, cov) == t**2 * c[0]
    # Squared update: the change of u_i^2 at second order is t^2 (c_i - tr C u_i^2), zero at u_i^2 = c_i/tr C.
    square = sp.expand((u[0] * (1 - half * t**2 * r2) + t * z[0]) ** 2)
    order2 = _gauss_mean(square, z, cov).coeff(t, 2)
    assert sp.expand(order2 - (c[0] - trace * u[0] ** 2)) == 0


def test_exact_generator_on_squares():
    # The full second-order rate of u_i^2 under the exact kick with noise covariance C, for D = 3:
    # C_ii - tr(C) u_i^2 - 3 C_ii u_i^2 + 3 u_i^2 u.Cu. The last two terms are the finite-D corrections of 07:37.
    D = 3
    t = sp.symbols("t", positive=True)
    z, u = sp.symbols("z1:4", real=True), sp.symbols("u1:4", real=True)
    c = sp.symbols("c1:4", positive=True)
    q, r2 = sum(a * b for a, b in zip(u, z, strict=True)), sum(a**2 for a in z)
    sphere = {u[-1] ** 2: 1 - u[0] ** 2 - u[1] ** 2}
    pz = z[0] - q * u[0]
    new = u[0] + t * pz - t**2 * (half * (r2 - q**2) * u[0] + half * q * pz)
    rate = _gauss_mean(sp.expand(new**2), z, sp.diag(*c)).coeff(t, 2)
    uCu = sum(c[i] * u[i] ** 2 for i in range(D))
    claim = c[0] - sum(c) * u[0] ** 2 - 3 * c[0] * u[0] ** 2 + 3 * u[0] ** 2 * uCu
    low = lambda f: sp.expand(sp.expand(sp.expand(f).subs(u[2] ** 4, sphere[u[2] ** 2] ** 2)).subs(sphere))
    assert low(rate - claim) == 0


def test_thermometer_display():
    # eq:thermo-reading: (1/D) sum C_ii^2 = 1 + (1/D) sum alpha_i^2 when the trace is D.
    D = 5
    a = list(sp.symbols("a1:5", real=True))
    a.append(-sum(a))
    assert sp.expand(sum((1 + x) ** 2 for x in a) / D - 1 - sum(x**2 for x in a) / D) == 0


def test_spike():
    # 07:63 and H:298: one direction of excess alpha against D - 1 directions of excess -alpha/(D - 1).
    D, al = sp.symbols("D alpha", positive=True)
    assert sp.simplify(al + (D - 1) * (-al / (D - 1))) == 0
    reading = ((1 + al) ** 2 + (D - 1) * (1 - al / (D - 1)) ** 2) / D
    assert sp.simplify(reading - 1 - al**2 / (D - 1)) == 0


def test_survival_and_cost():
    # 07:19: with partial refreshes the linear observable costs sigma_1^2/Upsilon, the square does not.
    gn, gr = sp.symbols("gamma_n gamma_r", positive=True)
    g = gn + gr
    ups = gn / g
    linear = g / gn
    square = (g + 1 / g) / (2 * gn)
    assert sp.simplify(linear - 1 / ups) == 0
    at = {gn: half, gr: half}
    no_refresh = {gn: half, gr: 0}
    assert square.subs(at) / square.subs(no_refresh) == sp.Rational(4, 5)  # the cost falls
    assert 1 / ups.subs(at) == 2


def test_guard_budget():
    # 07:66: at M = 4 D/eps^2 the bulk edge is 1 + eps + eps^2/4, so the leading excess is eps.
    eps, D = sp.symbols("epsilon D", positive=True)
    M = 4 * D / eps**2
    edge = (1 + sp.sqrt(D / M)) ** 2
    assert sp.simplify(edge - (1 + eps + eps**2 / 4)) == 0
    assert sp.simplify(2 * sp.sqrt(D / M) - eps) == 0


def test_spiked_threshold():
    # I:64: a population eigenvalue l = 1 + a gives the sample eigenvalue l + c l/(l - 1) for l > 1 + sqrt(c),
    # here with c = D/M_g. Its excess is alpha_th. The condition holds since M_g >= 4 D/eps^2 and a >= eps.
    a, c, eps = sp.symbols("alpha c epsilon", positive=True)
    ell = 1 + a
    assert sp.simplify(ell + c * ell / (ell - 1) - 1 - (a + c * (1 + a) / a)) == 0
    assert sp.simplify(sp.sqrt(eps**2 / 4) - eps / 2) == 0
    # The threshold exceeds the bulk edge excess 2 sqrt(c) + c.
    gap = sp.factor(sp.together(a + c * (1 + a) / a - (2 * sp.sqrt(c) + c)))
    assert sp.simplify(gap - (a - sp.sqrt(c)) ** 2 / a) == 0


def test_tuner_regimes():
    # 08:22-30: the branches of e:tuner meet at B_* and B_0 and give the stated friction, shift and cost.
    B, s2, eps, e0 = sp.symbols("B sigma1 epsilon epsilon0", positive=True)
    h1, h2, h3 = 2 * B / s2, sp.sqrt(12 * eps * B / s2), sp.sqrt(6 * e0)
    gn = lambda h: s2 * h / (2 * B)
    eta = lambda h: sp.simplify(gn(h) * h / 6)
    Bs, B0 = 3 * eps * s2, e0 * s2 / (2 * eps)
    assert sp.simplify(h1.subs(B, Bs) - h2.subs(B, Bs)) == 0
    assert sp.simplify(h2.subs(B, B0) - h3) == 0
    assert gn(h1) == 1 and eta(h1) == B / (3 * s2) and sp.simplify(eta(h1).subs(B, Bs) - eps) == 0
    assert sp.simplify(eta(h2) - eps) == 0
    assert sp.simplify(gn(h2) - sp.sqrt(Bs / B)) == 0
    assert sp.simplify(s2 / gn(h2) - s2 * sp.sqrt(B / Bs)) == 0
    # Order of the regimes: B_* < B_0 iff 6 eps^2 < eps0.
    assert sp.simplify(B0 / Bs - e0 / (6 * eps**2)) == 0
    # Friction at B_0 for eps = eps0 = 0.01, below the crossover 0.638.
    val = gn(h3).subs(B, B0).subs({eps: sp.Rational(1, 100), e0: sp.Rational(1, 100)})
    assert sp.simplify(val - sp.sqrt(sp.Rational(6, 100))) == 0
    # The third entry is below 2 iff eps0 < 2/3.
    assert sp.solve(sp.Eq(6 * e0, 4), e0) == [sp.Rational(2, 3)]


def test_tempered_moments():
    # I:146: relative growth of the second moments under pi^(1/T), T = 1 + eta, at first order.
    T, cb, sb = sp.symbols("T c_b sigma_b", positive=True)
    y = sp.symbols("y", real=True)
    # Banana: y ~ N(0, T) and w | y ~ N(c_b (y^2 - 1), T sigma_b^2).
    dens = sp.exp(-(y**2) / (2 * T)) / sp.sqrt(2 * sp.pi * T)
    mom = lambda f: sp.simplify(sp.integrate(sp.expand(f) * dens, (y, -sp.oo, sp.oo)))
    y2 = mom(y**2)
    w2 = sp.expand(mom(cb**2 * (y**2 - 1) ** 2) + T * sb**2)
    rel = lambda f: sp.simplify((sp.diff(f, T) / f).subs(T, 1))
    assert rel(y2) == 1
    assert sp.simplify(rel(w2) - (4 * cb**2 + sb**2) / (2 * cb**2 + sb**2)) == 0
    # Funnel with D - 1 coordinates x_i | y ~ N(0, e^y): the tempered law of y is N((D - 1)(T - 1)/2, T).
    D = sp.symbols("D", positive=True)
    logp = -(y**2) / 2 - (D - 1) * y / 2  # joint log-density at x = 0
    log_marg = logp / T + (D - 1) * y / 2  # the integral over x gives (T e^y)^((D-1)/2)
    m = (D - 1) * (T - 1) / 2
    assert sp.simplify(sp.diff(log_marg + (y - m) ** 2 / (2 * T), y)) == 0
    x2 = T * sp.exp(m + T / 2)  # E x_i^2 = T E e^y
    assert sp.simplify(rel(x2) - (1 + D / 2)) == 0


def test_radial_profile():
    # I:120: E e^{beta r} for r = (|x|^2 - D)/sqrt(2D) is finite exactly for beta < sqrt(D/2), and both profiles
    # have posterior mean sigma-bar^2. The chi-square transform is (1 - 2s)^(-D/2) for s < 1/2.
    b, D = sp.symbols("beta D", positive=True)
    s = b / sp.sqrt(2 * D)
    assert sp.simplify(sp.solve(sp.Eq(s, half), b)[0] - sp.sqrt(D / 2)) == 0
    assert sp.sqrt(sp.Rational(10, 2)) > half  # D = 10 and beta at most 1/2
    x = sp.symbols("x", real=True)
    mean = sp.integrate(sp.exp(b * x - b**2 / 2 - x**2 / 2) / sp.sqrt(2 * sp.pi), (x, -sp.oo, sp.oo))
    assert sp.simplify(mean) == 1


def test_clean_bias_at_large_dimension():
    # 09:19, 09:40, I:101: the clean term of res:clean-series at hperp = h/sqrt(D), S = theta sqrt(D) is
    # -(1 + 1/D) hperp^2/6 up to order D^-2.
    D, h, th = sp.symbols("D h_perp vartheta", positive=True)
    S2, h2 = D * th**2, D * h**2
    b = h2 * (-1 / (6 * (D - 1)) + S2 / (6 * (D - 1) ** 3 * (D + 2))
              + (2 * D**2 - 13 * D - 9) * S2**2 / (60 * (D - 1) ** 5 * (D + 2) ** 2))
    gap = sp.simplify(b + (1 + 1 / D) * h**2 / 6)
    lim = sp.limit(sp.simplify(gap * D**2), D, sp.oo)
    assert lim.is_finite and lim.free_symbols <= {h, th}
    assert sp.limit(sp.simplify(gap * D), D, sp.oo) == 0


def test_wrong_noise_law():
    # Law column of tab:wrong-noise at D = 100, hperp = 0.1, sigma-hat^2 = 20.
    D, h = 100, Fraction(1, 10)
    stated = {"1/10": 1.00000, "1/5": 1.00168, "1/2": 1.00672, "1": 1.01510, "2": 1.03176, "5": 1.08110, "10": 1.16111}
    for ratio, value in stated.items():
        s2 = 20 * Fraction(ratio)
        eta = Fraction(D, D - 1) * s2 * h**2 / 12
        gn = s2 * h / 2
        law = 1 + eta - (1 + Fraction(1, D)) * h**2 / 6 - gn**2 * h**2 / 180
        assert abs(float(law) - value) < 6e-6, (ratio, float(law), value)
        assert abs(float(Fraction(1, D) * h**2 / 6)) < 2e-5


def test_behroozi_factor():
    # I:216: a fair coin per step chooses DKD (one kick) or KDK (two half kicks, consecutive ones share a draw).
    # A run of m KDK steps gives the squared weights 1/4 + (m - 1) + 1/4 = m - 1/2.
    p = half
    kdk_steps, runs = 1 - p, (1 - p) * p  # per step: share of KDK steps and of starts of KDK runs
    injected = p * 1 + kdk_steps - half * runs
    assert injected == sp.Rational(7, 8)
    left = injected - 1  # after subtracting the full single-draw variance
    assert left / injected == -sp.Rational(1, 7)
    # The bias is proportional to sigma^2, so sigma_c grows by the square root of the inverse ratio.
    assert sp.sqrt(1 / abs(left / injected)) == sp.sqrt(7)
    assert abs(float(sp.sqrt(7)) - 2.65) < 0.005


def test_kick_derivative():
    # H:75: a small change of the kick vector orthogonal to u and to the vector itself changes the kicked
    # direction by kappa_0/Z, kappa_0 = (sinh d + a (cosh d - 1))/d. Along the vector the factor is different.
    d, a = sp.symbols("delta a", real=True)
    s = sp.sqrt(1 - a**2)
    x, y, zz = sp.symbols("x y z", real=True)
    w = sp.Matrix([d + x, y, zz])
    u = sp.Matrix([a, s, 0])
    r = sp.sqrt(w.dot(w))
    n = w / r
    au = u.dot(n)
    Z = sp.cosh(r) + au * sp.sinh(r)
    K = (u + (sp.sinh(r) + au * (sp.cosh(r) - 1)) * n) / Z
    at = {x: 0, y: 0, zz: 0}
    pt = {d: sp.Rational(7, 10), a: sp.Rational(3, 10)}
    k0 = (sp.sinh(d) + a * (sp.cosh(d) - 1)) / d
    Z0 = sp.cosh(d) + a * sp.sinh(d)
    dz = [sp.diff(K[i], zz).subs(at).subs(pt).evalf(30) for i in range(3)]
    assert abs(dz[2] - (k0 / Z0).subs(pt).evalf(30)) < 1e-20
    assert abs(dz[0]) < 1e-20 and abs(dz[1]) < 1e-20
    dx = sp.Matrix([sp.diff(K[i], x).subs(at).subs(pt).evalf(30) for i in range(3)])
    along = sp.sqrt(dx.dot(dx))
    assert abs(along - (s / Z0).subs(pt).evalf(30)) < 1e-20
    assert abs(along - (k0 / Z0).subs(pt).evalf(30)) > 0.05


def test_power_iteration_threshold():
    # H:197: 0.16 alpha^(-1/21) at alpha = 10^-22, and the value of alpha needed for g < 1.
    g = sp.Rational(16, 100) * sp.Integer(10) ** sp.Rational(22, 21)
    assert sp.N(g) < 2 and abs(sp.N(g) - 1.7855) < 1e-3
    need = sp.Rational(16, 100) ** 21
    assert 1.9e-17 < float(need) < 2.0e-17


def test_values_above_the_bound():
    # 09:9: tau(x_1)/(2 gamma_n) at gamma_n = 8 and 16 stays above 1/(1 + eta), eta = D sigma^2 h^2/(12 (D - 1)).
    for h, ratio, eta_text in ((Fraction(16, 100), 0.8374, 0.22), (Fraction(32, 100), 0.5823, 0.86)):
        eta = Fraction(100, 99) * 100 * h**2 / 12
        assert abs(float(eta) - eta_text) < 5e-3
        assert ratio > 1 / (1 + float(eta))


def test_linear_regression_scores_grow():
    # 07:201: with L_j = (y_j - a_j x)^2/2 the score error of one datum is linear in x unless all a_j^2 agree.
    x, a1, a2, y1, y2 = sp.symbols("x a1 a2 y1 y2", real=True)
    s = [a * (y - a * x) for a, y in ((a1, y1), (a2, y2))]
    err = sp.expand(2 * s[0] - (s[0] + s[1]))
    assert sp.expand(sp.diff(err, x) - (a2**2 - a1**2)) == 0


def test_minimum_variance_range():
    # 09:28 and I: posterior variances 1/f^2 at the relative frequencies 1.314 and 0.754.
    assert abs(1 / 1.314**2 - 0.58) < 5e-3 and abs(1 / 0.754**2 - 1.76) < 5e-3


def test_unbounded_noise_kick():
    """prop:no-law, step 1: the distance from the direction of the kick vector, and the choice of t, m and sigma."""
    a, T = sp.symbols("a T", real=True)
    Z = sp.cosh(T) + a * sp.sinh(T)
    # the component of u' along the kick vector, from eq:kick with u . e = a
    along = (a + sp.sinh(T) + (sp.cosh(T) - 1) * a) / Z
    assert sp.simplify(((1 - along) - (1 - a) * sp.exp(-T) / Z).rewrite(sp.exp)) == 0
    # Z >= (1 + a) e^T / 2: the difference is (1 - a) e^-T / 2
    assert sp.simplify((Z - (1 + a) * sp.exp(T) / 2 - (1 - a) * sp.exp(-T) / 2).rewrite(sp.exp)) == 0
    # the four terms at the smallest admissible sigma, for D, k, rho >= 1
    D, k, r, ka = sp.symbols("D k rho kappa", positive=True)
    t, m = 1 / (k * r), D * k * r
    sig1, sig2 = 8 * D * k**4 * r**4 / ka, 4 * k**2 * r**4
    x, y, z = sp.symbols("x y z", nonnegative=True)
    shift = {D: 1 + x, k: 1 + y, r: 1 + z}

    def nonneg(e):
        num, den = sp.fraction(sp.together(sp.simplify(e)))
        cs = sp.Poly(sp.expand(num.subs(shift)), x, y, z).coeffs()
        ds = sp.Poly(sp.expand(den.subs(shift)), x, y, z, ka).coeffs()
        return all(c >= 0 for c in cs) and all(c >= 0 for c in ds)

    assert nonneg(2 / (k * r) - 2 * D / m**2)
    assert nonneg(1 / (k * r) - 4 * (1 + m) / (ka * t**2 * sig1))
    assert nonneg(1 / (k * r) - 4 * r / (t * sig2))


def test_unbounded_noise_profiles():
    """prop:no-law: the two profiles of app:state in the form of the proposition, and the drift of both level functions."""
    b, s2, x1, D, q, h, M = sp.symbols("beta s2 x_1 D q h M", positive=True)
    loglin = s2 * sp.exp(b * x1 - b**2 / 2)
    assert sp.simplify(loglin / loglin.subs(x1, 0) - sp.exp(b * x1 / 2) ** 2) == 0
    radial = s2 * sp.exp(b * (q - D) / sp.sqrt(2 * D))
    assert sp.simplify(radial / radial.subs(q, 0) - sp.exp(b / sp.sqrt(2 * D) * q)) == 0
    # G(M) - G(M - 2 delta) for G(r) = r^2 - R^2 and for G(r) = (r - R)^2
    R, d = sp.symbols("R delta", positive=True)
    assert sp.expand(4 * h * M - (M**2 - (M - 2 * h) ** 2)) == 4 * h**2
    assert sp.expand(4 * d * M - ((M - R) ** 2 - (M - 2 * d - R) ** 2)) == 4 * d * R + 4 * d**2
    # a Gaussian mean of exp(b |m + r z|^2) in one coordinate is finite only for 2 b r^2 < 1
    z, m, r, c = sp.symbols("z m r c", positive=True)
    exponent = sp.Poly(sp.expand(c * (m + r * z) ** 2 - z**2 / 2), z)
    assert sp.simplify(exponent.coeff_monomial(z**2) - (2 * c * r**2 - 1) / 2) == 0
    # the positive part of a component of a uniform direction has second moment 1/(2D), checked at D = 3
    w = sp.symbols("w", real=True)
    assert sp.integrate(w**2 / 2, (w, 0, 1)) == sp.Rational(1, 6)
