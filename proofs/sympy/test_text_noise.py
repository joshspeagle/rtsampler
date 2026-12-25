"""Formulas in the running text of sections 5 and 6 and appendices E, F, F1 and G."""

import mpmath as mp
import pytest
import sympy as sp

h, s2, t, th, gn, gr = sp.symbols("h sigma2 t vartheta gamma_n gamma_r", positive=True)
D = sp.symbols("D", positive=True)

# a1(x) = sinh(sqrt x)/sqrt x and a2(x) = (cosh(sqrt x) - 1)/x as power series.
A1 = lambda x, n=7: sum(x**k / sp.factorial(2 * k + 1) for k in range(n))
A2 = lambda x, n=7: sum(x**k / sp.factorial(2 * k + 2) for k in range(n))


def c_hmc(x):
    return (2 * x - sp.sin(2 * x)) / (4 * sp.sin(x) ** 2)


def orbit_radius(noise, scale, order):
    # lem:apx-reduced(ii) at Q = 0 with the noisy score multiplied by `scale`: the midpoint has
    # r = R + h^2/4, p = h/2, and the kicked radial velocity must be -h/2 (D = infinity). The coefficient
    # of h^k in this equation contains the unknown coefficient of h^k in R with the factor -2.
    R = sp.Integer(1)
    for k in range(1, order + 1):
        r = R + h**2 / 4
        x = sp.expand(scale**2 * h**2 * (r + noise))
        a1, a2 = A1(x, order + 1), A2(x, order + 1)
        eq = 2 + x * a2 + a2 * h**2 * scale**2 * r - 2 * scale * r * a1 - a1 * h**2 * scale / 2
        assert k > 1 or sp.expand(eq).coeff(h, 0) == 0
        R += h**k * sp.expand(sp.expand(eq).coeff(h, k) / 2)
    return [sp.expand(R).coeff(h, k) for k in range(1, order + 1)]


def test_noise_damps_two_thirds_of_the_bending():
    # ss:mechanism: average remaining share of the noise, the sum of the three pieces, eq:noise-source.
    lam, c, s = sp.symbols("lambda c sigma", positive=True)
    share = sp.integrate(1 - lam**2, (lam, 0, 1))
    assert share == sp.Rational(2, 3)
    d = c * s**2 * h**2 / 2
    assert sp.simplify(d * (sp.Rational(1, 2) - share) * h + c * s**2 * h**3 / 12) == 0
    assert sp.Rational(1, 12) == (share - sp.Rational(1, 2)) / 2


def test_hmc_noise_bias_over_the_evaluations():
    # eq:hmc-ev: a trajectory that starts in the stationary law has the position variance
    # cos^2 t (1 + c_H sigma^2 h) + sin^2 t + sigma^2 h (2t - sin 2t)/4 to first order in h.
    c_ev = sp.integrate(c_hmc(th) * sp.cos(t) ** 2 + (2 * t - sp.sin(2 * t)) / 4, (t, 0, th)) / th
    assert sp.simplify(c_ev.subs(th, sp.pi / 2) - (sp.pi / 4 - 1 / (2 * sp.pi))) == 0
    # Closed at the end of the trajectory: the variance returns to 1 + c_H sigma^2 h.
    end = c_hmc(th) * sp.cos(th) ** 2 + (2 * th - sp.sin(2 * th)) / 4
    assert sp.simplify(end - c_hmc(th)) == 0
    assert sp.simplify(c_hmc(sp.pi / 2) - sp.pi / 4) == 0


def test_critical_noise_levels():
    # eq:sigc-rt and eq:sigc-hmc: D eta / 2 = 1 and D b_noise / 2 = 1 with c h^2 = D/(D-1) h_perp^2.
    kap, kg, cev = sp.symbols("kappa kappa_gamma c_ev", positive=True)
    rt = sp.solve(sp.Rational(1, 2) * D * s2 * kap * D / (D - 1) * h**2 / 12 - 1, s2)[0]
    assert sp.simplify(rt - 24 * (D - 1) / (kap * D**2 * h**2)) == 0
    hmc = sp.solve(sp.Rational(1, 2) * D * kg * cev * s2 * h - 1, s2)[0]
    assert sp.simplify(hmc - 2 / (kg * cev * D * h)) == 0


def test_chi_square_median_at_ten_thousand():
    # ss:behroozi: L = |x|^2/2 has mean theta D/2 and median theta m/2 on N(0, theta I_D), so the relative
    # gap of the two shifts is 1 - m/D for the median m of chi^2_D.
    with mp.workdps(40):
        n = mp.mpf(10**4)
        below = mp.gammainc(n / 2, 0, n * (1 - mp.mpf(10) ** -4) / 2, regularized=True)
        assert below < mp.mpf(1) / 2 < mp.gammainc(n / 2, 0, n / 2, regularized=True)


def test_residual_after_score_rescaling():
    # prop:detemper, last sentence of its proof: noise bias at D = infinity with the factor 1 + eta.
    eta = s2 * h**2 / 12
    noisy, clean = orbit_radius(s2, 1 + eta, 4), orbit_radius(0, 1, 4)
    diff = [sp.expand(a - b) for a, b in zip(noisy, clean)]
    assert diff[:3] == [0, 0, 0]
    assert sp.expand(diff[3]).coeff(s2, 1) == sp.Rational(1, 240)
    strong = 2 * gn / h
    noisy = orbit_radius(strong, 1 + gn * h / 6, 2)
    assert sp.simplify(noisy[0]) == 0
    assert sp.simplify(noisy[1] - clean[1] - gn**2 / 20) == 0


def test_limit_map_is_an_euler_step_of_the_bulk_flow():
    # e:bulk-flow, app F1: F_h(z) = z + h V(z) + O(h^2), V = (2Q, 1 - m - (gamma_n + gamma_r) Q).
    R, Q = sp.symbols("R Q", real=True)
    m = R - Q**2
    r, p = R + h * Q + h**2 / 4, Q + h / 2
    x = h**2 * r + 2 * gn * h
    Z = 1 + x * A2(x, 3) - h * p * A1(x, 3)
    e = p - (h * m * A1(x, 3) + 2 * gn * h * A2(x, 3) * p) / Z
    F = (r + h * e + h**2 / 4, (1 - gr * h) * (e + h / 2))
    V = (2 * Q, 1 - m - (gn + gr) * Q)
    for f, z, v in zip(F, (R, Q), V):
        assert sp.simplify(f.subs(h, 0) - z) == 0
        assert sp.simplify(sp.diff(f, h).subs(h, 0) - v) == 0


def test_randomized_scheme_row():
    # tab:integrators, row R-DKD: n_ev kappa_gamma = 35/32 and the clean bias ratio 1/4 is the mean of the
    # ratios 1 (DKD) and -1/2 (KDK).
    assert sp.Rational(5, 4) * sp.Rational(7, 8) == sp.Rational(35, 32)
    assert (1 - sp.Rational(1, 2)) / 2 == sp.Rational(1, 4)


@pytest.mark.parametrize("K", [1, 2, 3, 5])
def test_hmc_position_variance_inside_a_trajectory(K):
    # eq:hmc-ev before the limit: after n leapfrog steps from variances (v, 1) the position variance is
    # cos^2(n phi) v + chi^2 sin^2(n phi) + sigma^2 h^2 (n/2 - sin(2 n phi)/(4 sin phi)).
    v = sp.symbols("v", positive=True)
    chi2 = 1 - h**2 / 4
    drift, kick = sp.Matrix([[1, h / 2], [0, 1]]), sp.Matrix([[1, 0], [-h, 1]])
    step, inj = drift * kick * drift, drift * sp.Matrix([0, h])
    S = sp.diag(v, 1)
    for _ in range(K):
        S = (step * S * step.T + s2 * inj * inj.T).expand()
    cosp = 1 - h**2 / 2  # cos(phi); Chebyshev polynomials give cos(K phi) and sin(K phi)/sin(phi)
    cK, uK = sp.chebyshevt(K, cosp), sp.chebyshevu(K - 1, cosp)
    sin2 = uK**2 * (1 - cosp**2)
    claim = cK**2 * v + chi2 * sin2 + s2 * h**2 * (sp.Rational(K, 2) - 2 * uK * cK / 4)
    assert sp.expand(S[0, 0] - claim) == 0


def test_thermostat_position_variance():
    # tab:sghmc, row SGNHT at a constant friction xi (D = infinity), where the thermostat holds E|p|^2/D = 1.
    xi, A, e, n2 = sp.symbols("xi A e n2", positive=True)
    X, C, P = sp.symbols("X C P")

    def stationary(M, Q):
        W = sp.Matrix([[X, C], [C, P]])
        E = (M * W * M.T + Q - W).applyfunc(sp.expand)
        return sp.solve([E[0, 0], E[0, 1], E[1, 1]], [X, C, P], dict=True)[0]

    # ding_2014: p' = (1 - xi h) p - h x + noise, x' = x + h p' has Var x = (1 - xi h/2) Var p for every noise.
    a, q = 1 - xi * h, 2 * A * h + s2 * h**2
    sol = stationary(sp.Matrix([[1 - h**2, h * a], [-h, a]]), q * sp.Matrix([[h**2, h], [h, 1]]))
    assert sp.simplify(sol[X] / sol[P] - (1 - xi * h / 2)) == 0
    # Symmetric splitting with one kick, half-drift, friction and noise, half-drift per step. The thermostat
    # sees the momentum before and after the friction, with the variances P1 and P.
    f = (h / 2) * (1 + e)
    inj = sp.Matrix([f * h, e * h])
    M = sp.Matrix([[1 - h * f, f], [-h * e, e]])
    add = n2 * sp.Matrix([[h**2 / 4, h / 2], [h / 2, 1]])
    sol = stationary(M, s2 * inj * inj.T + add)
    P1 = sol[P] - 2 * h * sol[C] + h**2 * sol[X] + h**2 * s2
    ratio = sp.simplify(sol[X] / ((P1 + sol[P]) / 2))
    gap = -(h**2) * s2 * (1 - e) ** 2 / (4 * n2 - h**2 * n2 + 2 * h**2 * s2 * (1 + e**2))
    assert sp.simplify(ratio - 1 - gap) == 0
    full = gap.subs(n2, A * (1 - e**2) / xi).subs(e, sp.exp(-xi * h))
    assert sp.limit(full / h**2, h, 0) == 0


@pytest.mark.parametrize("noise, inside, outside", [("0.01", "2", "2.01"), ("0.05", "2.03", "2.04"), ("0.2", "2.15", "2.16")])
def test_fixed_point_of_the_limit_map_loses_stability(noise, inside, outside):
    # rem:h0: the spectral radius of DF at (R_sigma, 0), refresh-free, passes one between the two steps.
    def F(R, Q, a, v):
        r, p, m = R + a * Q + a * a / 4, Q + a / 2, R - Q * Q
        d = a * mp.sqrt(r + v)
        a1, a2 = mp.sinh(d) / d, (mp.cosh(d) - 1) / d**2
        e = p - (a * m * a1 + v * a * a * a2 * p) / (mp.cosh(d) - a * p * a1)
        return r + a * e + a * a / 4, e + a / 2

    def radius(a):
        v = 2 * mp.mpf(noise) / a
        R = mp.findroot(lambda R: F(R, mp.mpf(0), a, v)[1], (mp.mpf("0.2"), mp.mpf(2)), solver="anderson")
        assert abs(F(R, mp.mpf(0), a, v)[0] - R) < mp.mpf(10) ** -20
        d = mp.mpf(10) ** -12
        cols = [[(x - y) / (2 * d) for x, y in zip(F(R + b, c, a, v), F(R - b, -c, a, v))] for b, c in ((d, 0), (0, d))]
        tr, det = cols[0][0] + cols[1][1], cols[0][0] * cols[1][1] - cols[0][1] * cols[1][0]
        w = mp.sqrt(mp.mpc(tr * tr - 4 * det))
        return max(abs(tr + w), abs(tr - w)) / 2

    with mp.workdps(40):
        assert radius(mp.mpf(inside)) < mp.mpf("0.999") and radius(mp.mpf(outside)) > mp.mpf("1.001")


def test_squared_sghmc_record_has_a_quadratic_potential():
    # app:cost-table, SGHMC: V(z) - V(A z) = x^2 for the noiseless step A of the mid-drift record x and the
    # momentum p, so the squared correlations of the record sum to V(1, 0).
    g, x, p = sp.symbols("gamma x p")
    a = (2 * g**2 + g * h + 2) / (4 * g * h)
    b = -(2 * g * h + h**2 - 4) / (8 * h)
    c = (g * h - 2) * (2 * g * h + h**2 - 4) / (16 * g * h)
    V = lambda x, p: a * x**2 + 2 * b * x * p + c * p**2
    # x + h p/2 -> drift, kick with friction, half drift, written for the mid-drift record
    A = sp.Matrix([[1 - h**2 / 2, h / 2 * (2 - g * h - h**2 / 2)], [-h, 1 - g * h - h**2 / 2]])
    q, m = sp.Matrix([1, h / 2]), sp.Matrix([x - h * p / 2, p])
    m = sp.Matrix([m[0] + h * m[1], m[1]])
    m = sp.Matrix([m[0], (1 - g * h) * m[1] - h * m[0]])
    assert ((A * sp.Matrix([x, p])) - sp.Matrix([(q.T * m)[0], m[1]])).applyfunc(sp.expand) == sp.zeros(2, 1)
    assert sp.simplify(V(x, p) - V(*(A * sp.Matrix([x, p]))) - x**2) == 0
    assert sp.simplify(2 * V(1, 0) - 1 - ((1 + g**2) / (g * h) - sp.Rational(1, 2))) == 0
