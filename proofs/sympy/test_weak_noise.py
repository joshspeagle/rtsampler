"""Exact coefficients of the averaged noisy step (Appendix E), for symbolic D.

Setting of `lem:g4`: x' is the origin, u' = e_1, L(xi) = -s.xi + xi'H xi / 2. The score lies in
span(e_1, e_2) and H is a full block on that plane plus lam times the identity on its complement.
The complement enters through one representative direction with multiplicity D - 2.
"""

import functools

import sympy as sp

h, e = sp.symbols("h epsilon")
D = sp.symbols("D", positive=True)
c = 1 / (D - 1)
s1, s2, a, b, d, lam = sp.symbols("s1 s2 a b d lam", real=True)
H_ORDER, E_ORDER = 2, 2  # L_1^* rho = (h^2 / 2) Lap_v G, so h^2 suffices for order h^4

SCORE = sp.Matrix([s1, s2, 0])
HESS = sp.Matrix([[a, b, 0], [b, d, 0], [0, 0, lam]])
UHU, TRH = a, a + d + (D - 2) * lam
S2, US = s1**2 + s2**2, s1


def _t(expr):
    """Truncates a polynomial in (h, epsilon)."""
    poly = sp.Poly(sp.expand(expr), h, e)
    return sum(k * h**i * e**j for (i, j), k in poly.terms() if i <= H_ORDER and j <= E_ORDER)


def _series(coeffs, x):
    """Sum of coeffs[k] x^k for x with no constant term."""
    out = sp.Integer(0)
    for k in reversed(coeffs):
        out = _t(out * x) + k
    return _t(out)


N = H_ORDER + E_ORDER
COSH = [sp.Rational(1, sp.factorial(2 * k)) for k in range(N + 1)]
SINHC = [sp.Rational(1, sp.factorial(2 * k + 1)) for k in range(N + 1)]
COSHC = [sp.Rational(1, sp.factorial(2 * k + 2)) for k in range(N + 1)]
EXP = [sp.Rational(1, sp.factorial(k)) for k in range(N + 1)]
LOG1P = [sp.Integer(0)] + [sp.Rational((-1) ** (k + 1), k) for k in range(1, N + 1)]
INV1P = [sp.Integer((-1) ** k) for k in range(N + 1)]


def _density(axis):
    """Pi(h, epsilon e_axis) / pi(x') of `eq:onestep-G`, truncated."""
    u1 = sp.Matrix([1, 0, 0])
    y = -h * u1 / 2
    w = -(h * c * (SCORE - HESS * y) + c * e * sp.eye(3)[:, axis])  # inverse kick: -w
    w2, uw = _t(w.dot(w)), _t(w[0])
    ch, sh, cc = (_series(k, w2) for k in (COSH, SINHC, COSHC))
    z = _t(ch + sh * uw)
    inv = _series(INV1P, z - 1)
    u = (u1 + (sh + cc * uw) * w).applyfunc(_t)
    x = (y - h * (u * inv).applyfunc(_t) / 2).applyfunc(_t)
    pot = _t(-SCORE.dot(x) + (x.T * HESS * x)[0] / 2)
    return _series(EXP, _t(-pot - (D - 1) * _series(LOG1P, z - 1)))


@functools.cache
def noise_source():
    """Coefficients of h^2, h^3, h^4 in L_1^* rho_0 / pi."""
    half_lap = sum(m * sp.expand(_density(i)).coeff(e, 2) for i, m in ((0, 1), (1, 1), (2, D - 2)))
    return [sp.factor(sp.expand(half_lap).coeff(h, k)) for k in range(3)]


def g4():
    return c**3 / 12 * (D * US**2 - S2) + c**2 / 8 * (D * UHU - TRH)


def test_noise_source_orders_two_and_three():
    # thm:averaged(i),(ii): no h^2 term, and -c (u.s) / 12 at h^3.
    k2, k3, _ = noise_source()
    assert sp.simplify(k2) == 0
    assert sp.simplify(k3 + c * US / 12) == 0


def test_noise_source_order_four():
    # lem:g4, both as the coboundary plus g_4 and as the four coefficients a_1..a_4.
    k4 = noise_source()[2]
    coboundary = c / 24 * (c * (S2 - US**2) - UHU)
    assert sp.simplify(k4 - coboundary - g4()) == 0
    coeffs = (c * (2 + 3 * c) / 24 * UHU - c**2 / 8 * TRH
              + c**2 * (1 - 2 * c) / 24 * S2 + c**2 * (1 + 2 * c) / 24 * US**2)
    assert sp.simplify(k4 - coeffs) == 0


def test_one_step_error_is_a_spherical_laplacian():
    # thm:onestep: g_4 - (c^2/2) Lap_S phi = -(c^2/24) Lap_S(u'Hu).
    lap_uhu = 2 * TRH - 2 * D * UHU
    lap_pus2 = 2 * D * US**2 - 2 * S2
    lap_phi = -lap_uhu / 24 + c / 12 * lap_pus2
    assert sp.simplify(g4() - c**2 / 2 * lap_phi + c**2 / 24 * lap_uhu) == 0
