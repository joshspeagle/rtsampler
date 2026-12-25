"""Exact series checks for Appendices B and C on the standard Gaussian.

Everything is exact rational arithmetic with c = 1/(D-1), R, q symbolic.
"""

import functools

import sympy as sp

h, c, R, q, D, S, w = sp.symbols("h c R q D S omega", positive=True)
m = R - q**2


def _trunc(expr, order):
    """Drops powers of h at or above `order`."""
    poly = sp.Poly(sp.expand(expr), h)
    return sum(a * h**k for (k,), a in poly.terms() if k < order)


def _mul(a, b, order):
    return _trunc(sp.expand(a) * sp.expand(b), order)


def _inv(a, order):
    """Series of 1/a for a = 1 + O(h)."""
    x = sp.expand(1 - a)
    out, term = sp.Integer(1), sp.Integer(1)
    for _ in range(order):
        term = _mul(term, x, order)
        out += term
    return _trunc(out, order)


def _log(a, order):
    x = sp.expand(a - 1)
    out, term = sp.Integer(0), sp.Integer(1)
    for k in range(1, order):
        term = _mul(term, x, order)
        out += sp.Rational((-1) ** (k + 1), k) * term
    return _trunc(out, order)


@functools.cache
def dkd(order=9):
    """One reduced DKD step (prop:reduction): returns R', q', log Z."""
    rm = R + h * q + h**2 / 4
    p = q + h / 2
    d2 = h**2 * c**2 * rm  # delta^2, so cosh and sinh(delta)/delta are series
    cosh = sum(d2**k / sp.factorial(2 * k) for k in range(order // 2 + 1))
    shc = sum(d2**k / sp.factorial(2 * k + 1) for k in range(order // 2 + 1))
    cosh, shc = _trunc(cosh, order), _trunc(shc, order)
    z = _trunc(cosh - h * c * p * shc, order)
    p1 = _mul(_trunc(p * cosh - h * c * rm * shc, order), _inv(z, order), order)
    return _trunc(rm + h * p1 + h**2 / 4, order), _trunc(p1 + h / 2, order), _log(z, order)


def _defect(modifier, order):
    """One-step defect of exp(-modifier) rho_0 under DKD."""
    r1, q1, logz = dkd()
    new = modifier.subs({R: r1, q: q1}, simultaneous=True)
    return _trunc((r1 - R) / 2 + logz / c + new - modifier, order)


def _lie(f):
    """Generator of the reduced flow, eq:Rq."""
    return sp.expand(2 * q * sp.diff(f, R) + (1 - c * m) * sp.diff(f, q))


PHI2 = c * m / 12
PHI4 = c**2 / 360 * m * (2 + c * m - 2 * c * q**2)


def test_untilted_defect_is_cubic_with_stated_coefficient():
    # rem:h4: d[rho_0] = -(c^2/6) q m h^3 + O(h^4)
    d = _defect(sp.Integer(0), 4)
    assert sp.expand(d + c**2 / 6 * q * m * h**3) == 0


def test_shadow_density_kills_orders_through_four():
    # thm:shadow(i) on the Gaussian, and the stated fifth-order residual.
    d = _defect(h**2 * PHI2, 6)
    assert sp.expand(d - c**4 / 90 * q * m * (q**2 - 2 * m) * h**5) == 0


def test_phi4_transport_identity():
    d5 = c**4 / 90 * q * m * (q**2 - 2 * m)
    assert sp.expand(_lie(PHI4) + d5) == 0


def test_phi4_leaves_seventh_order_defect():
    assert sp.expand(_defect(h**2 * PHI2 + h**4 * PHI4, 7)) == 0


def _sphere_mean(f):
    """Average over a full refresh: q = sqrt(R) omega, prop:reduction(iii)."""
    out = 0
    for (k,), a in sp.Poly(sp.expand(f), q).terms():
        if k % 2:
            continue
        mom = sp.Integer(1)
        for j in range(k // 2):
            mom *= sp.Integer(2 * j + 1) / (D + 2 * j)
        out += a * R ** (k // 2) * mom
    return sp.expand(out)


@functools.cache
def clean_series():
    """Solves eq:poisson through S^4 with D symbolic; returns b/h^2 coefficients."""

    def powers(f, n):
        out = [f]
        for _ in range(n):
            out.append(_lie(out[-1]))
        return out

    def src(f, k):  # coefficient of S^(2k) in P f
        return _sphere_mean(powers(f, 2 * k)[2 * k]) / sp.factorial(2 * k)

    sols = []
    for n in range(3):
        rhs = src(PHI2, n + 1) + sum(src(sols[j], n + 1 - j) for j in range(n))
        for deg in range(2, 9):
            cs = sp.symbols(f"k1:{deg + 1}")
            a = sum(k * R ** (i + 1) for i, k in enumerate(cs))
            eqs = sp.Poly(sp.expand(src(a, 1) + rhs), R).coeffs()
            sol = sp.solve(eqs, cs, dict=True)
            if sol:
                sols.append(sp.expand(a.subs(sol[0])))
                break
        else:
            raise AssertionError(f"no polynomial solution at order S^{2 * n}")

    def chi2(f):  # E over R ~ chi^2_D
        out = 0
        for (k,), a in sp.Poly(sp.expand(f), R).terms():
            mom = sp.Integer(1)
            for j in range(k):
                mom *= D + 2 * j
            out += a * mom
        return out

    return sols, [sp.factor((chi2(R * a) / D - chi2(a)).subs(c, 1 / (D - 1))) for a in sols]


def test_clean_series_leading_solution():
    sols, _ = clean_series()
    residual = sols[0] + c * R**2 / (24 * (D + 2))
    assert sp.simplify(residual.subs(c, 1 / (D - 1))) == 0


def test_clean_series_coefficients_for_symbolic_dimension():
    # eq:clean-series. The paper checked D in {3, 4, 5, 8, 16}; D is symbolic here.
    _, b = clean_series()
    want = [
        -1 / (6 * (D - 1)),
        1 / (6 * (D - 1) ** 3 * (D + 2)),
        (2 * D**2 - 13 * D - 9) / (60 * (D - 1) ** 5 * (D + 2) ** 2),
    ]
    for got, ref in zip(b, want, strict=True):
        assert sp.simplify(got - ref) == 0
