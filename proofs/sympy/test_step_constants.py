"""Splitting constants (res:schemes), finite-step radius (res:finiteD), energy bound constant."""

import mpmath as mp
import sympy as sp


def _kappa(parts):
    """Sum of 12 n^2 (lambda / 3 - Delta / 2) over (n, lambda, Delta, weight)."""
    return sum(w * 12 * n**2 * (l / 3 - d / 2) for n, l, d, w in parts)


def test_splitting_constants():
    # res:schemes and tab:integrators.
    one, half, quarter = sp.Integer(1), sp.Rational(1, 2), sp.Rational(1, 4)
    zero = sp.Integer(0)
    assert _kappa([(one, one, half, one)]) == 1  # DKD and cached KDK
    assert _kappa([(half, half, zero, one), (half, half, half, one)]) == quarter
    randomized = [(one, one, half, half), (one, one, half, quarter),
                  (half, half, zero, quarter), (half, half, half, quarter)]
    assert _kappa(randomized) == sp.Rational(13, 16)
    assert sum(w * n**2 for n, _, _, w in randomized) == sp.Rational(7, 8)
    assert sum(w for *_, w in randomized) == sp.Rational(5, 4)


def test_yoshida_constants():
    # res:schemes: kappa = 0 for the fourth-order scheme, entered at its boundary.
    w1 = 1 / (2 - sp.cbrt(2))
    w0 = 1 - 2 * w1
    drifts, kicks = [w1 / 2, (w0 + w1) / 2, (w0 + w1) / 2, w1 / 2], [w1, w0, w1]
    parts = [(k, k, sum(drifts[: e + 1]) - sum(kicks[:e]), 1) for e, k in enumerate(kicks)]
    assert sp.radsimp(sp.expand(sp.simplify(_kappa(parts)))).equals(0)
    kgam = sum(k**2 for k in kicks)
    assert abs(sp.N(kgam, 20) - sp.Float("6.549736", 20)) < 5e-7
    assert abs(sp.N(3 * kgam, 20) - sp.Float("19.649", 20)) < 5e-4


def test_noisy_circular_orbit_series():
    # res:finiteD(ii): fixed point of the limit map and its series through h^3.
    h, g, r, a1, a2, C = sp.symbols("h gamma r a1 a2 C")
    # The kick maps p = h/2 to p' = -h/2, with C = cosh(delta), h^2 r = delta^2 - 2 g h.
    p = h / 2
    kick = (p - h * r * a1 + a2 * h**2 * p * r) + p * (C - h * p * a1)
    delta2 = h**2 * r + 2 * g * h
    fixed = (r - h**2 / 4) * a1 + g * h * a2 - C + h**2 * a1 / 2
    assert sp.expand(kick + h * fixed - (h / 2) * (a2 * delta2 - (C - 1))) == 0
    k = sp.symbols("k1:4")
    R = 1 + sum(c * h ** (i + 1) for i, c in enumerate(k))
    d2 = h**2 * (R + h**2 / 4) + 2 * g * h
    ser = lambda off: sum(d2**j / sp.factorial(2 * j + off) for j in range(5))
    eq = sp.expand(R * ser(1) + g * h * ser(2) - ser(0) + h**2 / 2 * ser(1))
    sol = {}
    for n in range(1, 4):
        sol[k[n - 1]] = sp.solve(eq.coeff(h, n).subs(sol), k[n - 1])[0]
    want = [g / 6, -sp.Rational(1, 6) - g**2 / 180, g / 120 + g**3 / 3780]
    assert all(sp.expand(sol[c] - w) == 0 for c, w in zip(k, want))


def test_finite_dimension_noise_bias():
    # res:finiteD(i): eta = sigma^2 c h^2 / 12 with sigma^2 = 2 gamma / h_perp, h = h_perp sqrt(D).
    D, hp, g = sp.symbols("D h_perp gamma", positive=True)
    eta = 2 * g / hp / (D - 1) * D * hp**2 / 12
    assert sp.simplify(eta - D / (D - 1) * g * hp / 6) == 0


def test_energy_remainder_bound_is_sharp():
    # lem:beskos-gamma: |Gamma_r| <= delta^5 |beta| / 45, attained as delta, beta -> 0.
    mp.mp.dps = 40

    def ratio(d, b):
        gam = d / 2 * (mp.tanh(b + d / 2) + mp.tanh(b - d / 2)) - mp.log(
            mp.cosh(b + d / 2) / mp.cosh(b - d / 2))
        area = mp.cosh(d / 2) ** 2 + mp.sinh(b) ** 2
        return abs(gam + d**2 / 12 * mp.sinh(d) * mp.sinh(2 * b) / area**2) * 45 / (d**5 * b)

    grid = [mp.mpf(j) / 8 for j in range(1, 33)]
    assert max(ratio(d, b) for d in grid for b in grid) <= 1
    assert ratio(mp.mpf("1e-3"), mp.mpf("1e-3")) > mp.mpf("0.99999")
