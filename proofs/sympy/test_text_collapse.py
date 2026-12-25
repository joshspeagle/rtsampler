"""Exact check for the remark after res:collapse (style of proofs/sympy/test_identities.py)."""

import sympy as sp


def test_transverse_mode_equation_moments():
    # The generator of dX = U dt, dU = -(om^2 X + p U) dt - sqrt(2 G) U dB maps X^2, X U, U^2 to the system e:transverse-moments.
    X, U = sp.symbols("X U", real=True)
    k, G, om = sp.symbols("k Gamma omega", positive=True)
    p, q = (k - 2) * G, 2 * (k - 3) * G

    def gen(f):
        return U * sp.diff(f, X) - (om**2 * X + p * U) * sp.diff(f, U) + G * U**2 * sp.diff(f, U, 2)

    m1, m2, m3 = X**2, X * U, U**2
    assert sp.expand(gen(m1) - 2 * m2) == 0
    assert sp.expand(gen(m2) - (m3 - om**2 * m1 - p * m2)) == 0
    assert sp.expand(gen(m3) - (-2 * om**2 * m2 - q * m3)) == 0


def test_transverse_growing_solution():
    # k = 2: e^{mu t} (1, mu/2, mu^2/2 + om^2) solves e:transverse-moments exactly when mu is a root of the cubic.
    G, om, mu = sp.symbols("Gamma omega mu", positive=True)
    p, q = 0, -2 * G
    m = sp.Matrix([1, mu / 2, mu**2 / 2 + om**2])
    M = sp.Matrix([[0, 2, 0], [-(om**2), -p, 1], [0, -2 * om**2, -q]])
    r = (M * m - mu * m).applyfunc(sp.expand)
    cubic = mu**3 - 2 * G * mu**2 + 4 * om**2 * mu - 4 * om**2 * G
    assert r[0] == 0 and r[1] == 0 and sp.expand(2 * r[2] + cubic) == 0
    assert cubic.subs(mu, 0) == -4 * om**2 * G and sp.expand(cubic.subs(mu, 2 * G)) == 4 * om**2 * G
