"""Bracket condition of prop:collapse and the HMC energy error of thm:energy(ii)."""

import pytest
import sympy as sp


@pytest.mark.parametrize("k", [2, 3, 4])
def test_collapse_brackets_span(k):
    # prop:collapse(iii): x-components of [V_i, X_0] and of the sum of [V_i, [V_i, X_0]], |u| = 1.
    # V_i has no x-component and constant coefficients in x, so V_i acts on the x-component alone.
    u = sp.symbols(f"u1:{k + 1}", real=True)
    on_sphere = {u[-1] ** 2: 1 - sum(x**2 for x in u[:-1])}
    reduce_ = lambda f: sp.expand(sp.expand(f).subs(u[-1] ** 3, u[-1] * on_sphere[u[-1] ** 2])
                                  .subs(on_sphere))
    proj = lambda i, j: int(i == j) - u[i] * u[j]
    act = lambda i, f: sum(proj(i, j) * sp.diff(f, u[j]) for j in range(k))
    for j in range(k):
        first = [act(i, u[j]) for i in range(k)]
        assert all(sp.expand(first[i] - proj(i, j)) == 0 for i in range(k))
        second = sum(act(i, first[i]) for i in range(k))
        assert reduce_(second + (k - 1) * u[j]) == 0


def test_hmc_energy_error():
    # thm:energy(ii): rotation, energy error, mean and variance per coordinate, and G_HMC.
    h, v = sp.symbols("h vartheta", positive=True)
    x, p = sp.symbols("x p", real=True)
    chi2 = 1 - h**2 / 4
    M = sp.Matrix([[1 - h**2 / 2, chi2 * h], [-h, 1 - h**2 / 2]])
    drift, kick = sp.Matrix([[1, h / 2], [0, 1]]), sp.Matrix([[1, 0], [-h, 1]])
    assert (drift * kick * drift - M).expand() == sp.zeros(2)
    Q = sp.diag(1, chi2)
    assert (M.T * Q * M - Q).expand() == sp.zeros(2)
    chi, t = sp.symbols("chi t", positive=True)
    pK = p * sp.cos(t) - x * sp.sin(t) / chi  # (x, chi p) rotates by t
    W = (pK**2 - p**2) * h**2 / 8
    claim = h**2 / (8 * chi**2) * (sp.sin(t) ** 2 * (x**2 - chi**2 * p**2)
                                   - chi * sp.sin(2 * t) * x * p)
    assert sp.simplify(sp.expand_trig(sp.expand(W - claim))) == 0
    moment = {0: 1, 1: 0, 2: 1, 3: 0, 4: 3}
    mean = lambda f: sum(c * moment[i] * moment[j]
                         for (i, j), c in sp.Poly(sp.expand(f), x, p).terms())
    m1 = mean(claim)
    var = mean(claim**2) - m1**2
    m1_stated = h**2 * sp.sin(t) ** 2 * (1 - chi**2) / (8 * chi**2)
    assert sp.simplify(m1 - m1_stated) == 0
    assert sp.simplify(m1_stated.subs(chi, sp.sqrt(chi2))
                       - h**4 * sp.sin(t) ** 2 / (32 * chi2)) == 0
    stated = h**4 / (64 * chi**4) * (2 * (1 + chi**4) * sp.sin(t) ** 4
                                     + chi**2 * sp.sin(2 * t) ** 2)
    assert sp.simplify(sp.expand_trig(var - stated)) == 0
    # chi -> 1 as h -> 0.
    assert sp.simplify(sp.expand_trig((stated / h**4).subs(chi, 1)) - sp.sin(t) ** 2 / 16) == 0
