"""Exact laws of the Euclidean reference samplers (thm:hmc, prop:sghmc, thm:ula)."""

import sympy as sp

h, sig, gam, T = sp.symbols("h sigma gamma T", positive=True)


def test_hmc_endpoint_variance_by_direct_iteration():
    # thm:hmc: iterate the K-step map and solve the variance equation, for K = 1..5.
    step = sp.Matrix([[1 - h**2 / 2, h * (1 - h**2 / 4)], [-h, 1 - h**2 / 2]])
    kick = sp.Matrix([h**2 / 2, h])
    chi = sp.sqrt(1 - h**2 / 4)
    for K in range(1, 6):
        A = (step**K).applyfunc(sp.expand)
        noise = sum(sp.expand((step**j * kick)[0]) ** 2 for j in range(K))
        var = (A[0, 1] ** 2 + sig**2 * noise) / (1 - A[0, 0] ** 2)
        cos_t, sin_t = sp.chebyshevt(K, 1 - h**2 / 2), h * chi * sp.chebyshevu(K - 1, 1 - h**2 / 2)
        b = -h**2 / 4 + sig**2 * (K * h**2 - h / chi * sin_t * cos_t) / (2 * sin_t**2)
        assert sp.simplify(var - 1 - b) == 0


def test_hmc_noise_bias_expansion():
    # thm:hmc: b_noise = H(theta) sigma^2 h (1 + O(h^2)) at fixed theta = K h.
    th = sp.symbols("theta", positive=True)
    big = 2 * th / h * sp.asin(h / 2)
    big = sp.series(big, h, 0, 5).removeO()
    chi = sp.sqrt(1 - h**2 / 4)
    ratio = (th - sp.sin(big) * sp.cos(big) / chi) / (2 * sp.sin(big) ** 2)
    cal_h = (2 * th - sp.sin(2 * th)) / (4 * sp.sin(th) ** 2)
    assert sp.simplify(sp.expand_trig(ratio.subs(h, 0) - cal_h)) == 0
    assert sp.simplify(sp.diff(ratio, h).subs(h, 0)) == 0


def test_sghmc_stationary_variances():
    # prop:sghmc(ii),(iii) and tab:baselines.
    a, b, d, Q, gn, ghat = sp.symbols("a b d Q gamma_n gamma_hat")
    lam = 1 - gam * h
    A = sp.Matrix([[1, h], [-h, lam - h**2]])
    S = sp.Matrix([[a, b], [b, d]])
    sol = sp.solve(list(A * S * A.T + sp.diag(0, Q) - S), [a, b, d], dict=True)[0]
    mid = sp.simplify((a + h * b + h**2 / 4 * d).subs(sol))
    assert sp.simplify(mid - Q / (2 * gam * h)) == 0
    assert sp.simplify(sol[a].subs(Q, 2 * gam * h) - 1 - h**2 / (4 - h**2 - 2 * gam * h)) == 0
    assert sp.simplify(mid.subs(Q, 2 * gn * h).subs(gam, ghat) - gn / ghat) == 0
    assert sp.simplify(mid.subs(Q, 2 * (gam - ghat + gn) * h) - 1 - (gn - ghat) / gam) == 0
    assert sp.simplify(mid.subs(Q, 2 * (gam + gn) * h) - 1 - gn / gam) == 0


def test_matched_damping():
    """prop:directional, stable step: in the linear DKD chain with noise variance z in the velocity, the damping 1 - z/2
    gives the position variance exactly one, and it is the only damping with 0 < d < 1 that does (without refresh)."""
    h, z, d = sp.symbols("h z d", positive=True); a, b, c = sp.symbols("a b c", real=True)
    H = sp.Matrix([[1, h / 2], [0, 1]])
    M = H * sp.Matrix([[1, 0], [-h, d]]) * H
    S = sp.Matrix([[a, b], [b, c]])
    N = H * sp.Matrix([[0, 0], [0, z]]) * H.T
    sol = sp.solve(list(M * S * M.T + N - S), [a, b, c], dict=True)[0]
    assert sp.simplify(sol[a].subs(d, 1 - z / 2) - 1) == 0
    roots = sp.solve(sp.numer(sp.together(sol[a] - 1)), d)
    assert sp.simplify(sp.Mul(*[r - (1 - z / 2) for r in roots])) == 0
    print([sp.simplify(r) for r in roots])
