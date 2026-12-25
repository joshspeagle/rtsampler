"""Values of the energy error off the typical shell of N(0, I_D) (paper: prop:off-shell, cor:block and the text after them).

With R = |x|^2 / (D - 1), b = x.u / sqrt(D - 1) and the step t = h / sqrt(D - 1) the drifts and the exact kicks act on (R, b)
without the dimension, and W / (D - 1) = (R' - R) / 2 + sum log Z. `run` is this recursion. The coefficient
kappa(rho) = beta_2 (rho^2 - m) of the paper uses the solution of R' = 2 q, q' = 1 - (R - q^2) from (rho^2, 0).
"""

import mpmath as mp

mp.mp.dps = 30
QUARTER = mp.pi / 2
DKD = (("d", mp.mpf(1) / 2), ("k", mp.mpf(1)), ("d", mp.mpf(1) / 2))
KDK = (("k", mp.mpf(1) / 2), ("d", mp.mpf(1)), ("k", mp.mpf(1) / 2))
BLOCK = KDK + DKD + KDK
BETA = {DKD: mp.mpf(1) / 12, KDK: -mp.mpf(1) / 24}


def run(moves, t, R, b):
    """End state and W / (D - 1) of a list of sub-moves with arcs in units of t."""
    R0, logs = R, mp.mpf(0)
    for kind, arc in moves:
        a = arc * t
        if kind == "d":
            R, b = R + 2 * a * b + a**2, b + a
        else:
            r = mp.sqrt(R)
            z = mp.cosh(a * r) - b / r * mp.sinh(a * r)
            b, logs = (b * mp.cosh(a * r) - r * mp.sinh(a * r)) / z, logs + mp.log(z)
    return R, b, (R - R0) / 2 + logs


def flow(rho, angle):
    """(R, q) at the given time from (rho^2, 0)."""
    R, q = mp.odefun(lambda _, y: [2 * y[1], 1 - y[0] + y[1] ** 2], 0, [mp.mpf(rho) ** 2, mp.mpf(0)])(angle)
    return R, q


def kappa(rho, scheme, angle=QUARTER):
    R, q = flow(rho, angle)
    return BETA[scheme] * (mp.mpf(rho) ** 2 - (R - q**2))


def dot(p, q):
    return mp.fsum(a * b for a, b in zip(p, q))


def in_space(moves, h, x, u):
    """W of the same list in R^D, from the vectors x and u."""
    D = len(x)
    start, logs = dot(x, x) / 2, mp.mpf(0)
    for kind, arc in moves:
        a = arc * h
        if kind == "d":
            x = [p + a * q for p, q in zip(x, u)]
        else:
            r = mp.sqrt(dot(x, x))
            e, tau = [-p / r for p in x], a * r / (D - 1)
            w = dot(u, e)
            z = mp.cosh(tau) + w * mp.sinh(tau)
            u = [(q + (mp.sinh(tau) + w * (mp.cosh(tau) - 1)) * p) / z for p, q in zip(e, u)]
            logs += mp.log(z)
    return dot(x, x) / 2 - start + (D - 1) * logs


def test_reduction_to_the_plane():
    for D, x, u in (
        (3, (1, -2, 1), (2, 3, 6)),
        (5, (3, 1, -1, 2, 2), (1, -1, 4, 0, 2)),
        (7, (1, 1, 4, -2, 0, 1, 3), (2, 0, -1, 1, 5, 1, 1)),
    ):
        x, u = [mp.mpf(v) for v in x], [mp.mpf(v) for v in u]
        n = mp.sqrt(mp.fsum(v**2 for v in u))
        u = [v / n for v in u]
        s = mp.sqrt(D - 1)
        R, b = mp.fsum(v**2 for v in x) / (D - 1), mp.fsum(p * q for p, q in zip(x, u)) / s
        for moves in (DKD * 3, KDK * 2 + DKD, BLOCK * 2):
            assert abs(in_space(moves, mp.mpf("0.7"), x, u) - (D - 1) * run(moves, mp.mpf("0.7") / s, R, b)[2]) < mp.mpf(10) ** -25


def test_coefficients_at_quarter_turns():
    for rho, value in ((mp.mpf(1) / 2, "-0.0808"), (QUARTER, "0.1713"), (mp.mpf(5) / 2, "0.5156")):
        k = kappa(rho, DKD)
        assert f"{float(k):.4f}" == value, mp.nstr(k, 8)
        assert abs(kappa(rho, KDK) + k / 2) < mp.mpf(10) ** -20
        # the energy error of K steps of size QUARTER / K approaches kappa t^2 with an error of order t^4
        for scheme in (DKD, KDK):
            err = [abs(run(scheme * K, QUARTER / K, rho**2, mp.mpf(0))[2] / (QUARTER / K) ** 2 - BETA[scheme] / BETA[DKD] * k) for K in (40, 80, 160)]
            assert err[2] < mp.mpf("1.5e-3") and all(3.8 < err[i] / err[i + 1] < 4.2 for i in (0, 1)), err


def test_no_error_from_the_mode():
    """From the mode W = 0 and |x| = K h, along a ray through the origin (b^2 = R)."""
    for moves in (DKD, KDK, BLOCK):
        T = mp.fsum(a for kind, a in moves if kind == "d")
        for a in (mp.mpf("0.3"), mp.mpf("1.7")):
            R, b, w = run(moves, mp.mpf("0.4"), a**2, a)
            assert abs(w) < mp.mpf(10) ** -25 and abs(b - a - T * mp.mpf("0.4")) < mp.mpf(10) ** -25 and abs(R - b**2) < mp.mpf(10) ** -25


def test_radii_of_quarter_turns():
    """The radii at the ends of quarter turns of the flow, from the first trajectory from the mode on."""
    rho, path = QUARTER, []
    for _ in range(7):
        rho = mp.sqrt(flow(rho, QUARTER)[0])
        path.append(rho)
    assert [mp.nstr(r, 4) for r in path] == ["0.8235", "1.117", "0.9348", "1.041", "0.9758", "1.015", "0.9911"], path
    # DKD steps are rejected outside and KDK steps inside of the shell
    assert kappa(QUARTER, DKD) > 0 > kappa(QUARTER, KDK) and kappa(path[0], KDK) > 0 > kappa(path[0], DKD)


def test_values_at_dimension_1000():
    """D = 1000, h_perp = 1/4 and K = 6 from |x| = (pi/2) sqrt(D) with x.u = 0."""
    D, s = 1000, mp.sqrt(mp.mpf(1000) / 999)
    R = QUARTER**2 * s**2
    W = [(D - 1) * run(moves, s / 4, R, mp.mpf(0))[2] for moves in (DKD * 6, KDK * 6, BLOCK * 2)]
    assert [mp.nstr(w, 3) for w in W] == ["10.7", "-5.28", "0.628"], W


def test_block_is_of_fourth_order():
    """Blocks of three steps of size t: w = O(t^4), here from rho = pi/2 over a quarter turn."""
    c = []
    for n in (4, 8, 16, 32):
        t = QUARTER / (3 * n)
        c.append(run(BLOCK * n, t, QUARTER**2, mp.mpf(0))[2] / t**4)
    assert all(abs(c[i + 1] - c[i]) < abs(c[i] - c[i - 1]) / 3 for i in (1, 2)) and mp.nstr(c[-1], 3) == "0.121", c


if __name__ == "__main__":
    for name, test in list(globals().items()):
        if name.startswith("test_"):
            test()
            print("ok", name)
