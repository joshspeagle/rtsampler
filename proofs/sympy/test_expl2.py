"""Identities and constants in the proof of prop:low-friction, rates at lower frictions (SymPy, exact)."""
import sympy as sp

b, c, s, q, w, m, M, g, h, z = sp.symbols("b c sigma q varpi m M g h z", positive=True)
GRAM = {(i, j): sp.Symbol(f"g_{min(i, j)}{max(i, j)}", real=True) for i in "dpa" for j in "dpa"}
d, p, a = ({k: int(k == n) for k in "dpa"} for n in "dpa")


def zero(expr):
    return sp.simplify(sp.expand(sp.together(expr))) == 0


def dot(u, v):
    """Inner product of two combinations of the vectors d, p and a."""
    return sum(x * y * GRAM[(i, j)] for i, x in u.items() for j, y in v.items())


def lin(*terms):
    out = {k: 0 for k in "dpa"}
    for k, u in terms:
        for i, x in u.items():
            out[i] += k * x
    return out


def form(u, v):
    return dot(u, u) - 2 * b * dot(u, v) + c * dot(v, v)


S = (1 - s) * (s - c)
T = lin((s * w, a), (-S, d))


def test_change_of_the_form():
    """The display before e:low-circle."""
    new = lin((1 + c, d), (-c, p), (-w, a))
    r = lin((s**2 - c, p), (-b * (s**2 + c) / c, d), (1 + c, d), (-w, a))
    left = (s**2 - c) * (form(new, d) - s**2 * form(d, p))
    right = dot(T, T) - 2 * (s**2 + c - 2 * b * s) * dot(T, d) + (2 * c * s - b * (s**2 + c)) ** 2 / c * dot(d, d) - c * dot(r, r)
    assert zero(left - right)


def test_bound_for_T():
    """Equality if |a|^2 = (m + M) a.d - m M |d|^2."""
    zeta2 = (s * w * m - S) * (s * w * M - S)
    left = (dot(T, T) + zeta2 * dot(d, d)).expand().subs(GRAM[("a", "a")], (m + M) * GRAM[("a", "d")] - m * M * GRAM[("d", "d")])
    assert zero(left - (s * w * (m + M) - 2 * S) * dot(T, d))


def test_gap():
    """e:low-gap, with tanh and cosh of gamma h / 2 in terms of q."""
    k = q**2
    vp = h**2 * (1 + k) / 2
    gap = 4 * ((1 - k) / (1 + k)) ** 2 - (m + M - 2 * g * 2 * q / (1 + k)) * h**2
    assert zero((1 + k) ** 2 / 2 * gap - (2 * (1 - k) ** 2 - (1 + k) * vp * (m + M) + 4 * q * vp * g))


def test_bounds_for_z():
    """The two differences of squares behind e:low-z."""
    l = sp.Symbol("s", nonnegative=True)
    z2 = w**2 * g**2 - w * l * (m + M) + l**2
    low = w * g**2 - l * (m + M)
    assert zero(g**2 * z2 - low**2 - (l * (m + M) * low + g**2 * l**2))
    assert zero((w * g - l) ** 2 - z2 - w * l * (m + M - 2 * g))


def test_size_of_the_form():
    """(1 + c - 2 b) U with b U = q sigma (2 q - z)."""
    rho = sp.Symbol("rho", positive=True)
    sg = 1 - rho
    U = sg**2 + q**2
    bb = q * sg * (2 * q - z) / U
    assert zero((1 + q**2 - 2 * bb) * U - ((1 - q**2) ** 2 - rho * (2 * (1 - q**2) - (1 + q**2) * rho) + 2 * q * sg * z))


def test_determinant():
    """Part (v): the two versions of the determinant and the first version times C'."""
    C, t, B = sp.symbols("C tau b", real=True)
    t1 = (1 + c) * t
    F = (C - c**2) * (1 - C)
    first = C * t1**2 - 2 * B * (C + c) * t1 + B**2 * (1 + c) ** 2
    det = (C - c**2) * (1 - C - t1**2 + 2 * B * t1) - (c * t1 - B * (1 + c)) ** 2
    assert zero(F - (C * (1 + c) ** 2 - (C + c) ** 2))
    assert zero(det - (F - first))
    assert zero(det - ((1 - t**2) * F - ((C + c) * t - B * (1 + c)) ** 2))
    assert zero(C * first - ((C * t1 - B * (C + c)) ** 2 + B**2 * F))


def test_constants():
    r = sp.Rational
    assert r(5, 6) ** 2 + r(19, 24) / 6 <= 1 - r(25, 24) / 6
    assert sp.exp(-1) >= r(9, 25)
    assert 24 / (1 + r(9, 25)) <= 18 and (1 + r(9, 25)) ** 2 / (2 * r(9, 25)) <= r(13, 5)
    assert 18 * 8 == 144 and 18 * r(13, 5) <= r(144, 3)
    assert 128 * 2 * r(3, 2) * 12 * r(17, 3) * r(11, 16) ** 2 * 4 == 49368 and 20 <= r(3, 2) * 14


if __name__ == "__main__":
    k = 0
    for name, f in list(globals().items()):
        if name.startswith("test_"):
            f()
            k += 1
            print("ok", name)
    print(k, "checks")
