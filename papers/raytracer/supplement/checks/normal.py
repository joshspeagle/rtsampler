"""Checks for the variance on N(0, I) at a fixed step: power series, rescaled scores, attraction of the refreshed map."""
import math
import sympy as sp

# 1. power series of R(alpha, beta)
e, A, B = sp.symbols('epsilon alpha beta')
r1, r2, r3, r4, r5 = sp.symbols('r1:6')
al, be = e * A, e * B
R = 1 + r1 * al + r2 * be + r3 * al**2 + r4 * al * be + r5 * be**2
d2 = al * (R + al / 4) + be
a1 = 1 + d2 / 6 + d2**2 / 120 + d2**3 / 5040; a2 = sp.Rational(1, 2) + d2 / 24 + d2**2 / 720; ch = 1 + d2 / 2 + d2**2 / 24 + d2**3 / 720
E = sp.expand(a1 * R + be * a2 / 2 - ch + al * a1 / 2)
eqs = sp.Poly(E.coeff(e, 1), A, B).coeffs() + sp.Poly(E.coeff(e, 2), A, B).coeffs()
sol = sp.solve(eqs, [r1, r2, r3, r4, r5], dict=True); print(sol)
S = sol[0]; assert [S[k] for k in (r1, r2, r3, r4, r5)] == [sp.Rational(-1, 6), sp.Rational(1, 12), sp.Rational(1, 180), sp.Rational(1, 240), sp.Rational(-1, 720)]
# rescaled scores
Rs = lambda a, b: 1 - a / 6 + b / 12 + a**2 / 180 + a * b / 240 - b**2 / 720
lam = 1 + be / 12
res = sp.series(sp.expand(Rs(lam * al, lam**2 * be)) / lam - Rs(al, 0), e, 0, 3).removeO()
assert sp.simplify(res - e**2 * (A * B / 240 + B**2 / 80)) == 0
print("rescaled scores: residual alpha beta/240 + beta^2/80;  sigma^2 = 12, h = 0.1:", 12 * 1e-4 / 240 + 144 * 1e-4 / 80, "against", 12 * .01 / 12)

# 2. the planar map and its attraction
def F(R, Q, h, s2):
    r = R + h * Q + h * h / 4; p = Q + h / 2; m = R - Q * Q; d = math.sqrt(h * h * r + s2 * h * h)
    a1 = math.sinh(d) / d; a2 = (math.cosh(d) - 1) / d**2; g = s2 * h / 2
    K = (a1 * m + 2 * g * a2 * p) / (math.cosh(d) - h * p * a1)
    return R + 2 * h * Q + h * h * (1 - K), Q + h * (1 - K)
def Rfix(h, s2):
    lo, hi = .75, 1.25
    def E(R):
        d = math.sqrt(h * h * (R + h * h / 4) + s2 * h * h); a1 = math.sinh(d) / d; a2 = (math.cosh(d) - 1) / d**2
        return a1 * R + s2 * h * h * a2 / 2 - math.cosh(d) + h * h * a1 / 2
    for _ in range(80):
        mid = (lo + hi) / 2
        if E(mid) > 0: hi = mid
        else: lo = mid
    return lo
for h, s2, th in ((.05, 0., 1.5), (.05, 12., .5), (.1, 2., 2.1), (.02, 12., 1.57)):
    K = round(th / h); Rst = Rfix(h, s2); ends = []
    dist = {}
    for R0 in (0.0, .3, 4., 25.):
        R = R0
        for n in range(200):
            Q = 0.
            for _ in range(K): R, Q = F(R, Q, h, s2)
            dist[R0, n + 1] = abs(R - Rst)
        ends.append(R)
    # the distance falls by the factor |cos(sqrt(2) K h)| per trajectory near the fixed point: 60 trajectories are too few for K h = 0.5
    n1 = next(n for n in range(1, 201) if dist[.3, n] < 1e-4); rate = dist[.3, n1 + 1] / dist[.3, n1]
    print(f"   distance after 60 trajectories {max(dist[r, 60] for r in (0.0, .3, 4., 25.)):.1e}, factor per trajectory {rate:.4f}, |cos(sqrt(2) K h)| = {abs(math.cos(math.sqrt(2) * K * h)):.4f}")
    a, b = h * h, s2 * h * h
    print(f"h={h}, sigma^2={s2}, Kh={K * h:.2f}: fixed point {Rst:.9f}, series {1 - a / 6 + b / 12 + a * a / 180 + a * b / 240 - b * b / 720:.9f}, largest distance after 200 trajectories {max(abs(x - Rst) for x in ends):.1e}")
    assert max(abs(x - Rst) for x in ends) < 1e-6
    if s2 == 0:
        lo, hi = 1e-9, 3.
        for _ in range(100):
            mid = (lo + hi) / 2
            if 2 * mid * math.tanh(mid / 2) > h * h: hi = mid
            else: lo = mid
        assert abs(lo / math.sinh(lo) - Rst) < 1e-9
# 3. large radii: a trajectory from Q = sqrt(R)/2 lowers sqrt(R) by at least a/8
for h in (.02, .005):
    for a in (.3, 1.5):
        for R0 in (400., 2500.):
            R, Q = R0, math.sqrt(R0) / 2
            for _ in range(round(a / h)): R, Q = F(R, Q, h, 1.)
            assert math.sqrt(R) <= math.sqrt(R0) - a / 8, (h, a, R0, math.sqrt(R0) - math.sqrt(R))
print("large radii: decrease at least a/8")
