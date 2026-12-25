"""Checks for the section on further cases of the collapse: generators of the test functions, the inequalities, simulated growth of small displacements."""
import math
import sys
import numpy as np

rng = np.random.default_rng(8)


def turn(w, u):
    d = np.linalg.norm(w)
    if d == 0: return u
    e = w / d; q = u @ e
    return (u + (math.sinh(d) + (math.cosh(d) - 1) * q) * e) / (math.cosh(d) + q * math.sinh(d))


def richardson(f, t):
    a, b = f(t), f(t / 2); return (4 * b - a) / 3


def generator(F, x, u, score, c, gb, k):
    s = score(x); D = len(x)
    drift = richardson(lambda t: (F(x + t * u, turn(t * c * s, u)) - F(x - t * u, turn(-t * c * s, u))) / (2 * t), 2e-3)
    noise = 0.
    for j in range(k):
        e = np.zeros(D); e[j] = 1
        noise += richardson(lambda t: (F(x, turn(t * e, u)) - 2 * F(x, u) + F(x, turn(-t * e, u))) / t**2, 1e-2)
    return drift + gb * noise


D = 5; c = 1 / (D - 1)
worst = {}
def note(name, a, b, scale=1.):
    worst[name] = max(worst.get(name, 0.), abs(a - b) / (scale + abs(b)))

for trial in range(12):
    for k in (2, 3):
        n = D - k; gb = rng.uniform(.2, 1.5); x = rng.normal(size=D) * .8; u = rng.normal(size=D); u /= np.linalg.norm(u)
        # factors: L_V = x' A x / 2 + sum log cosh, L_perp = y' B y / 2 + 0.2 sum log cosh(y_i)
        A = rng.normal(size=(k, k)); A = A @ A.T / k + .5 * np.eye(k); B = rng.normal(size=(n, n)); B = B @ B.T / n + .5 * np.eye(n)
        m = np.linalg.eigvalsh(B)[0]
        if k == 2: B = m * np.eye(n)
        co = 0. if k == 2 else .2
        lV = lambda xv: -(xv @ A @ xv / 2 + .3 * np.log(np.cosh(xv)).sum()); lP = lambda y: -(y @ B @ y / 2 + co * np.log(np.cosh(y)).sum())
        sV = lambda xv: -(A @ xv + .3 * np.tanh(xv)); sP = lambda y: -(B @ y + co * np.tanh(y))
        score = lambda x: np.concatenate([sV(x[:k]), sP(x[k:])])
        gen = lambda F: generator(F, x, u, score, c, gb, k)
        a = u[:k] @ u[:k]; b = 1 - a; y = x[k:]; om = math.sqrt(c * m); delta = .3
        # condition (i): formula for L F
        k0 = .37; w = math.exp(c * lP(y)); R = 1 + delta - w * w * a; q = c * u[:k] @ sV(x[:k]); Y = -c * y @ sP(y); uy = u[k:] @ y; T = w * w * a * b / R
        def F1(x, u):
            w = math.exp(c * lP(x[k:])); R = 1 + delta - w * w * (u[:k] @ u[:k]); return -math.sqrt(R) - k0 * w * (u[k:] @ x[k:]) / math.sqrt(R)
        rhs = w * w * b * (q + gb * (k - 3 * a) + gb * T) + k0 * w * (Y - b + (q + gb * (k - 2 * a)) * uy) - k0 * w * w * b * w * uy / R * (q + gb * (k - 5 * a) + 3 * gb * T)
        note("generator of the function for (i)", math.sqrt(R) * gen(F1), rhs)
        # condition (ii): reduced quantities
        def red(x, u):
            s1 = np.concatenate([sV(x[:k]), np.zeros(n)]); s2 = np.concatenate([np.zeros(k), sP(x[k:])]); r = c / gb
            return dict(S1=r * np.linalg.norm(s1), S2=r * np.linalg.norm(s2), q1=r * u @ s1, q2=r * u @ s2, b=u[k:] @ u[k:], p1=-c * lV(x[:k]), p2=-c * lP(x[k:]))
        ell = 2 / (3 * k - 7) if k > 2 else .5
        lam = lambda r: (1 + 4 * r['S1']**2)**-.5
        phi = lambda r: 2 / 3 / (1 + math.sqrt(1 + r['S1']**2 + r['S2']**2))
        Zf = lambda r: k * r['p2'] - r['q2'] + r['b'] * (1 - ell * lam(r) * r['q1'])
        def Psif(r):
            q = r['q1'] + r['q2']; return r['p1'] + r['p2'] - (q - phi(r) * q * q / 2) / (k - 1) + r['b'] / (2 * (k - 1))
        z = red(x, u); S1, S2, q1, q2 = z['S1'], z['S2'], z['q1'], z['q2']; q = q1 + q2; Sq = S1**2 + S2**2
        t = 1e-4; sd = lambda v: (score(x + t * v) - score(x - t * v)) / (2 * t); du = sd(u); r = c / gb**2
        d1 = r * u[:k] @ du[:k]; d2 = r * u[k:] @ du[k:]
        note("L p", gen(lambda x, u: red(x, u)['p1']), -gb * q1); note("L p", gen(lambda x, u: red(x, u)['p2']), -gb * q2)
        note("L b", gen(lambda x, u: u[k:] @ u[k:]), 2 * gb * (q2 - (q + k - 3 + 3 * b) * b))
        note("L q2", gen(lambda x, u: red(x, u)['q2']), gb * (d2 + S2**2 - (q + k - 2 + 2 * b) * q2))
        note("L q", gen(lambda x, u: red(x, u)['q1'] + red(x, u)['q2']), gb * (d1 + d2 + Sq - (q + k - 2 + 2 * b) * q - q1))
        if k == 3:
            grad_lam = (lam(red(x + t * u, u)) - lam(red(x - t * u, u))) / (2 * t); grad_phi = (phi(red(x + t * u, u)) - phi(red(x - t * u, u))) / (2 * t); la, ph = lam(z), phi(z)
            rZ = -S2**2 + q * q2 - d2 - 2 * (k - 3) * b - 6 * b * b - 2 * (1 - la) * b * q1 + 12 * ell * la * b * b * q1 - ell * la * (b * (S1**2 + d1 - 3 * q * q1) + 2 * q1 * q2) - ell * b * q1 * grad_lam / gb
            note("L Z", gen(lambda x, u: Zf(red(x, u))), gb * rZ)
            rP = -ph * q * q * (k - 1 + 2 * b) + b * q + ph * q * q2 - b * (k - 3 + 3 * b) - (1 - ph * q) * (Sq - q * q + d1 + d2) + ph * (S1**2 - 2 * q * q1 + (1 - b) * q * q) + q * q * grad_phi / (2 * gb)
            note("L Psi", gen(lambda x, u: Psif(red(x, u))), gb * rP / (k - 1))
        # condition (iii): formula for L F
        if k == 2:
            ep = gb / om
            def F2(x, u):
                y = x[k:]; a = u[:k] @ u[:k]; b = 1 - a; ch = om**2 * y @ y; xi = om * u[k:] @ y; w = math.exp(-ch / 2); R = 1 + delta - w * w * a; H = w * w * b - 1 + w * w; J = w * w * (b * ch - xi * xi)
                return -math.log(R) - ep * w * xi / R - ep / 2 * w * xi * H / R**2 - math.log(delta + J) / 2
            ch = om**2 * y @ y; xi = om * uy; w = math.exp(-ch / 2); R = 1 + delta - w * w * a; H = w * w * b - 1 + w * w; J = w * w * (b * ch - xi * xi)
            al, T, ze, g, nu = w * w * b / R, w * (b - ch) / R, H / R, w * xi / R, J / (delta + J)
            X2 = 2 * al * (q1 + 2 - 3 * a) + 8 * a * al**2; X1 = X2 - (q1 + 2 - 2 * a) - 4 * a * al
            E = 2 * al * (q1 + 2 - 3 * a + 2 * a * al) + nu * (q1 + 2 - 3 * a + 2 * a * nu) - (T + ep * g * X1) - .5 * (T * ze - 4 * w * g * g + ep * g * (ze * X1 + X2 * (ze - 1) + 4 * a * al * (2 * al - 1) * (ze - 1)))
            note("generator of the function for (iii)", gen(F2), gb * E)
for name, v in worst.items(): print(f"{name}: largest relative difference {v:.1e}")
assert max(worst.values()) < 2e-6

# inequalities in reduced variables, condition (i)
n = 400000; bad = 0
k = rng.integers(3, 9, n); La = np.exp(rng.uniform(0, 1.2, n)); go = np.exp(rng.uniform(-4, 1.5, n))       # go = gamma-bar / omega, unit gamma-bar = 1
A = 1 + (k + 1)**2 * go**2 / 2 + (k + 4) * go; B = 4 * A + 8; k0 = np.exp(-2 * La * B) / (4 * A * (La * B + 2)); om = 1 / go
b = np.exp(rng.uniform(-30, 0, n)); a = 1 - b; ch = np.exp(rng.uniform(-30, 3, n)); lw2 = -ch * rng.uniform(1, La); w = np.exp(lw2 / 2)
Y = ch * rng.uniform(1, La); uy = np.sqrt(b * ch) / om * rng.uniform(-1, 1, n); q = k0 * rng.uniform(-1, 1, n) * np.sqrt(a); de = np.exp(rng.uniform(-30, 0, n))
R = de - np.expm1(lw2) + w * w * b; T = w * w * a * b / R
lhs = w * w * b * (q + (k - 3 * a) + T) + k0 * w * (Y - b + (q + (k - 2 * a)) * uy) - k0 * w * w * b * w * uy / R * (q + (k - 5 * a) + 3 * T); low = k0 * w * w * b - k0 * (2 + A) * de
print("condition (i): smallest (left - right)/scale of the lower bound", np.min((lhs - low) / (np.abs(lhs) + np.abs(low))))
assert np.min((lhs - low) / (np.abs(lhs) + np.abs(low))) > -1e-9

# condition (ii)
def sample(n, scale):
    k = rng.integers(3, 8, n).astype(float); La = np.exp(rng.uniform(0, 1.0, n)); ep = np.exp(rng.uniform(-3, 0, n)) / (1e5 * k**2 * La**4)
    S = scale(ep, k, La, n); th = np.exp(rng.uniform(-12, 0, n)) * math.pi / 2; flip = rng.random(n) < .5; th = np.where(flip, th, math.pi / 2 - th); S1, S2 = S * np.cos(th), S * np.sin(th)
    b = np.where(rng.random(n) < .5, np.exp(rng.uniform(-40, 0, n)), rng.random(n)); b = np.where(rng.random(n) < .05, 0, b); a = 1 - b
    r = lambda: np.where(rng.random(n) < .3, np.sign(rng.uniform(-1, 1, n)), rng.uniform(-1, 1, n))
    q1, q2 = np.sqrt(a) * S1 * r(), np.sqrt(b) * S2 * r(); d1, d2 = a * ep**2 * r(), b * ep**2 * r()
    pj = lambda S: S**2 / (2 * ep**2) * np.exp(rng.uniform(0, 1, n) * 3 * np.log(La)) / La
    p1, p2 = pj(S1), pj(S2); g1, g2 = ep**2 * np.sqrt(a) * r(), ep**2 * np.sqrt(b) * r()     # u.grad S_j / gamma-bar
    return k, La, ep, S1, S2, b, a, q1, q2, d1, d2, p1, p2, g1, g2
def evaluate(v):
    k, La, ep, S1, S2, b, a, q1, q2, d1, d2, p1, p2, g1, g2 = v
    ell = 2 / (3 * k - 7); lam = (1 + 4 * S1**2)**-.5; q = q1 + q2; S2t = S1**2 + S2**2; S = np.sqrt(S2t); phi = 2 / 3 / (1 + np.sqrt(1 + S2t)); Del = S1**2 - q1**2 + S2**2 - q2**2 - 2 * q1 * q2
    gl = -4 * lam**3 * S1 * g1; gp = -2 / 3 / (1 + np.sqrt(1 + S2t))**2 / np.sqrt(1 + S2t) * (S1 * g1 + S2 * g2)
    Z = k * p2 - q2 + b * (1 - ell * lam * q1); one = -np.expm1(-.5 * np.log1p(4 * S1**2))
    LZ = -S2**2 + q * q2 - d2 - 2 * (k - 3) * b - 6 * b * b - 2 * one * b * q1 + 12 * ell * lam * b * b * q1 - ell * lam * (b * (S1**2 + d1 - 3 * q * q1) + 2 * q1 * q2) - ell * b * q1 * gl
    LP = (-phi * q * q * (k - 1 + 2 * b) + b * q + phi * q * q2 - b * (k - 3 + 3 * b) - (1 - phi * q) * (Del + d1 + d2) + phi * (S1**2 - 2 * q * q1 + (1 - b) * q * q) + q * q * gp / 2) / (k - 1)
    cZ = (-ell * lam * b, q2 - 2 * b + 3 * ell * lam * b * q1); cP = (-(1 - phi * q) / (k - 1), ((1 - phi * q) * q - b) / (k - 1))
    G = lambda x, y: 2 * (x[0] * y[0] * S1**2 + (x[0] * y[1] + x[1] * y[0]) * q1 + x[1] * y[1] * a)
    Psi = p1 + p2 - (q - phi * q * q / 2) / (k - 1) + b / (2 * (k - 1))
    return Z, LZ, G(cZ, cZ), LP, G(cP, cP), G(cZ, cP), Psi, S
near = lambda ep, k, La, n: np.sqrt(ep / (32 * k * La)) * np.exp(rng.uniform(-25, 0, n))
far = lambda ep, k, La, n: np.sqrt(480) * ep * np.exp(rng.uniform(0, 25, n))
tol = 1e-9
for name, sc in (("near", near), ("away", far)):
    v = sample(600000, sc); k, La, ep, S1, S2, b, a, q1, q2, d1, d2, p1, p2, g1, g2 = v; Z, LZ, GZ, LP, GP, GX, Psi, S = evaluate(v); Q = S**2 / (S + 2); ok = Z > 0
    # the formula for Gamma(Z, Z) and (L Z) use q2 V u.e coefficients: check the size bounds
    s = k * p2 + b; assert np.all(Z[ok] >= .25 * s[ok] * (1 - tol)) and np.all(Z <= 2 * s * (1 + tol)); assert np.all(GZ <= 1800 * Z**2 * (1 + tol) + 1e-300)
    print(f"{name}: Z/(k p2 + b) in [{np.min(Z[ok] / s[ok]):.3f}, {np.max(Z[ok] / s[ok]):.3f}], largest Gamma(Z,Z)/Z^2 {np.max(GZ[ok] / Z[ok]**2):.0f}")
    bound = (2 * ep**2 - Q / 20) / (k - 1); assert np.all(LP + GP / 96 <= bound + 1e-12 * (np.abs(LP) + GP + S**2)), "c"
    assert np.all(np.abs(GX) <= 180 / (k - 1) * (S + 1) * Z * (1 + tol) + 1e-300), "d"
    if name == "near":
        rho = ep**2 / (8 * k * La**2); L = LZ + rho * Z; mag = S2**2 + b * b + np.abs(q1 * q2) + b * S1 + ep**2 * b
        assert np.all(L <= 4 * Z + 1e-13 * mag) and np.all(L * Z <= GZ / 4 + 1e-12 * mag * Z), "a"; print("   claim (a) holds")
    else:
        assert np.all(LZ <= 120 * Q * Z + 1e-12 * (S2**2 + b * S + np.abs(q1 * q2))), "b"; print("   claim (b) holds")
    be = ep**2 / 360; lg = np.log(be * (k - 1) / (k * La**2)) + (Psi - 90 * La**2 - 1) / 48; g = np.exp(np.minimum(lg, 600)); de = np.exp(rng.uniform(-40, 0, len(k))); rho = ep**2 / (8 * k * La**2)
    K = be * (LZ - (1 - be) * GZ / (2 * (Z + de))) + (g / (1 + g)) / 48 * ((Z + de) * (LP + GP / 96) + be * GX); r = de - .5 * be * rho * Z
    size = be * (np.abs(LZ) + GZ / (Z + de)) + ((Z + de) * (np.abs(LP) + GP) + be * np.abs(GX)) / 48
    print("   key inequality: largest (left - right)/size", np.max((K - r) / (np.abs(r) + size))); assert np.max((K - r) / (np.abs(r) + size)) < 1e-9

# condition (iii): lower bound at delta = 0
n = 2000000; ep = rng.uniform(0, .1, n); q1 = rng.uniform(-.04, .04, n); b = np.where(rng.random(n) < .5, np.exp(rng.uniform(-25, 0, n)), rng.random(n)); ch = np.exp(rng.uniform(-25, 3, n)); a = 1 - b
rr = rng.uniform(-1, 1, n); xi = np.sqrt(b * ch) * rr; w = np.exp(-ch / 2); om2 = -np.expm1(-ch); R = om2 + w * w * b; J = w * w * b * ch * (1 - rr**2)
al, T, g = w * w * b / R, w * (b - ch) / R, w * xi / R; ze = 2 * al - 1; nu = (J > 0) * 1.; X2 = 2 * al * (q1 + 2 - 3 * a) + 8 * a * al**2; X1 = X2 - (q1 + 2 - 2 * a) - 4 * a * al
E = 2 * al * (q1 + 2 - 3 * a + 2 * a * al) + nu * (q1 + 2 - 3 * a + 2 * a * nu) - (T + ep * g * X1) - .5 * (T * ze - 4 * w * g * g + ep * g * (ze * X1 + X2 * (ze - 1) + 4 * a * al * (2 * al - 1) * (ze - 1)))
print("condition (iii): smallest E_0 / (w (b + chi)):", np.min(E / (w * (b + ch)))); assert np.min(E / (w * (b + ch))) > .01
import sympy as sp
z, B_, t = sp.symbols('z b t')
pol = 2 * (1 - z)**3 * B_**3 + (sp.Rational(1, 4) + sp.Rational(19, 2) * z - sp.Rational(55, 4) * z**2 + 4 * z**3) * B_**2 + (z - 3 * z**2 - 2 * z**3 + sp.Rational(13, 4) * z**4) * B_ + z**2 - z**4 / 4
# coefficients in the Bernstein basis of degree (4, 3)
co = sp.Poly(sp.expand(sp.expand((1 + t)**4 * (1 + sp.Symbol('s'))**3 * pol.subs({z: t / (1 + t), B_: sp.Symbol('s') / (1 + sp.Symbol('s'))}).together()).simplify()), t, sp.Symbol('s')).coeffs(); print("Bernstein coefficients nonnegative:", all(q >= 0 for q in co), "smallest", min(co))
W, C = sp.symbols('w chi'); 
diff = 2 * W * B_ * ((1 - W**2) * (3 * B_ - 1) + W**2 * B_ * (1 + B_)) - (B_ - C) * ((1 - W**2) / 2 + sp.Rational(3, 2) * W**2 * B_) + 2 * W**2 * B_ * C - (B_ + C) * (1 - W**2 + W**2 * B_) / 4
print("polynomial of (a):", sp.expand(diff.subs(C, 2 * z + z**2).subs(W, 1 - z) - pol) == 0, " slope in chi:", sp.factor(sp.diff(diff, C)))
