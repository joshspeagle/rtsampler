"""Checks for the section on strong noise in a fixed dimension, on the forms of the refresh and on unequal noise with full refreshes."""
import math
import numpy as np
from scipy import integrate, stats

rng = np.random.default_rng(12)


def turn(w, u):
    d = np.sqrt((w * w).sum(-1)); q = (u * w).sum(-1) / np.where(d > 0, d, 1); Z = np.cosh(d) + q * np.sinh(d)
    return (u + ((np.sinh(d) + (np.cosh(d) - 1) * q) / np.where(d > 0, d, 1))[..., None] * w) / Z[..., None], Z


# 1. expansion of the defect: a ~ s^2, b ~ s, eta ~ s^2
for D in (2, 3, 6):
    a0, b0, u = rng.normal(size=(3, D)); u /= np.linalg.norm(u); e0 = .7; P = lambda v: v - (u @ v) * u; prev = None
    def ups(a, b, eta):
        t, Z = turn(a + b, u); return Z**-(D - 1.) * math.exp((D - 1) / 2 * (1 - eta) * a @ (u + t))
    for s in (.08, .04, .02):
        a, b, eta = s * s * a0, s * b0, s * s * e0
        even = sum(ups(a, q * b, eta) - ups(0 * a, q * b, eta) for q in (1, -1)); c4 = (D - 1) * (u @ a) * ((P(b) @ P(b)) / 12 - eta) + (D - 1) * (6 * D - 1) / 12 * (u @ b) * (P(a) @ P(b))
        odd = ups(a, b, eta) - ups(0 * a, b, eta) + (D - 1) / 2 * P(a) @ P(b)
        r = abs(even - 2 * c4) / s**6; print(f"D={D}, s={s}: even part minus formula over s^6 = {r:.3f}, leading odd term: difference over s^4 = {abs(odd) / s**4:.3f}"); prev = r

# 2. variance in two and three dimensions by simulation
for D, gn, h in ((2, 1., .1), (2, 1., .2), (3, .5, .2)):
    n = 200000; sg = math.sqrt(2 * gn / h); cD = D / (D - 1); x = rng.normal(size=(n, D)); u = rng.normal(size=(n, D)); u /= np.linalg.norm(u, axis=1)[:, None]; acc = np.zeros(n); m = 0; sD = math.sqrt(D); T = 40
    for t in range(round(T / h)):
        y = x + h / 2 * sD * u; u, _ = turn(cD * h / sD * (sg * rng.normal(size=(n, D)) - y), u); x = y + h / 2 * sD * u; u /= np.linalg.norm(u, axis=1)[:, None]
        if t * h > 8: acc += (x * x).sum(1) / D; m += 1
    v = acc / m; print(f"D={D}, gamma_n={gn}, h={h}: variance {v.mean():.4f} +- {v.std() / math.sqrt(n):.4f}, 1 + eta = {1 + cD * gn * h / 6:.4f}, difference over h^2 = {(v.mean() - 1 - cD * gn * h / 6) / h**2:.3f}")

# 3. partial refresh
def rnu(nu, D):
    f = lambda t, z: stats.norm.pdf(z) * stats.chi2.pdf(t, D - 1) * (1 + nu * z) / math.sqrt((1 + nu * z)**2 + nu**2 * t)
    return integrate.dblquad(f, -8, 8, lambda z: 0, lambda z: D + 12 * math.sqrt(2 * D) + 40, epsabs=1e-11, epsrel=1e-10)[0]
for D in (4, 10):
    for nu in (.1, .05): r = rnu(nu, D); print(f"D={D}, nu={nu}: (1 - r - (D-1) nu^2/2)/nu^4 = {(1 - r - (D - 1) * nu**2 / 2) / nu**4:.3f}")
z, t = rng.normal(size=10**6), rng.chisquare(7, size=10**6)
for D, nu in ((8, .3), (8, 1.5), (8, .05)):
    c = (1 + nu * z) / np.sqrt((1 + nu * z)**2 + nu**2 * t); assert np.all(np.abs(c - (1 - nu**2 * t / 2 + nu**3 * z * t)) <= 32 * nu**4 * (1 + z * z + t)**2)
D = 200000; zz, tt = rng.normal(size=10**6), rng.chisquare(D - 1, size=10**6); nu = math.sqrt(.8 / D); print("limit of the correlation:", ((1 + nu * zz) / np.sqrt((1 + nu * zz)**2 + nu**2 * tt)).mean(), (1.8)**-.5)

# 4. unequal noise with full refreshes
def CS(g, t):
    a = math.asin(g / 2); e = math.exp(-t * math.sin(a)) / math.cos(a); return e * math.cos(t * math.cos(a) - a), e * math.sin(t * math.cos(a))
def ups(g, th):
    C, S = CS(g, th); I = 2 * g * integrate.quad(lambda t: CS(g, t)[1]**2, 0, th)[0]; assert abs(1 - C * C - S * S - I) < 1e-10; return I / (1 - C * C)
for g in (.1, .5):
    th = (math.pi / 2 + math.asin(g / 2)) / math.sqrt(1 - g * g / 4); assert abs(CS(g, th)[0]) < 1e-12; print(f"gamma_n = {g}: refresh time {th:.4f}, Upsilon = {ups(g, th):.4f}")
for th in (1., 1.5707963, 2.): print(f"theta = {th:.3f}: Upsilon/gamma_n at gamma_n = 1e-4: {ups(1e-4, th) / 1e-4:.4f}, limit {(2 * th - math.sin(2 * th)) / (2 * math.sin(th)**2):.4f}")
# the ray tracer itself with D = 400, three groups of coordinates with shares 3, 1, 0 (one third each up to rounding)
D = 399; h = .05; g = .5; th = 1.5; K = round(th / h); C = np.repeat([2., 1., 0.], D // 3); sg = np.sqrt(2 * g / h * C); n = 400; sD = math.sqrt(D); x = rng.normal(size=(n, D)); acc = np.zeros(3); m = 0; cD = D / (D - 1)
for j in range(120):
    u = rng.normal(size=(n, D)); u /= np.linalg.norm(u, axis=1)[:, None]
    for _ in range(K):
        y = x + h / 2 * sD * u; u, _ = turn(cD * h / sD * (sg * rng.normal(size=(n, D)) - y), u); x = y + h / 2 * sD * u
    if j >= 20: acc += (x * x).mean(0).reshape(3, -1).mean(1); m += 1
U = ups(g, th); print("ray tracer with full refreshes, variances for shares 2, 1, 0:", acc / m, " prediction", [1 + (c - 1) * U for c in (2, 1, 0)], " standard error about", math.sqrt(2 / (n * m * D / 3)))
