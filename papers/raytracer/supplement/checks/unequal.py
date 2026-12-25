"""Second moments of the ray tracer on a normal target with unequal curvatures in the limit of high dimension.
Every group of coordinates with the curvature w2 has the second moments (xx, xv, vv). The turn acts on all coordinates with the same two numbers alpha and beta,
which depend on the means over the coordinates. We iterate the map to its fixed point and compare with the leading order."""
import math
import numpy as np


def fixed(w2, h, sigma, gr, K=None):
    """ends of the steps; gr: friction of partial refreshes, K: full refresh after K steps (gr = 0)"""
    w2 = np.asarray(w2, float); xx = 1 / w2; xv = 0 * w2; vv = 1 + 0 * w2; old = xx + 9
    for n in range(10**7):
        for _ in range(K or 1):
            X = xx + h * xv + h * h * vv / 4; a = xv + h * vv / 2                                       # midpoint: E y^2, E y v
            Gy = (w2**2 * X).mean(); r = -(w2 * a).mean(); S = math.sqrt(Gy + sigma**2); d = h * S; q = r / S
            Z = math.cosh(d) + q * math.sinh(d); al = 1 / Z; be = (math.sinh(d) + (math.cosh(d) - 1) * q) / (S * Z)
            b = al * a - be * w2 * X; vp = al * al * vv - 2 * al * be * w2 * a + be * be * (w2**2 * X + sigma**2)
            xx, xv, vv = X + h * b + h * h * vp / 4, b + h * vp / 2, vp
            if gr: rho2 = 1 / (1 + 2 * gr * h); xv, vv = math.sqrt(rho2) * xv, rho2 * vv + 1 - rho2
        if K: xv, vv = 0 * w2, 1 + 0 * w2
        if n % 50 == 0:
            if np.abs(xx - old).max() < 1e-15 * 50: break
            old = xx.copy()
    return w2 * xx, vv


def leading(w2, h, sigma, gr):
    w2 = np.asarray(w2, float); G = w2.mean(); gn = sigma**2 * h / 2; w = gn / (gn + gr) if gn + gr else 0
    return 1 + h * h * (G / 12 - w2 / 4 + w * (w2 - G) / 4) + sigma**2 * h * h / 12 - sigma**4 * h**4 / 720, 1 + w * h * h * (w2 - G) / 4


w2 = [.5, 1, 2, 4]
for gn, gr in ((1., 0.), (.5, .5), (.2, .8), (0., 1.)):
    for h in (.2, .1, .05, .025):
        s = math.sqrt(2 * gn / h); e, v = fixed(w2, h, s, gr); l, lv = leading(w2, h, s, gr)
        print(f"gamma_n={gn}, gamma_r={gr}, h={h}: variances x precision {np.round(e, 5)}, minus leading order over h^3 {np.round((e - l) / h**3, 3)}, velocities {np.round((v - lv) / h**3, 3)}")
for h, K in ((.2, 8), (.1, 15), (.05, 30)):
    e, v = fixed(w2, h, 0., 0., K); print(f"full refreshes, no noise, h={h}, K={K}:", np.round((e - leading(w2, h, 0., 1.)[0]) / h**4, 3), "times h^4")
# the ray tracer itself
rng = np.random.default_rng(5); D = 1000; h = .2; W = np.repeat(w2, D // 4); sD = math.sqrt(D); n = 48; T = 250.; cD = D / (D - 1)
for gn, gr in ((1., 0.), (.5, .5), (0., 1.)):
    s = math.sqrt(2 * gn / h); x = rng.normal(size=(n, D)) / np.sqrt(W); u = rng.normal(size=(n, D)); u /= np.linalg.norm(u, axis=1)[:, None]; acc = np.zeros((n, 4)); m = 0
    for t in range(round(T / h)):
        y = x + h / 2 * sD * u; w = cD * h / sD * (s * rng.normal(size=(n, D)) * (gn > 0) - W * y); d = np.linalg.norm(w, axis=1); e = w / d[:, None]; q = (u * e).sum(1); Z = np.cosh(d) + q * np.sinh(d)
        u = (u + (np.sinh(d) + (np.cosh(d) - 1) * q)[:, None] * e) / Z[:, None]; x = y + h / 2 * sD * u
        if gr: u = u + math.sqrt(2 * gr * h / D) * rng.normal(size=(n, D))
        u /= np.linalg.norm(u, axis=1)[:, None]
        if t * h > 15: acc += (W * x * x).reshape(n, 4, -1).mean(2); m += 1
    a = acc / m; se = a.std(0, ddof=1) / math.sqrt(n); lead = leading(w2, h, s, gr)[0]; lim = fixed(w2, h, s, gr)[0]
    print(f"simulation gamma_n={gn}, gamma_r={gr}: {np.round(a.mean(0), 4)} +- {np.round(se, 4)}; leading order {np.round(lead, 4)}, z = {np.round((a.mean(0) - lead) / se, 1)}; limit {np.round(lim, 4)}, z = {np.round((a.mean(0) - lim) / se, 1)}")
