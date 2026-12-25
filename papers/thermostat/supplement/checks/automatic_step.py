"""Checks the numbers of section S8 of Online Appendix 1 (automatic step) with exact fractions."""

from fractions import Fraction as F
from math import comb, exp, pi, sqrt, tanh

import numpy as np

count = 0


def ok(name: str, cond: bool) -> None:
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


# part (i): the numbers for Appendix A of the paper
w8 = F(3, 16)  # omega / 8 with omega = 3/2
zbar, g, t = F(4, 3) * F(2, 5), F(1, 2), F(3, 100)
q = (1 + w8) * zbar + g
s = 1 - q / 4
ok("q = 17/15 and 1 - q/4 = 43/60", q == F(17, 15) and s == F(43, 60))
Gp, Gm = (1 + w8) ** 2 / s - 1, 1 - (1 - w8) ** 2
ok("1 - omega G_+/8", 1 - w8 * Gp == F(19, 16) - F(1083, 4096) / s)
first, second = (1 + t) / (1 - w8 * Gp), 1 + F(4, 3) * F(41, 100) / (4 * s**2)
ok("second value = 1 + 0.41/(3 (43/60)^2)", second == 1 + F(41, 100) / (3 * F(43, 60) ** 2))
ok(f"first value {float(first):.5f} <= 1.259", first <= F(1259, 1000))
ok(f"second value {float(second):.5f} <= 1.2661", second <= F(12661, 10000))
tau = F(12661, 10000)
ok("tau = 1.2661 <= 1.267 satisfies both conditions", max(first, second) <= tau <= F(1267, 1000))
ok("tau / (1 - q/4) <= 1.767", tau / s <= F(1767, 1000))
ok("(1 + omega G_-/8)^{-1} = 4096/4357 >= 0.94", 1 / (1 + w8 * Gm) == F(4096, 4357) and F(4096, 4357) >= F(94, 100))
ok("tau' >= 0.716", min(s, F(94, 100)) >= F(716, 1000))
print("   largest share t for this tau:", float(tau * (1 - w8 * Gp) - 1))

# part (ii): the power iteration
ok("0.32^11 <= 3.7e-6", F(32, 100) ** 11 <= F(37, 10**7))
ok("0.32^22 <= 1/3", F(32, 100) ** 22 <= F(1, 3))
ok("4e-6 sqrt(D) < 0.01 for D = 6e6", 4e-6 * sqrt(6e6) < 0.01)

# parts (iii) and (iv)
u = F(1, 4)
for chi in (F(11, 10), F(3), F(9)):
    beta = chi - 1 + u / 3
    ok(f"exponent for chi = {chi}", u**2 / (2 * beta) == 1 / (32 * chi - F(88, 3)) and 32 * chi - F(88, 3) < 32 * chi - 29)
ok("0.4 = 3/4 of 4/3 0.4 and the same for 0.41", F(3, 4) * F(4, 3) == 1)
ok("Chebyshev: 1/(25/16 - 1)^2 <= 4", 1 / (F(25, 16) - 1) ** 2 <= 4)
ok("excess 27/32 at h_max", F(3, 2) * (F(25, 16) - 1) == F(27, 32))
ok("Markov: 64/27 0.41 <= 1", F(64, 27) * F(41, 100) <= 1)
for eps in (F(1, 1000), F(1, 10), F(1, 1)):
    ok(f"(1 - eps)^R is the better bound for chi = 1/eps, eps = {eps}", 1 / (32 / eps - 29) <= eps)

# the inequality for the exponential function
y = np.linspace(-30, 2.999, 100001)
for y0 in (0.0, 0.3, 1.0, 2.0, 2.99):
    z = y[y <= y0]
    ok(f"exponential, y0 = {y0}", bool(np.all(np.exp(z) <= (1 + z + z**2 / (2 * (1 - y0 / 3))) * (1 + 1e-12) + 1e-12)))
# lower tail of an average, exactly, for a number with two values
for p, R in ((0.1, 40), (0.02, 400), (0.5, 60)):
    chi = 1 / p  # Y = 1 with probability p, else 0
    lim = 0.75 * p * R
    tail = sum(comb(R, k) * p**k * (1 - p) ** (R - k) for k in range(R + 1) if k <= lim + 1e-12)
    ok(f"lower tail p = {p}: {tail:.4f} <= {exp(-R / (32 * chi - 29)):.4f}", tail <= exp(-R / (32 * chi - 29)))
# power iteration and random start
rng = np.random.default_rng(1)
for D in (3, 50):
    lam = rng.normal(size=D)
    L = np.abs(lam).max()
    i = int(np.argmax(np.abs(lam)))
    v = rng.normal(size=(20000, D))
    v /= np.linalg.norm(v, axis=1, keepdims=True)
    al = v[:, i] ** 2
    est = np.sqrt(((v * lam**11) ** 2).sum(1) / ((v * lam**10) ** 2).sum(1))
    ok(f"power iteration, D = {D}", bool(np.all(al ** (1 / 22) * L <= est * (1 + 1e-12)) and np.all(est <= L * (1 + 1e-12))))
    for tt in (1e-4, 1e-2, 0.3):
        ok(f"random start D = {D}, t = {tt}: {np.mean(al < tt):.4f} <= {min(1, sqrt(tt * D)):.4f}", np.mean(al < tt) <= sqrt(tt * D))
ok("2/(pi (1 - 1/3)) < 1", 2 / (pi * (1 - 1 / 3)) < 1)


# the theorem on a posterior with rare large errors, in one dimension with H = 1 and batches of four observations
def one_dimension(p: float, size: float, gamma: float) -> dict:
    """The step h_+ and the exact stationary variance at h_+ for errors 1, -1 and, with probability p, size or -size."""
    val = np.array([1.0, -1.0, size, -size])
    pr = np.array([(1 - p) / 2, (1 - p) / 2, p / 2, p / 2])
    a, b = np.meshgrid(val, val, indexing="ij")
    w = np.outer(pr, pr).ravel()
    lam, mean = ((a - b) ** 2 / 8).ravel(), ((a + b) / 2).ravel()  # one half: its eigenvalue at h = 1 and its mean error
    one, two = np.meshgrid(np.arange(16), np.arange(16), indexing="ij")
    W = np.outer(w, w).ravel()
    l1, l2 = lam[one.ravel()], lam[two.ravel()]
    noise = (mean[one.ravel()] + mean[two.ravel()]) / 2

    def safe(h: float) -> bool:
        x, cap = h**2 * lam, np.minimum(h**2 * lam, 1.5)
        return h**2 * (W @ ((l1 + l2) / 2)) <= 4 / 3 * 0.4 and w @ (x - cap) <= 0.03 * (w @ cap) + 4 / 3 * 0.41 * tanh(gamma * h / 2)

    lo, hi = 1e-6, 100.0
    for _ in range(80):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if safe(mid) else (lo, mid)
    h = min(lo, sqrt(0.5))
    c1, c2 = np.minimum(h**2 * l1, 1.5), np.minimum(h**2 * l2, 1.5)
    K = 1 - (c1 + c2) / 4 - (c1 - c2) ** 2 / 32
    c = exp(-gamma * h)
    # second moments of (x, v) after one step as a linear map plus noise
    A = np.zeros((3, 3))
    n = np.zeros(3)
    for k, z, wt in zip(K, noise, W):
        # y = x + h v/2, v+ = K v - h y + h z, x' = y + h v+/2, v' = c v+ + ...
        vp = np.array([-h, k - h**2 / 2])
        xp = np.array([1.0, h / 2]) + h / 2 * vp
        ze = np.array([h**2 / 2 * z, c * h * z])
        M = np.array([xp, c * vp])
        A += wt * np.array([[M[0, 0] ** 2, 2 * M[0, 0] * M[0, 1], M[0, 1] ** 2],
                            [M[0, 0] * M[1, 0], M[0, 0] * M[1, 1] + M[0, 1] * M[1, 0], M[0, 1] * M[1, 1]],
                            [M[1, 0] ** 2, 2 * M[1, 0] * M[1, 1], M[1, 1] ** 2]])
        n += wt * np.array([ze[0] ** 2, ze[0] * ze[1], ze[1] ** 2])
    n[2] += 1 - c**2
    var = np.linalg.solve(np.eye(3) - A, n)
    excess = W @ ((np.maximum(h**2 * l1 - 1.5, 0) + np.maximum(h**2 * l2 - 1.5, 0)) / 2)
    return dict(h_plus=lo, h=h, position=var[0], velocity=var[2], excess_over_rule=excess / (0.41 * tanh(gamma * h / 2)))


for p, size, gamma in ((0.01, 10.0, 0.7), (1e-3, 100.0, 1e-3), (1e-4, 300.0, 1e-4), (0.05, 5.0, 1e-5)):
    r = one_dimension(p, size, gamma)
    ok(f"rare errors p = {p}, size = {size}, gamma = {gamma}: h_+ = {r['h_plus']:.4f}, variance {r['position']:.4f}, velocity {r['velocity']:.4f}, "
       f"mean excess {r['excess_over_rule']:.1f} times the limit of the rule", 0.716 <= r["position"] <= 1.267 and 0.716 <= r["velocity"] <= 1.767)
print(count, "checks passed")
