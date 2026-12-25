"""Checks for the section on tests with batches: constants, pair bounds, sequential rules, two-valued terms."""
import math
import numpy as np
from scipy import integrate, optimize, stats

rng = np.random.default_rng(8); Ph = stats.norm.cdf
pen = lambda w, s: Ph((-w - s * s / 2) / s) + np.exp(-w) * Ph((w - s * s / 2) / s)            # E min{1, exp(-w - Y)}, Y ~ N(s^2/2, s^2)
w, s = rng.normal(size=10**6) * 5, np.exp(rng.normal(size=10**6) * 1.2)
f, g = pen(w, s), np.exp(-w) * pen(-w, s); assert np.allclose(f, g, rtol=1e-9, atol=1e-13)
assert np.all(f + g <= (1 + np.exp(-w)) * 2 * Ph(-s / 2) * (1 + 1e-12) + 1e-15)
r = optimize.minimize_scalar(lambda s: -2 * s * s * Ph(-s / 2), bounds=(1, 4), method="bounded", options=dict(xatol=1e-10)); print(f"max 2 s^2 Phi(-s/2) = {-r.fun:.6f} at {r.x:.4f}, 4/max = {-4 / r.fun:.5f}; 8/e = {8 / math.e:.4f}, e/2 = {math.e / 2:.4f}")
t = np.linspace(0, 12, 1200001); q = 1 - (2 + 4 * t * t) * Ph(-t); print("min of 1 - (2+4t^2) Phi(-t) for t >= 0.1:", q[t >= .1].min(), "at", t[t >= .1][q[t >= .1].argmin()]); assert q.min() >= 0
# Taylor polynomial of degree seven is an upper bound for Phi(-t) on [0, 3/2] (the error term is alternating)
p = .5 - (t - t**3 / 6 + t**5 / 40 - t**7 / 336) / math.sqrt(2 * math.pi); m = t <= 1.5; assert np.all(p[m] >= Ph(-t[m]) - 1e-15); assert np.all((2 + 4 * t[m]**2) * p[m] <= 1 + 1e-12)

# sequential rule: penalty test in J stages. U uniform; accept after stage j if U < mean of the first j test probabilities (weights 1/J)
def rule(wv, tt, J, n, rg):
    y = wv + tt * rg.normal(size=(n, J)); m = np.cumsum(y, 1) / np.arange(1, J + 1); ss = tt / np.sqrt(np.arange(1, J + 1)); a = np.cumsum(np.minimum(1, np.exp(np.clip(-m - ss**2 / 2, None, 0))), 1) / J
    U = rg.random(n)[:, None]; acc = U < a; hit = acc.any(1); return hit, np.where(hit, acc.argmax(1) + 1, J)
def fn(wv, tt, J):                                                                               # exact probability of acceptance, simulated number of terms
    fe = np.mean([pen(wv, tt / math.sqrt(j)) for j in range(1, J + 1)]); h, k = rule(wv, tt, J, 200000, np.random.default_rng(1)); assert abs(h.mean() - fe) < 5 * math.sqrt(.25 / 200000); return fe, k.mean()
worst = [0, 1e9, -1e9]
for J in (2, 5, 20):
    for tt in (.3, 1., 3., 10.):
        for wv in (.01, .5, 2.):
            f1, n1 = fn(wv, tt, J); f2, n2 = fn(-wv, tt, J); mm = math.exp(-wv); a = (f1 + mm * f2) / (1 + mm); b = (n1 + mm * n2) / (1 + mm)
            worst[0] = max(worst[0], tt**2 * a / (4 * b)); worst[1] = min(worst[1], b * (1 - a) / (tt**2 * a / 50))
            for c in (.05, .25, .8, 1.5, 4, 30):
                worst[2] = max(worst[2], f1 * math.log(c) - (c - 1) * f2 - (2 * wv)**2 / (2 * tt**2) * n1, (1 - f1) * math.log(c) - (c - 1) * (1 - f2) - (2 * wv)**2 / (2 * tt**2) * n1)
print("sequential rules: largest t^2 a / (4 b) =", worst[0], ", smallest b (1-a) / (t^2 a / 50) =", worst[1], ", largest violation of the information bound =", worst[2]); assert worst[0] <= 1 and worst[1] >= 1 and worst[2] <= 1e-3
print("constant:", (6 - 2 * math.log(4) - 24 * .08) / 64, ">= 0.02")
# two values: number of terms until both have been seen
k = 1 + rng.geometric(.5, size=10**6); print("mean number of terms until both values are seen:", k.mean())
# one-dimensional check of the floor kappa = 1: penalty random walk on N(0, I) (cost per effective draw over D sigma_1^2)
D, s1 = 20, 1.; best = 1e9
for B in (5, 20, 60, 200):
    for dl in (.5, 1., 2., 3., 5.):
        n = 4000; x = rng.normal(size=(n, D)); X = [x[:, 0].copy()]; T = 600
        for _ in range(T):
            d = dl / math.sqrt(D) * rng.normal(size=(n, D)); y = x + d; sd = s1 * np.sqrt((d * d).sum(1) / B); lam = ((y * y).sum(1) - (x * x).sum(1)) / 2 + sd * rng.normal(size=n); ok = rng.random(n) < np.exp(np.minimum(0, -lam - sd**2 / 2)); x = np.where(ok[:, None], y, x); X.append(x[:, 0].copy())
        v = np.array(X[1:]).mean(0); at = T * (v * v).mean(); best = min(best, at * B / (D * s1))
print("penalty random walk, D = 20: smallest cost of a draw over D sigma_1^2 =", round(best, 3), "(bound 1)")
