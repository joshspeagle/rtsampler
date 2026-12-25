"""Checks for the section on the cost: SGHMC at the lower bound, other error distributions, finite data."""
import math
import numpy as np
from scipy import integrate, stats

rng = np.random.default_rng(4)
# 1. SGHMC with gamma = gamma_n, exact second moments of the average over M steps
def sghmc(h, g, sig, M):
    A = np.array([[1, h, 0], [-h, 1 - g * h - h * h, 0], [1, h, 1]]); b = np.array([0, h * sig, 0]); S = np.diag([1., 1., 0.])     # state (x, p, sum of x after the drift)
    for _ in range(M): S = A @ S @ A.T + np.outer(b, b)
    return S[2, 2] / M**2
B = 10; s1 = 100.
for h in (.1, .5):
    sig2 = s1 / B; gn = sig2 * h / 2
    for g in (gn, 2 * gn):
        if h * h + 2 * g * h < 4: print(f"h={h}, gamma/gamma_n={g / gn}: n Var / sigma_1^2 after M = 100, 1000, 10000 steps:", [round(M * B * sghmc(h, g, math.sqrt(sig2), M) / s1, 4) for M in (100, 1000, 10000)])
# 2. information for other laws with variance one: logistic, Student, mixture
for name, d in (("normal", stats.norm()), ("logistic", stats.logistic(scale=math.sqrt(3) / math.pi)), ("Student 5", stats.t(5, scale=math.sqrt(3 / 5))), ("Laplace-like generalized normal 1.5", stats.gennorm(1.5, scale=math.sqrt(math.gamma(1 / 1.5) / math.gamma(3 / 1.5))))):
    t = 1e-3; f = lambda z: (d.pdf(z - t) - d.pdf(z))**2 / d.pdf(z); I = integrate.quad(f, -25, 25, limit=800, points=[0, t])[0] / t**2; print(f"{name}: variance {d.var():.4f}, 1/I = {1 / I:.4f}"); assert 1 / I <= d.var() * (1 + 1e-4)
# 3. finite data, D = 1: a method that reads n of N data once has the mean squared error of its best estimate; the bound on n is sharp
N, lam, s0, k = 1000, 2., 1.5, 3
H = lam + N / s0**2
best = lambda n: (1 / (lam + n / s0**2)) - 1 / H        # E (T - posterior mean)^2 of the posterior mean from n data
need = next(n for n in range(N + 1) if best(n) <= 1 / (k * H)); print("smallest number of data:", need, " bound:", (k * N - lam * s0**2) / (k + 1)); assert 0 <= need - (k * N - lam * s0**2) / (k + 1) < 1
# sum of the scores at zero gives H thetahat
D = 4; a = rng.normal(size=(30, D)); th = rng.normal(size=D); y = a @ th + s0 * rng.normal(size=30); HH = lam * np.eye(D) + a.T @ a / s0**2; print("one pass:", np.allclose(np.linalg.solve(HH, (y[:, None] * a).sum(0) / s0**2), np.linalg.lstsq(np.vstack([a / s0, math.sqrt(lam) * np.eye(D)]), np.concatenate([y / s0, np.zeros(D)]), rcond=None)[0]))
