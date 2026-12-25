"""Bias of the steps with full refreshes and noise on a normal target with unequal curvatures, coefficient of h^2.
Deviations from the stationary law without refreshes, in units of h^2: p = w2 dE x^2, q = w dE xv, s = dE v^2 for each curvature. The turn keeps the mean of v^2,
which adds the friction r = -mean(w q) for all coordinates:  p' = 2 w q,  q' = w (s - p) - g q,  s' = -2 w q - 2 g s - 2 r.
A refresh sets q = 0 and s = (G - w2)/4. The change of the variance is -G/6 + p at the refreshes, plus the noise part gamma_n h/6."""
import math
import numpy as np
from scipy.linalg import expm


def change(w2, wt, g, th):
    n = len(w2); w = np.sqrt(w2); G = wt @ w2; I = np.eye(n); Z = np.zeros((n, n)); W = np.diag(w); R = 2 * np.outer(np.ones(n), wt * w)
    A = np.block([[Z, 2 * W, Z], [-W, -g * I, W], [Z, -2 * W + R, -2 * g * I]]); E = expm(A * th); s0 = (G - w2) / 4
    p = np.linalg.solve(I - E[:n, :n], E[:n, 2 * n:] @ s0); return -G / 6 + p


if __name__ == "__main__":
    src = open(__file__.replace("unequal_full", "unequal"), encoding="utf-8").read().split("w2 = [.5, 1, 2, 4]")[0]; ns = {}; exec(src, ns); fixed = ns["fixed"]
    w2 = np.array([.5, 1, 2, 4]); wt = np.full(4, .25)
    for g, th in ((.3, 1.8), (.6, 1.2), (.1, 1.6)):
        for K in (12, 24, 48):
            h = th / K; s = math.sqrt(2 * g / h); e, _ = fixed(w2, h, s, 0., K); print(g, th, K, "limiting recursion", np.round((e - 1 - s**2 * h * h / 12 + s**4 * h**4 / 720) / h**2, 4), "linear system", np.round(change(w2, wt, g, th), 4))
    rng = np.random.default_rng(3); worst = (0,)
    for trial in range(60000):
        n = rng.integers(2, 7); top = math.exp(rng.uniform(math.log(.05), math.log(400))); w2 = top * np.exp(-rng.exponential(2, size=n)); w2[0] = top; wt = rng.dirichlet(np.full(n, .5)); g = rng.uniform(.01, .638)
        th = (math.pi / 2 + math.asin(g / 2)) / math.sqrt(1 - g * g / 4) if trial % 2 else rng.uniform(.2, 4); c = change(w2, wt, g, th); r = np.abs(c).max() / (top / 4)
        if r > worst[0]: worst = (r, g, th, w2, wt, c, trial % 2)
    print("largest change over omega^2/4:", worst)
