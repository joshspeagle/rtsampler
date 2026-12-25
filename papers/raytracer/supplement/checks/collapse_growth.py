"""Growth rate of a small displacement from the set C in one direction without noise, on N(0, I): linearized chain without refreshes.

For each dimension, number k of noisy directions and noise friction the script prints the mean growth rate of log |(X, U)| per unit of time with its standard error.
"""
import math
import sys
import numpy as np

rng = np.random.default_rng(21); h = 0.02; n = 1000; T = 600.; m = round(T / h)
print("D k gamma_n rate standard_error")
for D in (10, 20):
    r = h * math.sqrt(D) / 2; cc = D / (D - 1) * h / math.sqrt(D)
    for k in (2, 3, 4, 6):
        for gn in (0.05, 0.1, 0.5, 1.0, 2.0):
            sg = math.sqrt(2 * gn / h * D / k); x = rng.normal(size=(n, k)) * math.sqrt((D - 1) / (k - 1)); u = rng.normal(size=(n, k)); u /= np.sqrt((u * u).sum(1))[:, None]
            X = rng.normal(size=n); U = rng.normal(size=n) / math.sqrt(D); log = np.zeros(n)
            for t in range(m):
                y = x + r * u; w = cc * (sg * rng.normal(size=(n, k)) - y); d = np.sqrt((w * w).sum(1)); q = (u * w).sum(1) / d; ch, sh = np.cosh(d), np.sinh(d); Z = ch + q * sh; f = (sh + (ch - 1) * q) / d
                u = (u + f[:, None] * w) / Z[:, None]; X = X + r * U; U = (U - f * cc * X) / Z; X = X + r * U; x = y + r * u
                if t % 50 == 49:
                    s = np.sqrt(X * X / D + U * U); X /= s; U /= s
                    if t * h > 0.1 * T: log += np.log(s)
                    u /= np.sqrt((u * u).sum(1))[:, None]
            rate = log / (0.9 * T); print(D, k, gn, f"{rate.mean():+.5f} {rate.std() / math.sqrt(n):.5f}", flush=True)
