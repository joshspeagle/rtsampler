"""Collapse of the full chain on N(0, I) with noise along the first k directions, from starts in equilibrium (text after `thm:f-collapse`).

The step is `alg:raytracer` with exact turns. The errors have the variance sigma^2 D/k in the first k coordinates and vanish in the others, so that
gamma_n = sigma^2 h/2 as in Section 6 of the paper. Prints the median and the 95% quantile over the chains of (|v_perp|^2 + |x_perp|^2)/D.
"""

import math
import time

import numpy as np


def turn(u, w):
  """Turns the unit vectors u (chains, D) by the vectors w: the solution of du/ds = (I - u u^T) w at s = 1."""
  length = np.sqrt((w * w).sum(1))
  along = (u * w).sum(1) / length
  c, s = np.cosh(length), np.sinh(length)
  new = (u + ((s + (c - 1) * along) / length)[:, None] * w) / (c + along * s)[:, None]
  return new / np.linalg.norm(new, axis=1)[:, None]


def run(dim, k, gamma, h, duration, chains=200, seed=20261223):
  rng = np.random.default_rng([seed, dim, k, round(1000 * gamma)])
  x = rng.normal(size=(chains, dim))
  u = rng.normal(size=(chains, dim))
  u /= np.linalg.norm(u, axis=1)[:, None]
  sigma = math.sqrt(2 * gamma / h * dim / k)
  scale = dim / (dim - 1) * h / math.sqrt(dim)
  drift = 0.5 * h * math.sqrt(dim)
  for _ in range(round(duration / h)):
    y = x + drift * u
    w = -y
    w[:, :k] += sigma * rng.normal(size=(chains, k))
    u = turn(u, scale * w)
    x = y + drift * u
  left = (u[:, k:] ** 2).sum(1) + (x[:, k:] ** 2).sum(1) / dim
  return np.median(left), np.quantile(left, 0.95)


if __name__ == '__main__':
  start = time.time()
  worst = 0.0
  for dim, k in ((10, 4), (10, 6), (20, 4), (20, 6)):
    for gamma, h, duration in ((0.05, 0.1, 2400), (0.2, 0.1, 800), (1.0, 0.05, 300), (2.0, 0.05, 200)):
      median, high = run(dim, k, gamma, h, duration)
      worst = max(worst, median)
      print(f'D = {dim}, k = {k}, gamma_n = {gamma}, h = {h}, time {duration}: median {median:.1e}, 95% quantile {high:.1e}   [{time.time() - start:.0f} s]', flush=True)
  print(f'largest median: {worst:.1e}')
