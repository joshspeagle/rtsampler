"""Partial or full refreshes for the sampler with batches: cost of a direction with the variance lam, and the bias of the steps in the worst cases of a search.
Unit: passes, sigma_1^2 = N. A unit of time costs 1/(2 gamma_n) passes. Partial refreshes have the total friction 1. Full refreshes come after theta_0(gamma_n)."""
import importlib.util, math
import numpy as np
from scipy.optimize import brentq
spec = importlib.util.spec_from_file_location("uf", __file__.replace("full_or_partial", "unequal_full")); uf = importlib.util.module_from_spec(spec); spec.loader.exec_module(uf)
th0 = lambda g: (math.pi / 2 + math.asin(g / 2)) / math.sqrt(1 - g * g / 4)
def corr(lam, g, t):  # correlation of a damped oscillator with the curvature 1/lam
    b = np.sqrt(complex(1 / lam - g * g / 4)); return (np.exp(-g * t / 2) * (np.cos(b * t) + g / (2 * b) * np.sin(b * t))).real
def full(lam, g): t = th0(g); c = corr(lam, g, t); return t * (1 + c) / (1 - c) / (2 * g), t * (1 + c * c) / (1 - c * c) / (2 * g)
def partial(lam, g): return 2 * lam / (2 * g), (lam + 1) / (2 * g)
for g in (.01, .1, .3, .6):
    lam = brentq(lambda l: full(l, g)[0] - partial(l, g)[0], 1.01, 5); s = partial(1., g)[1] / max(full(1., g)); narrow = max(full(1 / w**2, g)[1] for w in np.linspace(1, 10, 20001))
    print(f"gamma_n {g}: at equal scales partial refreshes cost {s:.3f} times as much, x is cheaper with them from lam = {lam:.2f}, largest price of x^2 for curvatures 1 to 100: full {narrow * g:.3g}, partial {partial(1., g)[1] * g:.3g} (over 1/gamma_n)")
for om, wt, g in (([5, 3.8888, .05], [.756, 3e-5, .244], .02), ([10, 7.9137, .1], [.73632, 3e-5, .2636], .01)):
    om, wt = np.array(om, float), np.array(wt); wt /= wt.sum(); c = uf.change(om**2, wt, g, th0(g)); print("curvatures", om**2, "weights", wt, "gamma_n", g, ": change over omega^2 h^2/4 =", np.round(c / (om.max()**2 / 4), 2))
# large lam: price of x with full refreshes over lam/gamma_n; near a multiple of pi: price of x^2 times gamma_n^2
print("large lam, weak noise:", full(1e4, 1e-3)[0] * 1e-3 / 1e4, "4/pi =", 4 / math.pi)
for g in (.003, .01, .03): print("resonance, price of x^2 times gamma_n^2:", max(full(1 / w**2, g)[1] for w in np.linspace(1.9, 2.1, 20001)) * g * g)
# random time, uniform on (1/2, 3/2) theta_0: price of x^2 at equal scales over 1/gamma_n, and the same worst cases
from scipy.linalg import expm
def change_random(w2, wt, g, m=401):
    n = len(w2); w = np.sqrt(w2); G = wt @ w2; I = np.eye(n); Z = np.zeros((n, n)); W = np.diag(w); R = 2 * np.outer(np.ones(n), wt * w); A = np.block([[Z, 2 * W, Z], [-W, -g * I, W], [Z, -2 * W + R, -2 * g * I]])
    q = np.ones(m); q[1:-1:2] = 4; q[2:-1:2] = 2; q /= q.sum(); E = sum(a * expm(A * t) for a, t in zip(q, np.linspace(.5, 1.5, m) * th0(g))); return -G / 6 + np.linalg.solve(I - E[:n, :n], E[:n, 2 * n:] @ ((G - w2) / 4))
for g in (.001, .1, .3, .6): t = np.linspace(.5, 1.5, 4001) * th0(g); c = corr(1., g, t); a = np.mean(c**2); print(f"random time, gamma_n {g}: price of x^2 over 1/gamma_n {th0(g) / 2 * (1 + a) / (1 - a):.3f}, of x {th0(g) / 2 * (1 + c.mean()) / (1 - c.mean()):.3f}")
for om, wt, g in (([5, 3.8888, .05], [.756, 3e-5, .244], .02), ([10, 7.9137, .1], [.73632, 3e-5, .2636], .01)):
    om, wt = np.array(om, float), np.array(wt); wt /= wt.sum(); print("random time, change over omega^2 h^2/4 =", np.round(change_random(om**2, wt, g) / (om.max()**2 / 4), 3))
# every refresh time at equal scales: the larger one of the two costs is at least pi/4 over gamma_n, and C >= cos up to pi/2
t = np.linspace(1e-3, 30, 300001); q = t <= math.pi / 2
for g in (1e-6, .01, .1, .3, .638, 1., 1.5, 1.99, 3.):
    c = corr(1., g, t); cost = t / 2 * np.maximum((1 + c) / (1 - c), (1 + c * c) / (1 - c * c)); i = cost.argmin()
    print(f"gamma_n {g}: smallest larger cost over 1/gamma_n {cost[i]:.5f} at the refresh time {t[i]:.4f}"); assert cost[i] >= math.pi / 4 - 1e-9 and (c - np.cos(t))[q].min() > -1e-12
# averages over all positions of the trajectories for gamma_n -> 0: the two formulas against a simulation, and the minimum over the refresh times
rng = np.random.default_rng(5); time_x = lambda a: 4 / a; time_x2 = lambda a: a + (1 + a / np.tan(a))**2 / (2 * a)
for a in (1.2, math.pi / 2, 2., 2.6):
    n, m = 4000, 20000; x = rng.normal(size=m); s1 = np.zeros(m); s2 = np.zeros(m); s, co = math.sin(a), math.cos(a)
    for _ in range(n): v = rng.normal(size=m); s1 += x * s + v * (1 - co); s2 += x * x * (a / 2 + math.sin(2 * a) / 4) + v * v * (a / 2 - math.sin(2 * a) / 4) + x * v * s * s; x = x * co + v * s
    f1, f2 = s1.var() / (n * a), s2.var() / (2 * n * a); print(f"refresh time {a:.3f}: times {f1:.3f} and {f2:.3f}, formulas {time_x(a):.3f} and {time_x2(a):.3f}")
    assert abs(f1 / time_x(a) - 1) < 4 * math.sqrt(2 / m) and abs(f2 / time_x2(a) - 1) < 4 * math.sqrt(2 / m)
a = np.linspace(.3, 3.1, 100000); larger = np.maximum(time_x(a), time_x2(a)); print(f"all positions: smallest larger time {larger.min():.5f} at {a[larger.argmin()]:.4f}"); assert larger.min() >= 2
# first zero of the correlation in a direction with the variance lam
for lam in (.04, .5, 2., 5.):
    for g in (.05, .3, .8): z = math.sqrt(lam) * th0(math.sqrt(lam) * g); assert abs(corr(lam, g, z)) < 1e-12 and corr(lam, g, np.linspace(0, z * (1 - 1e-6), 20001)).min() > 0
print("first zeros in directions with other variances agree with sqrt(lam) theta_0(sqrt(lam) gamma_n)")
