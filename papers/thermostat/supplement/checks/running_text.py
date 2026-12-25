"""Checks the calculations in the running text of the paper that have no formal proof.

Each block names the section of the paper. The measured numbers of the paper come from its own scripts and are not tested here."""

from math import comb, exp, sqrt, tanh

import numpy as np

rng = np.random.default_rng(8)
count = 0


def ok(name: str, cond: bool) -> None:
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


def plain(h: float, gam: float, alpha: float) -> np.ndarray:
    """Stationary covariance matrix of (x, v) for the target N(0, 1), the step (3) and independent errors with the variance alpha."""
    c = exp(-gam * h)
    M = np.array([[1 - h * h / 2, h - h**3 / 4], [-c * h, c * (1 - h * h / 2)]])
    w = np.array([h * h / 2, c * h])
    Q = alpha * np.outer(w, w) + np.diag([0, 1 - c * c])
    return np.linalg.solve(np.eye(4) - np.kron(M, M), Q.ravel()).reshape(2, 2)


# Section 2.1: without a friction for the noise the temperature is about 1 + z / (2 gam h), for the velocity and for the position
gam = 0.7
far = 0.0
for h in (0.02, 0.01):
    for extra in (0.2, 1.0):  # z / (2 gam h)
        z = 2 * gam * h * extra
        S, S0 = plain(h, gam, z / h**2), plain(h, gam, 0.0)
        far = max(far, *(abs((S - S0)[i, i] / extra - 1) for i in (0, 1)))
ok("Section 2.1: 1 + z / (2 gam h)", far < 0.03)

# Section 2.2: S = (1 - t) I + t Sigma / s2 has the trace D, and the variances are 2 and 0 if the batches supply all of the heat
ok("Section 2.2: variances of the example", np.allclose([0.5 + 0.5 * 2, 0.5], [1.5, 0.5]) and np.allclose(np.diag([2.0, 0.0]).trace(), 2))

# Section 2.3: standard error of the mean of 1000 readings, in units of the largest temperature. Given the direction the reading is
# T times a squared normal variable, so its variance is 3 E T^2 - (E T)^2.
T = rng.random((2000, 6))
p = rng.dirichlet(np.ones(6), 2000)
var = 3 * (p * T**2).sum(1) - (p * T).sum(1) ** 2
ok("Section 2.3: variance of a reading is at most twice the square of the largest temperature", bool(np.all(var <= 2 * T.max(1) ** 2)))
ok("Section 2.3: 4.5 percent", 0.0445 < sqrt(2 / 1000) <= 0.045)

# Section 3.1: mean squares after a kick for z = 0.4
ok("Section 3.1: 1.04 and 1.40", abs((1 - 0.2) ** 2 + 0.4 - 1.04) < 1e-12 and abs(1 + 0.4 - 1.40) < 1e-12)

# Section 3.2: heat of the fluctuations relative to z^2 / 4 if the noise has the same size in all directions
ok("Section 3.2: factor 67", round((1000 + 1) / (16 - 1)) == 67)

# Section 3.3: time of an effective draw of the position and of its square along a direction with the standard deviation one
ok("Section 3.3: times 1.4, 2.1 and 2", round(2 * 0.7, 1) == 1.4 and round(0.7 + 1 / 0.7, 1) == 2.1 and 1 + 1 / 1 == 2 * 1)

# Section 5.1: standard deviations within nine percent, and noise of the size z in D >> B directions
ok("Section 5.1: nine percent", 0.91 < sqrt(0.841) and sqrt(1.146) < 1.09)
B, z = 16, 1.0
ratio = []
for D in (400, 4000):
    g = rng.standard_normal((40, 2, B // 2, D)) * sqrt(z * B)  # errors of single estimates at h = 1, so that Z = z I
    g = (g - g.mean(2, keepdims=True)).reshape(40, B, D)
    ratio.append(np.linalg.eigvalsh(g @ g.transpose(0, 2, 1) / (B * (B - 2)))[:, -1].mean() / (z * D / B))
print("   mean of the largest eigenvalue divided by tr Z / B, for D = 400 and 4000:", [round(r, 2) for r in ratio])
ok("Section 5.1: the largest eigenvalue is of the order of tr Z / B", all(1 <= r <= 2 for r in ratio))

# Section 5.2: 16 percent, and the start of the power iteration for six million parameters
ok("Section 5.2: 16 percent", 0.84 < sqrt(0.716) and sqrt(1.267) < 1.16)
ok("Section 5.2: less than one percent", 4e-6 * sqrt(6e6) < 0.01)

# Section 5.4: 20 successes in 1000 trials and B = 16. A half of 8 trials with k successes has the estimate h^2 X with X = 2 N^2 k (8 - k) / 8 / (B (B - 2)).
# With exact averages the third condition limits the step, and the cap acts on a half if h^2 X > 3/2.
N, B, q = 1000, 16, 0.02
X = np.array([2 * N**2 * k * (8 - k) / 8 / (B * (B - 2)) for k in range(9)])
prob = np.array([comb(8, k) * q**k * (1 - q) ** (8 - k) for k in range(9)])
lo, hi = 1e-4, 1.0
for _ in range(100):  # the steps that satisfy the condition form an interval
    mid = (lo + hi) / 2
    lo, hi = (mid, hi) if prob @ np.maximum(mid**2 * X - 1.5, 0) <= 0.41 * tanh(gam * mid / 2) else (lo, mid)
ok("Section 5.4: the third condition gives the automatic step 0.0111", abs(lo - 0.0111) < 5e-5 and lo**2 * (prob @ X) <= 0.4 and lo**2 * (1 + N * q) <= 0.16)
first = sqrt(1.5 / X[1:8].min())
print(f"   the cap acts on every half with a success from {first:.5f} on, which is {first / lo:.3f} times the automatic step")
ok("Section 5.4: 1.25 times the automatic step", X[1:8].min() == 2 * N**2 * (7 / 8) / (B * (B - 2)) and round(first / lo, 2) == 1.25)

# Section 6.1: cost of the refresh in passes for H = l I with l >= 1 and Sigma_1 = N H, divided by (B / N)^(1/2). The second condition of the rule
# limits the mean of the largest eigenvalue, so h^2 N l / B = 0.4 / ratio. The ratio of this mean to the noise in one direction is one if the
# noise acts in a single direction, and it increases with the number D of directions that receive the same noise.
def refresh(BN: float, l: float, ratio: float) -> float:
    h = sqrt(0.4 * BN / (l * ratio))
    return 4 * BN / h**2 * tanh(gam * h / 2) / l / sqrt(BN)


worst = max(refresh(BN, l, 1.0) for BN in (1e-5, 1e-3, 1e-2, 0.1) for l in (1.0, 3.0, 100.0))
print(f"   noise in one direction: at most {worst:.3f} (B/N)^(1/2) passes")
ok("Section 6.1: at most 2.3 (B/N)^(1/2) passes with noise in a single direction", 2.1 < worst <= 2.3)
row = []
for D, n in ((1, 40000), (2, 40000), (10, 20000), (100, 1500)):  # normal errors with the covariance matrix B I, so that Z = I at h = 1
    g = rng.standard_normal((n, 2, B // 2, D)) * sqrt(B)
    g = (g - g.mean(2, keepdims=True)).reshape(n, B, D)
    row.append((np.linalg.norm(g, 2, axis=(1, 2)) ** 2).mean() / (B * (B - 2)))
cost = [refresh(1e-4, 1.0, r) for r in row]
print("   D = 1, 2, 10, 100: mean largest eigenvalue", [round(float(r), 2) for r in row], " refresh", [round(float(c), 2) for c in cost])
ok("Section 6.1: noise in many directions, mean of the largest eigenvalue", all(abs(r / s - 1) < 0.02 for r, s in zip(row, (1.0, 1.34, 2.80, 12.5))))
ok("Section 6.1: the refresh costs more with noise in many directions", cost[0] < 2.3 < cost[1] < cost[2] < cost[3])

# Section 6.2: the batches supply the friction G = h N l_min / (2 B) for the widest direction. An effective draw of the square takes the time
# G / l + 1 / G and one of the position 2 G / l. The two times are equal at the condition number N / (4 B) times v = h^2 N l_max / B.
N, lmax = 1e5, 3.0
for v in (0.04, 0.1, 0.4):
    kap = N / (4 * B) * v
    lmin, h = lmax / kap, sqrt(v * B / (N * lmax))
    G = h * N * lmin / (2 * B)
    ok(f"Section 6.2: limit of the condition number for v = {v}", abs(G**2 / lmin - 1) < 1e-12 and abs((G / lmin + 1 / G) / (2 * G / lmin) - 1) < 1e-12)
ok("Section 6.2: N / (40 B) for v = 0.1", abs(N / (4 * B) * 0.1 - N / (40 * B)) < 1e-9)

# Section 7.1: 200 epochs that are as long as the smallest standard deviation s, along the widest direction with the standard deviation S = 53^(1/2) s.
# With the friction 1 / S an effective draw takes the time 2 S^2 / S = 2 S.
s, S = 1.0, sqrt(53.0)
print(f"   200 epochs contain {200 * s / (2 * (1 / S) * S**2):.1f} effective draws")
ok("Section 7.1: about 14 effective draws", round(200 * s / (2 * (1 / S) * S**2)) == 14)
print(count, "checks passed")
