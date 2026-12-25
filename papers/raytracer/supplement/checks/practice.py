"""Checks for the section on practice: noise in the coordinates of the scatter matrix, cost of a wide direction, regimes of the step, more friction for SGHMC."""
import math
import numpy as np

rng = np.random.default_rng(6)
# 1. logistic regression with a wrong model: noise at the mode and near it
N, D = 4000, 5; X = rng.normal(size=(N, D)) * np.array([1, .3, 2, 1, .5]); y = (rng.random(N) < .3 + .4 * (X[:, 0] > 0)).astype(float); th = np.zeros(D); grad = lambda t: X * (1 / (1 + np.exp(-X @ t)) - y)[:, None] + t / N
for _ in range(50): p = 1 / (1 + np.exp(-X @ th)); th -= np.linalg.solve((X * (p * (1 - p))[:, None]).T @ X + np.eye(D), grad(th).sum(0))
g = grad(th); J = g.T @ g; lam, Q = np.linalg.eigh(J); Jh = Q @ np.diag(lam**-.5) @ Q.T; a0 = g @ Jh; C = N**2 * np.cov(a0.T, bias=True); print("sum of the gradients at the mode:", np.abs(a0.sum(0)).max(), " covariance of N a_j minus N I, relative:", np.abs(C / N - np.eye(D)).max())
s1 = lambda a: math.sqrt(N**2 * a.var(0).sum() / D)
for _ in range(5):
    x = rng.normal(size=D) * 2; ax = grad(th + Jh @ x) @ Jh; l2 = ((ax - a0)**2).sum() / (x @ x); assert abs(s1(ax) - math.sqrt(N)) <= math.sqrt(N / D * l2 * (x @ x)) * (1 + 1e-9)
print("order of l^2 against D/N:", l2 / (D / N), " relative change of the level:", s1(ax) / math.sqrt(N) - 1)
# 2. price of a direction with variance lam: integral of the correlation
for ga, la in ((1., 3.), (.5, .4), (1., .1)):
    A = np.array([[0, 1], [-1 / la, -ga]]); print("time of a draw:", -2 * np.linalg.solve(A, np.array([1., 0.]))[0], "2 gamma lambda =", 2 * ga * la)
# 3. regimes of the step
def step(b, e, e0, om): return min(2 * b, math.sqrt(12 * e * b), 2 * math.sqrt(e0) / om)          # b = B/N
th0 = lambda g: (math.pi / 2 + math.asin(g / 2)) / math.sqrt(1 - g * g / 4)
for e, e0, om in ((.01, .01, 1.), (.01, .01, 3.), (.02, .01, 1.5)):
    assert 3 * e * om <= math.sqrt(e0); b1, b2 = 3 * e, e0 / (3 * e * om**2)
    for b in np.geomspace(1e-4, 1, 60):
        gn = step(b, e, e0, om) / (2 * b); pred = 1 if b <= b1 else math.sqrt(3 * e / b) if b <= b2 else math.sqrt(e0) / (om * b); assert abs(gn - pred) < 1e-12
e, e0, om = .01, .01, 5.; b0 = math.sqrt(e0) / om; print("no second regime:", [step(b, e, e0, om) for b in (.9 * b0, b0, 2 * b0)], 2 * math.sqrt(e0) / om)
for b in (.01, .03, .1, 1 / 3, 1.): gn = step(b, .01, .01, 1.) / (2 * b); print(f"B/N = {b:.3f}: gamma_n = {gn:.3f}, passes for a draw with partial refreshes = {1 / gn:.3f}, with full refreshes at theta_0 = {th0(gn) / (2 * gn):.3f}")
# 4. SGHMC with the friction k times the mean noise friction: skewness
n = 400000; h = .05; ga = 1.; be = .3; c = 6.
zz = np.linspace(-12, 12, 200001); ph = np.exp(-zz * zz / 2) / math.sqrt(2 * math.pi) * (zz[1] - zz[0]); base = (ph * np.exp(np.clip(be * zz, -c, c))).sum()
for k in (1, 2, 4):
    x = rng.normal(size=n); v = rng.normal(size=n); m3 = []; m1 = []
    for t in range(1200):
        x = x + h * v; Tb = np.exp(np.clip(be * x, -c, c)) / base; v = (1 - ga * h) * v - h * x + np.sqrt(2 * ga * h * (1 + (Tb - 1) / k)) * rng.normal(size=n)
        if t > 300 and t % 20 == 0: m3.append((x**3 - 3 * x).mean())
    m3 = np.array(m3); print(f"k={k}: E(x^3 - 3x) = {m3.mean():.4f} +- {math.sqrt(15 / n) / math.sqrt(len(m3) / 3):.4f}, leading order {4 / 3 * be / k:.4f}, with the next term {4 / 3 * be / k + .5 * (4 / 3 / k)**2 * be**3:.4f}")
