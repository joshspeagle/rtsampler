"""Checks for the section on starts outside equilibrium: map of the distances, sign for the two versions, far starts, warm starts with refreshes."""
import math
import numpy as np

rng = np.random.default_rng(11)
D = 200000
sD = math.sqrt(D)


def half_turn(R2, q, c):
    """turn for the score -y on N(0, I): R2 = |y|^2, q = y.u, vector w = -c y; returns y.u' and log Z"""
    r = np.sqrt(R2); om = np.where(r > 0, q / np.where(r > 0, r, 1), 1.0); d = c * r
    Z = np.cosh(d) - om * np.sinh(d)
    return r * (om * np.cosh(d) - np.sinh(d)) / Z, np.log(Z)


def trajectory(X2, q, h, vers):
    """X2 = |x|^2, q = x.u; vers is an array of strings 'A'/'B' per step (common to all particles)"""
    c = D / (D - 1) * h / sD; W = np.zeros_like(X2)
    for ver in vers:
        old = X2
        if ver == 'A':
            y2 = X2 + h * sD * q + h * h * D / 4; p = q + h * sD / 2; p, lz = half_turn(y2, p, c)
            X2 = y2 + h * sD * p + h * h * D / 4; q = p + h * sD / 2; W = W + (X2 - old) / 2 + (D - 1) * lz
        else:
            p, l1 = half_turn(X2, q, c / 2); X2 = X2 + 2 * h * sD * p + h * h * D; p = p + h * sD
            q, l2 = half_turn(X2, p, c / 2); W = W + (X2 - old) / 2 + (D - 1) * (l1 + l2)
    return X2, q, W


def shell(r2, th, n=20000):
    m, q, dt = r2, 0.0, th / n
    f = lambda m, q: (2 * q * m, 1 - m)
    for _ in range(n):
        a = f(m, q); b = f(m + dt / 2 * a[0], q + dt / 2 * a[1]); c = f(m + dt / 2 * b[0], q + dt / 2 * b[1]); d = f(m + dt * c[0], q + dt * c[1])
        m += dt / 6 * (a[0] + 2 * b[0] + 2 * c[0] + d[0]); q += dt / 6 * (a[1] + 2 * b[1] + 2 * c[1] + d[1])
    return m, q


th = math.pi / 2
r2, out = 0.0, []
for _ in range(8):
    m, q = shell(r2, th); r2 = m + q * q; out.append(math.sqrt(r2))
print("distances from the mode:", " ".join(f"{x:.3f}" for x in out), " cos(sqrt2 theta) =", round(math.cos(math.sqrt(2) * th), 3))
assert [round(x, 3) for x in out] == [1.571, .823, 1.117, .935, 1.041, .976, 1.015, .991]

# signs of the energy error for p = 1, 0, 1/2, 1/3
K = 200; h = th / K; n = 400
for r in (0.5, 0.823, th, 2.5):
    m, q = shell(r * r, th); line = []
    for p in (1.0, 0.0, 0.5, 1 / 3):
        vals = []
        for rep in range(1 if p in (0., 1.) else 60):
            vers = np.where(rng.random(K) < p, 'A', 'B'); u1 = rng.normal(size=n)
            X2 = np.full(n, r * r * D); q0 = r * sD * u1 / np.sqrt(u1**2 + rng.chisquare(D - 1, size=n))
            Xe, qe, W = trajectory(X2, q0, h, vers); vals.append(W.mean() / (D * h * h)); sd = W.std() / (D * h * h)
        lim = (3 * p - 1) / 24 * (r * r - m); line.append(f"p={p:.2f}: {np.mean(vals):+.4f} ({lim:+.4f})")
        assert abs(np.mean(vals) - lim) < 0.012 + 4 * np.std(vals) / math.sqrt(len(vals))
    print(f"r = {r:.3f}, r^2 - m = {r * r - m:+.4f}:  " + "  ".join(line))

# far starts on N(0, I) in D = 5: acceptance tends to 1 - p
D = 5; sD = math.sqrt(D); h = 0.3; K = 5; p = 0.4; n = 4000
for X in (1e1, 1e2, 1e3):
    acc = []
    for rep in range(200):
        vers = np.where(rng.random(K) < p, 'A', 'B'); u1 = rng.normal(size=n // 20); chi = rng.chisquare(D - 1, size=n // 20)
        with np.errstate(over='ignore'):
            Xe, qe, W = trajectory(np.full(n // 20, X * X), X * u1 / np.sqrt(u1**2 + chi), h, vers)
        acc.append(np.minimum(1, np.exp(-W)).mean())
    print(f"far start |x| = {X:.0f}, p = {p}: acceptance {np.mean(acc):.3f} +- {np.std(acc) / math.sqrt(200):.3f} (limit {1 - p})")
assert abs(np.mean(acc) - (1 - p)) < 4 * np.std(acc) / math.sqrt(200) + .01

# the two lower bounds for far starts, with z = K M h^2: E min{1, exp(-z D/4) (2/(1 + alpha))^(D - 1)} >= 1 - (z D/(D - 1))^((D - 1)/2)
rows = []
for d in (2, 3, 10, 100, 1000):
    g = (np.arange(200000) + .5) / 200000 * math.pi; lw = (d - 2) * np.log(np.sin(g)); w = np.exp(lw - lw.max()); w /= w.sum()
    for z in (.01, .1, .4, .9, 2.):
        first = (w * np.exp(np.minimum(0, -z * d / 4 - (d - 1) * np.log((1 + np.cos(g)) / 2)))).sum()
        second = 1 - (z * d / (d - 1))**((d - 1) / 2); rows.append((first - second, first - math.exp(-z * d / 4)))
        assert first >= second - 1e-6 and first >= math.exp(-z * d / 4) - 1e-6
print("lower bounds for far starts in 25 cases: smallest first - second %.1e, smallest first - exp(-z D/4) %.1e" % tuple(np.min(rows, axis=0)))

# refreshes inside a tested trajectory: invariance of N(0, I) for order R S R S R (palindrome), D = 3, large step
D = 3; sD = math.sqrt(D); h = 0.9; nu = 0.7; n = 400000
x = rng.normal(size=(n, D)); u = rng.normal(size=(n, D)); u /= np.linalg.norm(u, axis=1)[:, None]
def turnv(w, u):
    d = np.linalg.norm(w, axis=1); e = w / np.maximum(d, 1e-300)[:, None]; q = (u * e).sum(1); Z = np.cosh(d) + q * np.sinh(d)
    return (u + ((np.sinh(d) + (np.cosh(d) - 1) * q)[:, None]) * e) / Z[:, None], np.log(Z)
def refresh(u):
    v = u + nu * rng.normal(size=u.shape); return v / np.linalg.norm(v, axis=1)[:, None]
def step(x, u):
    y = x + h / 2 * sD * u; u2, lz = turnv(-D / (D - 1) * h / sD * y, u); x2 = y + h / 2 * sD * u2
    return x2, u2, ((x2**2).sum(1) - (x**2).sum(1)) / 2 + (D - 1) * lz
rej = []
for it in range(6):
    a, b = x, refresh(u); W = 0
    for k in range(2):
        a, b, w = step(a, b); W = W + w; b = refresh(b)
    ok = rng.random(n) < np.exp(-np.maximum(W, 0)); rej.append(1 - ok.mean())
    x = np.where(ok[:, None], a, x); u = np.where(ok[:, None], b, -u)
r2 = (x**2).sum(1); print(f"refreshes with one test: rejection {np.mean(rej):.4f}, E|x|^2 = {r2.mean():.4f} +- {r2.std() / math.sqrt(n):.4f} (3), E|x|^4 = {(r2**2).mean():.4f} +- {(r2**2).std() / math.sqrt(n):.4f} (15)")
assert abs(r2.mean() - 3) < 4 * r2.std() / math.sqrt(n) and abs((r2**2).mean() - 15) < 4 * (r2**2).std() / math.sqrt(n)
