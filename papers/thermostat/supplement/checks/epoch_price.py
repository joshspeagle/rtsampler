"""Checks the section on the cost of shuffled and symmetric epochs in Online Appendix 2.

1. Finite steps: exact covariance matrices of the chain with shuffled and with symmetric epochs of 400 batches, compared with the limits h -> 0
   (eq:h-excess) and with the leading terms T^3/(24 g) and (1 + g^2) T^5/(45 g). The precision is one. For symmetric epochs the
   last columns are the average over all steps of a double epoch and its leading term T^4/30.
2. The cost: the smallest number of passes per draw over all frictions and durations with a relative excess of at most eps in every direction,
   compared with the leading terms 2 k^(2/3)/(24 eps)^(1/3) and 2 (min(k^3 + k^2, k^5)/(45 eps))^(1/5).
3. The numbers that the section quotes, up to rounding.
One thread, less than a minute."""
import numpy as np

X, W = np.polynomial.legendre.leggauss(12)


def flow(g, t):
    """First row (rho, q) of exp(t J) for arrays g != 2 and t."""
    d = np.sqrt((g * g / 4 - 1).astype(complex))
    a, b = np.exp((-g / 2 + d) * t), np.exp((-g / 2 - d) * t)
    q = (a - b) / (2 * d)
    return ((a + b) / 2 + g / 2 * q).real, q.real


def shuffled(g, T):
    c, s = flow(g, T)
    w = 1 - c + g * T - g * s - g * g * (1 - c)  # int_0^T (T - t) rho(t) dt, from rho'' + g rho' + rho = 0
    return T / (2 * g) * (1 - 2 * w / T**2)


def symmetric(g, T, cells=10):
    """Excess at the ends of the double epochs, from the stationary covariance matrix of the pairs (position, velocity)."""
    r = np.concatenate([[0.0], 2.0 ** np.arange(-cells + 1, 1)])  # cells that are finer near the turning point
    lo, hi = r[:-1], r[1:]
    x = (lo[:, None] + (hi - lo)[:, None] * (X + 1) / 2).ravel()
    w = ((hi - lo)[:, None] * W / 2).ravel()
    m = np.zeros(g.shape + (2,))
    q = np.zeros(g.shape + (2, 2))
    for xi, wi in zip(x, w):
        c1, s1 = flow(g, T * (2 - xi))
        c0, s0 = flow(g, T * xi)
        v = np.stack([s1 + s0, c1 - g * s1 + c0 - g * s0], -1)
        m += wi * T[..., None] * v
        q += wi * T[..., None, None] * v[..., :, None] * v[..., None, :]
    Q = T[..., None, None] * q - m[..., :, None] * m[..., None, :]
    c, s = flow(g, 2 * T)
    A = np.stack([np.stack([c, s], -1), np.stack([-s, c - g * s], -1)], -2)
    K = np.einsum("...ij,...kl->...ikjl", A, A).reshape(g.shape + (4, 4))
    return np.linalg.solve(np.eye(4) - K, Q.reshape(g.shape + (4, 1)))[..., 0, 0]


def finite(g, T, m, kind):
    """Excess for steps of the size T/m; one observation per batch, N = m, so that the factor N/(N - 1) is m/(m - 1)."""
    h = T / m
    c = np.exp(-g * h)
    M = np.array([[1 - h * h / 2, h - h**3 / 4], [-c * h, c * (1 - h * h / 2)]])
    w = np.array([h * h / 2, c * h])
    powers = [np.eye(2)]
    for _ in range(2 * m):
        powers.append(M @ powers[-1])
    R = np.array([p @ w for p in powers[:-1]])  # response after 0, 1, ... steps
    if kind != "shuffled":
        r = R[m:2 * m] + R[m - 1::-1]
        E = powers[2 * m]
    else:
        r = R[m - 1::-1]
        E = powers[m]
    q = m / (m - 1)
    Q = q * (m * r.T @ r - np.outer(r.sum(0), r.sum(0)))
    P = np.linalg.solve(np.eye(4) - np.kron(E, E), Q.ravel()).reshape(2, 2)
    if kind == "symmetric":
        return P[0, 0]
    if kind == "all steps":
        tot = 0.0
        for k in range(2 * m):  # after k steps of the double epoch; error j acts in the steps j and 2 m - 1 - j
            rk = np.zeros((m, 2))
            a = min(k, m)
            rk[:a] = R[k - 1 - np.arange(a)]
            j = np.arange(2 * m - k, m)  # errors that have already acted twice
            if k > m:
                rk[j] += R[k - 2 * m + j]
            s = q * (m * (rk[:, 0] ** 2).sum() - rk[:, 0].sum() ** 2)
            tot += (powers[k] @ P @ powers[k].T)[0, 0] + s
        return tot / (2 * m)
    # average over the steps of an epoch
    tot = 0.0
    for k in range(m):  # after k steps of the epoch; the first k errors have the covariance q (m I - 1 1^T)
        rk = R[k - 1::-1] if k else R[:0]
        a = (powers[k] @ P @ powers[k].T)[0, 0]
        s = q * (m * (rk[:, 0] ** 2).sum() - rk[:, 0].sum() ** 2) if k else 0.0
        tot += a + s
    return tot / m


def best(f, k, eps, gs, Ts, rounds=4):
    """Grid search with refinement around the best point."""
    lams = np.geomspace(1 / k, 1, 5) if k > 1 else np.array([1.0])
    for _ in range(rounds):
        G, TT = np.meshgrid(gs, Ts, indexing="ij")
        ok = np.ones(G.shape, bool)
        for lam in lams:
            ok &= f(G / np.sqrt(lam), TT * np.sqrt(lam)) <= eps
        p = np.maximum(2 * G * k, G * k + 1 / G) / TT
        p[~ok] = np.inf
        i, j = np.unravel_index(np.argmin(p), p.shape)
        out = p[i, j], gs[i], Ts[j]
        gs = np.geomspace(gs[max(i - 1, 0)], gs[min(i + 1, len(gs) - 1)], 24)
        Ts = np.geomspace(Ts[max(j - 1, 0)], Ts[min(j + 1, len(Ts) - 1)], 24)
    return out


count, cost = 0, {}


def ok(name, cond):
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


print("1. excess with 400 batches, limit h -> 0, leading term")
for g, T in ((1.0, 0.5), (0.5, 3.0), (3.0, 5.0)):
    print(f"shuffled  g={g} T={T}: {finite(g, T, 400, 'shuffled'):.4e} {shuffled(np.array([g]), np.array([T]))[0]:.4e} {T**3/(24*g):.4e}")
for g, T in ((1.0, 0.1), (1.0, 0.5), (3.0, 0.1), (0.05, np.pi)):
    e = symmetric(np.array([g]), np.array([T]), 24)[0]
    print(f"symmetric g={g} T={T:.4g}: {finite(g, T, 400, 'symmetric'):.4e} {e:.4e} {(1+g*g)*T**5/(45*g):.4e} | all steps "
          f"{finite(g, T, 400, 'all steps'):.4e} {T**4/30:.4e}")
print("2. kappa, eps | shuffled: passes, ratio to the leading term, g sqrt(kappa), T | symmetric: the same")
for k in (1.0, 3.0, 10.0, 100.0):
    for eps in (5e-2, 1e-3):
        gs = np.unique(np.concatenate([np.geomspace(0.2, 5, 25) / np.sqrt(k), np.geomspace(0.02, 200, 30)])) * 1.000123
        l1 = 2 * k ** (2 / 3) / (24 * eps) ** (1 / 3)
        l2 = 2 * (min(k**3 + k**2, k**5) / (45 * eps)) ** 0.2
        cost[k, eps] = (l1, l2)
        a = best(shuffled, k, eps, gs, np.geomspace(0.02, 60, 70))
        b = best(symmetric, k, eps, gs, np.geomspace(0.05, 100, 60))
        print(f"{k:5g} {eps:6g} | {a[0]:8.3f} {a[0]/l1:6.3f} {a[1]*k**.5:7.2f} {a[2]:6.3f} | {b[0]:8.3f} {b[0]/l2:6.3f} {b[1]*k**.5:7.2f} {b[2]:7.3f}", flush=True)
        cost[k, eps] += (a[0], b[0], a[1] * k**.5, b[1] * k**.5)
        ok(f"bounds of the proposition for kappa = {k:g} and eps = {eps:g}", (1 - 12 * eps ** (1 / 3)) * l1 <= a[0] <= l1 * (1 + 1e-3))

print("3. the numbers of the text")
near = lambda x, text: abs(x - float(text)) <= 0.5001 * 10.0 ** -len(text.partition(".")[2])
one, pi = np.array([1.0]), np.array([np.pi])
for g, T in ((1.0, 0.5), (0.5, 3.0), (3.0, 5.0)):
    e, m = shuffled(np.array([g]), np.array([T]))[0], T**3 / (24 * g)
    ok(f"400 batches are close to the limit, g = {g}, T = {T}", abs(finite(g, T, 400, "shuffled") / e - 1) < 0.005)
    ok("bounds for the excess of shuffled epochs", (1 - g * T / 5 - T**2 / 30) * m <= e <= m)
for g, T in ((1.0, 0.1), (1.0, 0.5), (3.0, 0.1), (0.05, np.pi)):
    e, m = symmetric(np.array([g]), np.array([T]), 24)[0], (1 + g * g) * T**5 / (45 * g)
    ok(f"400 pairs of batches are close to the limit, g = {g}, T = {T:.4g}", abs(finite(g, T, 400, "symmetric") / e - 1) < 0.005)
    ok("bound for the excess of symmetric epochs", abs(e - m) <= 4 * T * (1 + g * g) ** 0.5 * m)
ok("T = 1/2: 0.0014 at the ends and 0.0020 on average", near(symmetric(one, one / 2, 24)[0], "0.0014") and near(finite(1.0, 0.5, 400, "all steps"), "0.0020"))
ok("T = pi: 0.026 at the ends, 136 from the leading term, 30 on average", near(symmetric(one / 20, pi, 24)[0], "0.026")
   and near((1 + 0.05**2) * np.pi**5 / (45 * 0.05), "136") and near(finite(0.05, np.pi, 400, "all steps"), "30"))
two = symmetric(0.09 / np.sqrt(np.array([1.0, 0.01])), np.pi * np.sqrt(np.array([1.0, 0.01])), 24)
ok("eigenvalues 1 and 1/100 alone, T = pi and g = 0.09: excess below 0.05 and 6.4 passes", bool(np.all(two < 0.05)) and near(max(2 * 0.09 * 100, 0.09 * 100 + 1 / 0.09) / np.pi, "6.4"))
ok("another eigenvalue in the middle breaks this design", symmetric(0.09 / np.sqrt(np.array([0.3])), np.pi * np.sqrt(np.array([0.3])), 24)[0] > 0.05)
for k, texts in ((1.0, ("1.88", None, "1.73", None)), (10.0, ("8.74", "6.90", "8.55", "6.86")), (100.0, ("40.5", "27.0", "40.3", "26.6"))):
    ok(f"passes for kappa = {k:g}", all(s is None or near(x, s) for x, s in zip(cost[k, 0.05], texts)))
ok("the best friction is kappa^(-1/2) for shuffled epochs and, for kappa >= 3, for symmetric epochs",
   all(abs(c[4] - 1) < 0.02 and (k < 3 or abs(c[5] - 1) < 0.02) for (k, _), c in cost.items()))
print(count, "checks passed")
