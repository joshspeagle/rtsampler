"""Checks sections S10 and S11 of Online Appendix 1: density ratios, martingale, cost and its approach."""

import itertools
from fractions import Fraction as F
from math import exp, sqrt, tanh

import numpy as np

rng = np.random.default_rng(11)
count = 0


def ok(name: str, cond: bool) -> None:
    """Stops unless `cond` holds."""
    global count
    assert cond, name
    count += 1
    print("ok", name)


# ---------------------------------------------------------------- S10: an adaptive method in one dimension
nod, wei = np.polynomial.hermite_e.hermegauss(60)
wei = wei / wei.sum()
H, sig, tau, wv = 1.7, 0.8, 1.3, 0.9  # Sigma_1 = sig^2, w = wv
u = wv / H
s2 = u * sig**2 * u
dl = sig**2 * u / H
t = 0.21
size2 = lambda a: np.where(a > 0.3, 1.0, 3.0)  # the second batch depends on the first answer
m, z1, z2 = np.meshgrid(tau * nod, nod, nod, indexing="ij")
W = wei[:, None, None] * wei[None, :, None] * wei[None, None, :]


def run(mean, e1, e2):
    a1 = -H * (0.4 - mean) + sig * e1  # one estimate at 0.4
    b2 = size2(a1)
    a2 = -H * (np.tanh(a1) - mean) + sig * e2 / np.sqrt(b2)
    return a1, a2, b2


a1, a2, b2 = run(m, z1, z2)
prior = np.exp(-t * m * dl / tau**2 - t**2 * dl**2 / (2 * tau**2))
ratio = lambda t_: np.exp(t_ * sig * u * z1 - t_**2 * s2 / 2 + t_ * np.sqrt(b2) * sig * u * z2 - t_**2 * b2 * s2 / 2)
L = prior * ratio(t)
info = dl**2 / tau**2 + s2 * (1 + b2)
gap1 = abs((W * L).sum() - 1)
gap2 = abs((W * L**2).sum() / (W * np.exp(t**2 * info)).sum() - 1)
est = 0.3 * a1 + 0.2 * a2 * b2  # some estimate
gap3 = abs((W * (est - wv * (m + t * dl)) * L).sum() - (W * (est - wv * m)).sum())
print("   gaps", gap1, gap2, gap3)
ok("density ratio has mean one, exact second moment, moved law", gap1 < 1e-6 and gap2 < 2e-3 and gap3 < 3e-3)
left = ((W * (est - wv * m) ** 2).sum()) * (dl**2 / tau**2 + s2 * (W * (1 + b2)).sum())
ok("sigma_u^4 <= MSE (|delta|^2/tau^2 + sigma_u^2 E n)", s2**2 <= left)
for n in range(1, 9):
    mse = sum(((max(e) + min(e)) / 2) ** 2 for e in itertools.product((-1, 1), repeat=n)) / 2**n
    assert mse == 2.0 ** (1 - n)
    assert (mse < 1 / n) == (n >= 3)
ok("errors with two values: mean squared error 2^(1-n)", True)

# ---------------------------------------------------------------- S11: numbers
q = F(19, 16) * F(4, 10) + F(16, 100)
Gp1 = F(361, 256) / (1 - q / 4)
ok("(1 - q/4)^2 >= 0.707 and 3/16 tau (1 + G+) <= 0.361 under the rule", (1 - q / 4) ** 2 >= F(707, 1000) and F(3, 16) * F(1146, 1000) * Gp1 <= F(361, 1000))
q = F(19, 16) * F(8, 15) + F(2, 1000)
Gp1 = F(361, 256) / (1 - q / 4)
ok("the same factor for the automatic step", F(3, 16) * F(1146, 1000) * Gp1 <= F(361, 1000))

# ---------------------------------------------------------------- S11: exact recursion for all batches
B = 4


def cut(mat):
    val, vec = np.linalg.eigh(mat)
    return (vec * np.minimum(val, 1.5)) @ vec.T


def model(H, eps, h, gam):
    D = H.shape[0]
    c = exp(-gam * h)
    I, O = np.eye(D), np.zeros((D, D))
    steps = []
    for i in itertools.product(range(len(eps)), repeat=B):
        e = eps[list(i)]
        xs = []
        for part in (e[: B // 2], e[B // 2 :]):
            dev = part - part.mean(0)
            xs.append(cut(2 * h**2 / (B * (B - 2)) * dev.T @ dev))
        K = I - (xs[0] + xs[1]) / 4 - (xs[0] - xs[1]) @ (xs[0] - xs[1]) / 32
        steps.append((K, e.mean(0)))
    # state (x, v) with m = 0:  y = x + h v/2, w = K v - h H y + h n, x' = y + h w/2, v' = c w + sigma xi
    half = np.block([[I, h / 2 * I], [O, I]])
    maps = []
    for K, n in steps:
        kick = np.block([[I, O], [-h * H, K]])
        drift = np.block([[I, h / 2 * I], [O, c * I]])
        maps.append((drift @ kick @ half, np.concatenate([h**2 / 2 * n, c * h * n])))
    return c, steps, maps


def cost_exact(H, eps, h, gam, w):
    D = H.shape[0]
    c, steps, maps = model(H, eps, h, gam)
    p = 1 / len(maps)
    sg2 = 1 - c**2
    ref = np.zeros((2 * D, 2 * D))
    ref[D:, D:] = sg2 * np.eye(D)
    n2 = 4 * D * D
    lin = sum(np.kron(M, M) for M, _ in maps) * p
    con = sum(np.outer(f, f) for _, f in maps) * p + ref
    Gam = np.linalg.solve(np.eye(n2) - lin, con.reshape(-1)).reshape(2 * D, 2 * D)
    u = np.linalg.solve(H, w)
    A = sum(K for K, _ in steps) * p
    es = u / h
    bs = (es + A @ es - h / 2 * w) / (1 + c)
    as_ = 2 / h * (es - c * bs)
    Z = h**2 / B * eps.T @ eps / len(eps)
    first = sum((K @ es - A @ es) @ Gam[D:, D:] @ (K @ es - A @ es) for K, _ in steps) * p
    a = first + es @ Z @ es + sg2 * bs @ bs
    # augmented recursion for the exact mean square of S_K = sum_{k=1}^K w.x_k from the start (0, xi)
    big = []
    for M, f in maps:
        T = np.zeros((2 * D + 1, 2 * D + 1))
        T[: 2 * D, : 2 * D] = M
        T[2 * D, : 2 * D] = w @ M[:D]
        T[2 * D, 2 * D] = 1
        big.append((T, np.concatenate([f, [w @ f[:D]]])))
    return a, Gam, big, ref, c, Z, u


def run_sum(big, ref, D, ks):
    n = 2 * D + 1
    first = np.zeros(n)
    sec = np.zeros((n, n))
    sec[D : 2 * D, D : 2 * D] = np.eye(D)
    R = np.zeros((n, n))
    R[: 2 * D, : 2 * D] = ref
    p = 1 / len(big)
    Ts = np.array([T for T, _ in big])
    fs = np.array([f for _, f in big])
    out = {}
    lin = np.einsum("bij,bkl->ikjl", Ts, Ts) * p
    con = np.einsum("bi,bj->ij", fs, fs) * p + R
    cross = np.einsum("bij,bk->ikj", Ts, fs) * p
    for k in range(1, max(ks) + 1):
        cr = cross @ first
        sec = np.einsum("ikjl,jl->ik", lin, sec) + cr + cr.T + con
        first = Ts.mean(0) @ first + fs.mean(0)
        if k in ks:
            out[k] = sec[2 * D, 2 * D]
    return out


# (i): convergence of the mean square and the band under the rule
low, high, worst = 9.0, 0.0, 0.0
for trial in range(12):
    rot = np.linalg.qr(rng.normal(size=(2, 2)))[0]
    Hm = rot @ np.diag([1.0, rng.uniform(0.2, 1)]) @ rot.T
    eps = rng.normal(size=(3, 2))
    eps -= eps.mean(0)
    h = rng.uniform(0.15, 0.4)
    # scale the errors so that no eigenvalue is cut and the mean of the largest eigenvalue is at most 0.4
    lam = []
    for i in itertools.product(range(3), repeat=B):
        e = eps[list(i)]
        xs = [2 * h**2 / (B * (B - 2)) * (p_ - p_.mean(0)).T @ (p_ - p_.mean(0)) for p_ in (e[:2], e[2:])]
        lam.append((np.linalg.eigvalsh((xs[0] + xs[1]) / 2)[-1], max(np.linalg.eigvalsh(x)[-1] for x in xs)))
    lam = np.array(lam)
    eps *= sqrt(min(0.4 / lam[:, 0].mean(), 1.5 / lam[:, 1].max()) * rng.uniform(0.5, 1))
    gam = 10 ** rng.uniform(-1, 0.7)
    w = rng.normal(size=2)
    a, Gam, big, ref, c, Z, uu = cost_exact(Hm, eps, h, gam, w)
    S1 = eps.T @ eps / len(eps)
    var = w @ uu
    cw = uu @ S1 @ uu / var
    rw = 4 * B / h**2 * tanh(gam * h / 2) * uu @ uu / var
    cost = B * a / var
    low = min(low, cost / (cw + 0.707 * rw))
    high = max(high, cost / (1.361 * cw + rw))
    res = run_sum(big, ref, 2, {20000, 40000})
    # E S_K^2 = K a + O(1), so the difference quotient gives the limit
    worst = max(worst, abs((res[40000] - res[20000]) / 20000 / a - 1))
print("   cost / lower bound >=", low, " cost / upper bound <=", high, " limit error", worst)
ok("cost lies in the band under the rule", low >= 1 and high <= 1)
ok("limit of the mean square of the sum", worst < 1e-6)

# (ii): the approach to the limit scales like (N/K)^(1/2) or better, uniformly in N
base = rng.normal(size=(3, 2))
base -= base.mean(0)
base /= sqrt((base**2).sum(1).max())
for N in (100, 400, 1600):
    Hn = N * np.array([[1.0, 0.2], [0.2, 0.5]])
    a, Gam, big, ref, c, Z, uu = cost_exact(Hn, N * base, 1.0 / N, 0.7, np.array([1.0, -0.4]))
    ks = {N, 4 * N, 16 * N}
    res = run_sum(big, ref, 2, ks)
    dev = [abs(sqrt(res[k]) / sqrt(k * a) - 1) * sqrt(k / N) for k in sorted(ks)]
    print(f"   N = {N}: scaled deviations", [round(x, 3) for x in dev])
    ok(f"scaled deviation is bounded for N = {N}", max(dev) < 3)
print(count, "checks passed")
