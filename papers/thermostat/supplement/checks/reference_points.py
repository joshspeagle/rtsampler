"""Checks for the section on reference points in a linear regression (Online Appendix 2)."""
import itertools

import numpy as np

rng = np.random.default_rng(20261223)
count = 0


def ok(name, cond):
    global count
    assert cond, name
    count += 1
    print("ok", name)


D, N, B = 3, 5, 2
A = rng.normal(size=(N, D))
P = np.diag([0.5, 0.0, 1.0])
Hd = A.T @ A
H = P + Hd
Hi = np.linalg.inv(H)
lev = np.einsum("ij,jk,ik->i", A, Hi, A)
Deff = lev.sum()
ok("leverages", (lev >= 0).all() and (lev <= 1).all() and Deff <= min(N, D) and abs(Deff - np.trace(Hi @ Hd)) < 1e-12)

m = np.zeros(D)
x0 = 0.3 * rng.normal(size=D)
d = A @ (m - x0)
t02 = max(d**2 / lev)
ok("distance in the norm of H bounds t0", t02 <= x0 @ H @ x0 + 1e-12)
p = lev / Deff
Fi = np.array([np.outer(a, a) / q - Hd for a, q in zip(A, p)])
oi = np.array([di * a / q for a, q, di in zip(A, p, d)]) - (d[:, None] * A).sum(0)
ok("mean zero", np.abs(np.einsum("i,ijk", p, Fi)).max() < 1e-12 and np.abs(p @ oi).max() < 1e-12)

h2 = 0.8 / np.linalg.eigvalsh(H)[-1]
h = np.sqrt(h2)
g = h2 * np.linalg.eigvalsh(H)[-1]
V = np.linalg.inv(np.eye(D) - h2 / 4 * H)
S = Hi @ V
cov1 = np.einsum("i,ijk,kl,ilm->jm", p, Fi, S, Fi) + np.einsum("i,ij,ik->jk", p, oi, oi)
formula = np.einsum("i,ij,ik->jk", (np.einsum("ij,jk,ik->i", A, S, A) + d**2) / p, A, A) - Hd @ S @ Hd - np.outer(d @ A, d @ A)
ok("covariance of the estimate", np.abs(cov1 - formula).max() < 1e-10)
rho = (1 / (1 - g / 4) + t02) * Deff
ok("bound for the covariance", np.linalg.eigvalsh(rho * Hd - cov1)[0] > -1e-10)

# exact recursion for the second moments, by enumeration of all batches
delta = 0.7
Sr = delta * h2 / B * H
batches = list(itertools.product(range(N), repeat=B))
pb = np.array([np.prod(p[list(b)]) for b in batches])
F = np.array([Fi[list(b)].mean(0) for b in batches])
o = np.array([oi[list(b)].mean(0) for b in batches])
Z = h2 * (np.einsum("i,ijk,kl,ilm->jm", pb, F, S, F) + np.einsum("i,ij,ik->jk", pb, o, o)) + Sr
ok("second moments of a batch mean", np.abs(Z - Sr - h2 / B * cov1).max() < 1e-12)
Ph = np.linalg.inv(np.eye(D) + Z / 4)
I = np.eye(D)


def step(Fb, ob):
    """Matrix M and vector q of one step (x', v') = M (x, v) + q, without the refresh vector."""
    vx = -h * Ph @ (H + Fb)
    vv = Ph @ (I - Z / 4) + h / 2 * vx
    M = np.block([[I + h / 2 * vx, h / 2 * I + h / 2 * vv], [vx, vv]])
    q = -h * np.concatenate([h / 2 * Ph @ ob, Ph @ ob])
    return M, q


Ms, qs = zip(*(step(Fb, ob) for Fb, ob in zip(F, o)))
Ms, qs = np.array(Ms), np.array(qs)
R = np.vstack([h / 2 * Ph, Ph])
noise = R @ Sr @ R.T
Mbar = np.einsum("i,ijk", pb, Ms)


def push(C, mu):
    """Second moment and mean after one step."""
    C2 = np.einsum("i,ijk,kl,iml->jm", pb, Ms, C, Ms) + noise + np.einsum("i,ij,ik->jk", pb, qs, qs)
    cr = np.einsum("i,ijk,k,il->jl", pb, Ms, mu, qs)
    return C2 + cr + cr.T, Mbar @ mu + pb @ qs


C0 = np.block([[Hi, 0 * I], [0 * I, V]])
C1, mu1 = push(C0, np.zeros(2 * D))
ok("stationary second moments", np.abs(C1 - C0).max() < 1e-12 and np.abs(mu1).max() < 1e-13)
C, mu = np.outer(np.ones(2 * D), np.ones(2 * D)) * 4, np.ones(2 * D) * 2
for _ in range(4000):
    C, mu = push(C, mu)
ok("convergence", np.abs(C - C0).max() < 1e-9 and np.abs(mu).max() < 1e-9)

# variance of the average of the positions from the stationary state
w = np.array([1.0, -0.5, 0.2])
W = np.concatenate([w, np.zeros(D)])
K = 20000
acc, cur = W @ C0 @ W, C0 @ W
tot = K * acc
for k in range(1, K):
    cur = Mbar @ cur
    tot += 2 * (K - k) * W @ cur
    if np.abs(cur).max() < 1e-18:
        break
e = Hi @ w / h
ok("variance of an average", abs(tot / K - e @ Z @ e) < 5e-3 * (e @ Z @ e))
cost = B * e @ Z @ e / (w @ Hi @ w)
cd = w @ Hi @ Hd @ Hi @ w / (w @ Hi @ w)
print("   cost", cost, "bound", rho * cd + delta, "D_eff", Deff)
ok("bound for the cost", cost <= rho * cd + delta + 1e-12 and 0 <= cd <= 1)

# from another start the second moment of the sum of the positions differs from K times the limit by a bounded number
Me = np.zeros((len(pb), 2 * D + 1, 2 * D + 1))
Me[:, :-1, :-1], Me[:, -1, :-1], Me[:, -1, -1] = Ms, np.einsum("i,kij->kj", W, Ms), 1
qe, Re = np.hstack([qs, (qs @ W)[:, None]]), np.vstack([R, W @ R])
ne = Re @ Sr @ Re.T + np.einsum("i,ij,ik->jk", pb, qe, qe)
mu = np.append(2 * np.ones(2 * D), 0)
C = np.outer(mu, mu)
ex = {}
for k in range(1, 6001):
    cr = np.einsum("i,ijk,k,il->jl", pb, Me, mu, qe)
    C = np.einsum("i,ijk,kl,iml->jm", pb, Me, C, Me, optimize=True) + ne + cr + cr.T
    mu = np.einsum("i,ijk,k->j", pb, Me, mu) + pb @ qe
    if k in (1500, 3000, 6000):
        ex[k] = C[-1, -1] - k * (e @ Z @ e)
print("   second moment of the sum minus K times the limit, for K = 1500, 3000, 6000:", [round(x, 4) for x in ex.values()])
ok("the difference is bounded in K", abs(ex[6000] - ex[3000]) < 1e-3 * abs(ex[6000]) + 1e-6)

# part (iii): without the constant part of the noise every temperature is stationary
Z = h2 * np.einsum("i,ijk,kl,ilm->jm", pb, F, S, F)
Ph = np.linalg.inv(np.eye(D) + Z / 4)
Ms = np.array([step(Fb, 0 * ob)[0] for Fb, ob in zip(F, o)])
C1 = np.einsum("i,ijk,kl,iml->jm", pb, Ms, 3.7 * C0, Ms)
ok("every multiple is stationary", np.abs(C1 - 3.7 * C0).max() < 1e-11)
print(count, "checks passed")
