"""Checks for the section on other versions of the step: energy error of version B, constants of the turns, bound for one step at every state, lines of Figure 1."""
import itertools, math
import numpy as np

rng = np.random.default_rng(3)


def turn(w, u):
    d = np.linalg.norm(w)
    if d == 0: return u.copy(), 1.0
    e = w / d; q = u @ e
    Z = math.cosh(d) + q * math.sinh(d)
    return (u + (math.sinh(d) + (math.cosh(d) - 1) * q) * e) / Z, Z


def target(D):
    A = rng.normal(size=(D, D)); A = A @ A.T / 3 + np.eye(D); B = rng.normal(size=(D, D, D)) * 0.1
    B = sum(np.transpose(B, p) for p in itertools.permutations(range(3))) / 6
    L = lambda x: x @ A @ x / 2 + np.einsum('ijk,i,j,k', B, x, x, x) / 6
    s = lambda x: -(A @ x + np.einsum('ijk,j,k', B, x, x) / 2)
    H = lambda x: A + np.einsum('ijk,k', B, x)
    return L, s, H


# 1. energy error of version B against -h^3 G phi_B
D = 3; cD = D / (D - 1); L, s, H = target(D)
def phiB(x, v):
    u = v / math.sqrt(D); g = s(x); P = g - (u @ g) * u
    return v @ H(x) @ v / 12 - cD * (P @ P) / 24
def field(x, v):
    u = v / math.sqrt(D); g = s(x); return v, cD * (g - (u @ g) * u)
x0 = rng.normal(size=D); u0 = rng.normal(size=D); u0 /= np.linalg.norm(u0); v0 = math.sqrt(D) * u0
eps = 1e-5; dx, dv = field(x0, v0)
G = (phiB(x0 + eps * dx, v0 + eps * dv) - phiB(x0 - eps * dx, v0 - eps * dv)) / (2 * eps)
errs = []
for h in (0.02, 0.01, 0.005):
    c = cD * h / math.sqrt(D)
    u1, Z1 = turn(c * s(x0) / 2, u0); x1 = x0 + h * math.sqrt(D) * u1; u2, Z2 = turn(c * s(x1) / 2, u1)
    W = L(x1) - L(x0) + (D - 1) * (math.log(Z1) + math.log(Z2)); errs.append(abs(W / h**3 + G)); print(f"version B, h={h}: W/h^3 = {W / h**3:.5f}, -G phi_B = {-G:.5f}")
assert errs[2] < 0.6 * errs[1] < 0.4 * errs[0]

# 2. constants of the turns: noise part of the mean weight for every sequence of three versions, D = 2
D = 2; cD = D / (D - 1); L, s, H = target(D)
gh, wt = np.polynomial.hermite_e.hermegauss(12); wt = wt / wt.sum()
nodes = [(np.array([a, b]), wa * wb) for a, wa in zip(gh, wt) for b, wb in zip(gh, wt)]


def moves(seq):
    """list of ('d', length) and ('t', length) with merged half turns"""
    m = []
    for c in seq:
        new = [('d', .5), ('t', 1.), ('d', .5)] if c == 'A' else [('t', .5), ('d', 1.), ('t', .5)]
        for k in new:
            if m and m[-1][0] == k[0]: m[-1] = (k[0], m[-1][1] + k[1])
            else: m.append(k)
    return m


def run(m, x, u, h, sig, e=None, z=None):
    W, n = 0.0, 0
    for kind, a in m:
        if kind == 'd':
            y = x + a * h * math.sqrt(D) * u; W += L(y) - L(x); x = y
        else:
            g = s(x) + (sig * z if n == e else 0); u, Z = turn(cD * a * h / math.sqrt(D) * g, u); W += (D - 1) * math.log(Z); n += 1
    return math.exp(-W)


def kap(m):
    k = 0.0
    for i, (kind, a) in enumerate(m):
        if kind == 't':
            Delta = sum(b if q == 'd' else -b for q, b in m[i + 1:]); k += 12 * a**2 * (a / 3 - Delta / 2)
    return k


x0 = np.array([0.6, -0.3]); u0 = np.array([math.cos(0.8), math.sin(0.8)]); v0 = math.sqrt(D) * u0; sig = 1.0
worst = 0
for seq in itertools.product('AB', repeat=3):
    m = moves(seq); nt = sum(k == 't' for k, _ in m); val = []
    for h in (0.004, 0.002):
        base = run(m, x0, u0, h, sig)
        tot = sum(sum(p * run(m, x0, u0, h, sig, e, z) for z, p in nodes) - base for e in range(nt))
        val.append(12 * tot / (cD * sig**2 * h**3 * (v0 @ s(x0))))
    lim = 2 * val[1] - val[0]; worst = max(worst, abs(lim - kap(m)))
    print(''.join(seq), f"sum of kappa_e {kap(m):.4f}, extrapolated from the quadrature {lim:.4f}")
assert worst < 0.02
# the bound at every state: one step together with the half turn that the step before has left, L = |x|^2/2 + cos(x_1 + 2x_2)/2, two independent errors
L2 = lambda x: (x**2).sum(-1) / 2 + np.cos(x[..., 0] + 2 * x[..., 1]) / 2
s2 = lambda x: -x + np.sin(x[..., 0] + 2 * x[..., 1])[..., None] * np.array([.5, 1.])
P = np.array([z for z, _ in nodes]); w1 = np.array([p for _, p in nodes]); n1 = len(P); pairs = (np.repeat(P, n1, 0), np.tile(P, (n1, 1))); w2 = np.outer(w1, w1).ravel()
def weights(m, x, u, h, sig, Z):
    x = np.broadcast_to(x, Z[0].shape); u = np.broadcast_to(u, Z[0].shape); W = 0.; n = 0
    for kind, a in m:
        if kind == 'd': y = x + a * h * math.sqrt(D) * u; W = W + L2(y) - L2(x); x = y
        else:
            g = cD * a * h / math.sqrt(D) * (s2(x) + sig * Z[n]); d = np.sqrt((g * g).sum(-1)); q = (u * g).sum(-1) / d; N = np.cosh(d) + q * np.sinh(d); n += 1
            u = (u + ((np.sinh(d) + (np.cosh(d) - 1) * q) / d)[:, None] * g) / N[:, None]; W = W + (D - 1) * np.log(N)
    return np.exp(-W)
half = [('t', .5)]; A, B = [('d', .5), ('t', 1.), ('d', .5)], [('t', .5), ('d', 1.), ('t', .5)]
words = {'A after A': (A, []), 'B after A': (B, []), 'A after B': (half + A, half), 'B after B': ([('t', 1.)] + B[1:], half), 'half turn alone': (half, half)}
for name, (m, left) in words.items():
    line = f"{name:15s}"
    for r in (1., 4., 16.):
        big = []
        for h in (0.02, 0.01, 0.005):
            top = [0., 0.]
            for k in range(8):
                x = r * np.array([math.cos(k), math.sin(k)]); u = np.array([math.cos(2.4 * k), math.sin(2.4 * k)]); zero = [np.zeros((1, 2))] * 2
                noisy = w2 @ weights(m, x, u, h, 1.5, pairs); clean = weights(m, x, u, h, 0., zero)[0]; before = weights(left, x, u, h, 0., zero)[0] if left else 1.
                top = [max(top[0], abs(noisy - clean) / h**3), max(top[1], abs(clean - before) / h**3)]
            big.append(top)
        line += f"  |x|={r:.0f}: noise " + ' '.join(f'{b[0]:.3g}' for b in big) + ', without noise ' + ' '.join(f'{b[1]:.3g}' for b in big)
        assert all(big[2][i] <= 1.3 * big[1][i] + 1e-6 <= 1.3 * (1.3 * big[0][i] + 1e-6) + 1e-6 for i in (0, 1))
    print(line)
# 3. mean constants
for p in (0.5, 1 / 3, 0.2):
    for K in (1, 2, 5):
        mk = mg = me = 0
        for seq in itertools.product('AB', repeat=K):
            pr = np.prod([p if c == 'A' else 1 - p for c in seq]); m = moves(seq)
            mk += pr * kap(m); mg += pr * sum(a * a for k, a in m if k == 't'); me += pr * sum(k == 't' for k, a in m)
        kb = 1 - .75 * p * (1 - p); kg = 1 - .5 * p * (1 - p)
        assert abs(mk - ((1 + 3 * p) / 4 + kb * (K - 1))) < 1e-12 and abs(mg - ((1 + p) / 2 + kg * (K - 1))) < 1e-12
print("mean constants per step: kappa(1/2) =", 1 - .75 / 4, ", kappa_gamma(1/2) =", 1 - .5 / 4, ", kappa(1/3) =", 1 - .75 * 2 / 9)

# 4. the lines of Figure 1
D = 10**4; K = round(math.pi / 2 / 0.0075); h = math.pi / 2 / K
ray = math.sqrt(24 * (D - 1) / (13 / 16 * D**2 * h**2)); cev = math.pi / 4 - 1 / (2 * math.pi)
hmc = math.sqrt(2 / (7 / 8 * cev * D * h)); print(f"K = {K}, h = {h:.6f}: ray tracer {ray:.4f}, HMC {hmc:.5f}, ratio {ray / hmc:.2f}")
# exact second moments of HMC with a fair coin: covariance of (x, v) averaged over the versions, evaluations with one error each
def hmc_shift(K, h, p=.5):
    # state: covariance matrices of the part added by the noise, separately for "last step was A" and "last step was B with an open half turn"
    A = np.array([[1, h], [0, 1.]]); Hd = np.array([[1, h / 2], [0, 1.]])
    kick = lambda a: np.array([[1, 0], [-a * h, 1.]])
    q = lambda a: np.array([[0, 0], [0, (a * h)**2]])
    def path(b):
        S = np.diag([b, 0.]); Sf = {'c': (1.0, S), 'o': (0.0, S * 0)}  # c: closed, o: waiting for the closing half turn
        ev = 0.0; ne = 0.0
        # masses carry covariance times probability
        Mc, pc, Mo, po = S, 1.0, S * 0, 0.0
        for k in range(K):
            Nc, nc, No, no = np.zeros((2, 2)), 0., np.zeros((2, 2)), 0.
            for (M, w, op) in ((Mc, pc, 0), (Mo, po, 1)):
                if w == 0: continue
                # version A: close an open half turn first, then drift, turn, drift
                Ma = M * p; wa = w * p
                if op: ev += Ma[0, 0]; ne += wa; Ma = kick(.5) @ Ma @ kick(.5).T + wa * q(.5)
                Ma = Hd @ Ma @ Hd.T; ev += Ma[0, 0]; ne += wa; Ma = kick(1) @ Ma @ kick(1).T + wa * q(1); Ma = Hd @ Ma @ Hd.T
                Nc = Nc + Ma; nc += wa
                Mb = M * (1 - p); wb = w * (1 - p); a = 1. if op else .5
                ev += Mb[0, 0]; ne += wb; Mb = kick(a) @ Mb @ kick(a).T + wb * q(a); Mb = A @ Mb @ A.T
                No = No + Mb; no += wb
            Mc, pc, Mo, po = Nc, nc, No, no
        ev += Mo[0, 0]; ne += po; Mo = kick(.5) @ Mo @ kick(.5).T + po * q(.5)
        return (Mc + Mo)[0, 0], ev / ne
    e0, r0 = path(0.0); e1, r1 = path(1.0); b = e0 / (1 - (e1 - e0)); return r0 + b * (r1 - r0)
sh = hmc_shift(K, h); print(f"exact recursion: added variance over sigma^2 h = {sh / h:.5f}, leading order {7 / 8 * cev:.5f}, sigma = {math.sqrt(2 / (D * sh)):.4f}")
assert abs(math.sqrt(2 / (D * sh)) - hmc) < 2e-3
# the factor in place of kappa_gamma = 7/8 at the five steps of Figure 1
fac = [hmc_shift(n, math.pi / 2 / n) / (math.pi / 2 / n) / cev for n in (13, 26, 52, 105, 209)]; print("factor at the five steps of Figure 1:", np.round(fac, 4))
assert round(fac[0], 3) == .870 and round(fac[-1], 3) == .874 and all(np.diff(fac) > 0)
