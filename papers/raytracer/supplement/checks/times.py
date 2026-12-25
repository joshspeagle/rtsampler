"""Checks for Section S6: the planar map, its fixed point, the Lyapunov functions, the turn identities and the autocorrelation times."""
import numpy as np
from scipy.optimize import brentq
rng = np.random.default_rng(2)
nr = np.linalg.norm
def a1(q): s = np.sqrt(q); return np.where(q < 1e-8, 1 + q/6, np.sinh(s)/np.where(s == 0, 1, s))
def a2(q): return np.where(q < 1e-6, .5 + q/24, (np.cosh(np.sqrt(q)) - 1)/np.where(q == 0, 1, q))
def turn(u, w):
    q = w@w; c = u@w; A, B = a1(q), a2(q)
    return (u + (A + B*c)*w)/(1 + B*q + A*c)
def turn0(u, w):
    d = nr(w); e = w/d; c = u@e
    return (u + (np.sinh(d) + (np.cosh(d) - 1)*c)*e)/(np.cosh(d) + c*np.sinh(d))
def K(R, Q, h, gn):
    r = R + h*Q + h*h/4; p = Q + h/2; m = R - Q*Q; q = h*h*r + 2*gn*h
    return (a1(q)*m + 2*gn*a2(q)*p)/(np.cosh(np.sqrt(q)) - h*p*a1(q))
def F(R, Q, h, gn, gr):
    k = K(R, Q, h, gn); return R + 2*h*Q + h*h*(1 - k), (Q + h*(1 - k))/np.sqrt(1 + 2*gr*h)
def Rs(h, gn): return brentq(lambda R: K(R, 0., h, gn) - 1, .3, 4, xtol=1e-15)

# 1. turn, K, F: insert a vector w with |w|^2 = d^2, u.w = -hp, Y.w = -hr
e1 = e2 = e3 = 0
for _ in range(2000):
    u, w = rng.normal(size=(2, 5)); u /= nr(u); e1 = max(e1, nr(turn(u, w) - turn0(u, w)))
    h, gn = rng.uniform(.05, .8), rng.uniform(.1, 3); X = rng.normal(size=5); u = np.eye(5)[0]; X[1:] = 0; X[1] = rng.uniform(.3, 2); X[0] = rng.uniform(-1, 1)
    Y = X + h/2*u; r, p = Y@Y, Y@u; w = -h*Y; w[2] = np.sqrt(2*gn*h)     # orthogonal noise
    up = turn(u, w); X1 = Y + h/2*up; R, Q = X@X, X@u; k = K(R, Q, h, gn)
    e2 = max(e2, abs(Y@up - (p - h*k))); f = F(R, Q, h, gn, 0.); e3 = max(e3, abs(X1@X1 - f[0]), abs(X1@up - f[1]))
print("turn formula, K, F_h: %.1e %.1e %.1e" % (e1, e2, e3))

# 2. fixed point
for gn in (.3, 1., 2.5):
    print("gn", gn, " (R_sigma - 1 - gn h/6)/h^2 at h = .1, .01, .001:", [round((Rs(h, gn) - 1 - gn*h/6)/h**2, 5) for h in (.1, .01, .001)], " limit", round(-1/6 - gn**2/180, 5))

# 3. quadratic form and the function V
worst = -9; wv = -9; mv = 0; lo, hi = 9, 0; contr = -9
for _ in range(4000):
    gn = 10**rng.uniform(-1, 1); gr = rng.choice([0, 10**rng.uniform(-1, 1)]); g = gn + gr; gh = rng.uniform(gn, g); th = gn/(2 + g*g/2)
    a, b = rng.normal(size=2); n = a*a + b*b
    worst = max(worst, (-th*a*a - th*gh*a*b - 2*(gh - th)*b*b + th*n/2)/n)
    qf = lambda a, b: a*a/2 + b*b + th*a*b
    lo, hi = min(lo, qf(a, b)/n), max(hi, qf(a, b)/n)
    R = rng.uniform(0, 12); Q = rng.uniform(-1, 1)*np.sqrt(R); ep = gn/(5 + g*g/2)
    V = lambda R, Q: -(R - Q*Q)*np.exp(-R) + ep*Q*(R - 1)*np.exp(-2*R); s = 1e-5
    dV = (V(R + s, Q) - V(R - s, Q))/(2*s)*2*Q + (V(R, Q + s) - V(R, Q - s))/(2*s)*(1 - R + Q*Q - gh*Q)
    wv = max(wv, dV + gn*Q*Q*np.exp(-R) + ep/2*(R - 1)**2*np.exp(-2*R)); mv = max(mv, abs(V(R, Q)))
    h = 1e-3; rs = Rs(h, gn); a, b = rng.uniform(-.02, .02, 2)*min(1, th); f = F(rs + a, b, h, gn, gr)
    contr = max(contr, (qf(f[0] - rs, f[1])/qf(a, b) - 1)/(th*h))
print("form: linear part + theta n/2 <= 0: %.2e; q/n in [%.3f, %.3f] (claim [.25, 2]); V' + D <= 0: %.2e; max|V| = %.3f; (q(F)/q - 1)/(theta h) <= %.3f (claim -1/16)" % (worst, lo, hi, wv, mv, contr))

# 4. turn identities at large radius, and the three cases
e4 = 0; c1 = c2 = c3 = -9
for _ in range(20000):
    lam = 10**rng.uniform(-3, 1.5); n = rng.uniform(0, 1)*min(lam/16, 2.**-10); t = rng.uniform(-1, 1); G = rng.normal()*.02
    q = lam*lam + n; Z = 1 + q*a2(q) + (G - t*lam)*a1(q); tp = t - ((1 - t*t)*lam*a1(q) + t*n*a2(q) + G*(t*a1(q) + lam*a2(q)))/Z
    if (G - t*lam)**2 < q: e4 = max(e4, abs(tp - (t + (a1(q) + a2(q)*(G - t*lam))*(-lam))/Z))
    Z = 1 + q*a2(q) - t*lam*a1(q); tp = t - ((1 - t*t)*lam*a1(q) + t*n*a2(q))/Z
    if t >= .5: c1 = max(c1, (tp - t)/n)
    if abs(t) <= .5: c2 = max(c2, (tp - t)/min(lam, 1))
    if t <= -.5: c3 = max(c3, tp + .5)
print("cosine identity %.1e; t>=1/2: (t'-t)/n <= %.4f (claim -1/16); |t|<=1/2: (t'-t)/min(lam,1) <= %.4f (claim -1/9); t<=-1/2: t'+1/2 <= %.1e" % (e4, c1, c2, c3))

# 5. the linear recursion: J by differences of F_h and of the exact turn, N from the derivatives in the noise numbers, then the times
def blocks(h, gn, gr):
    rs = Rs(h, gn); s = 1e-5; rho = 1/np.sqrt(1 + 2*gr*h); sig = np.sqrt(2*gn/h)
    J1 = np.array([[(F(rs + 2*s, 0, h, gn, gr)[0] - F(rs - 2*s, 0, h, gn, gr)[0])/2, (F(rs, s, h, gn, gr)[0] - F(rs, -s, h, gn, gr)[0])/2], [F(rs + 2*s, 0, h, gn, gr)[1] - F(rs - 2*s, 0, h, gn, gr)[1], F(rs, s, h, gn, gr)[1] - F(rs, -s, h, gn, gr)[1]]])/(2*s)
    def Qp(zu, zn, zf, y):    # value of X1.u' for the four noise numbers (times D^{-1/2}); y = (|zeta|^2 - D)/D
        X = np.array([0, np.sqrt(rs), 0, 0.]); u = np.eye(4)[0]; Y = X + h/2*u
        rest = 1 + y - zu**2 - zn**2 - zf**2; w = h*(-Y + sig*np.array([zu, zn, zf, np.sqrt(rest)])); up = turn(u, w); return (Y + h/2*up)@up
    d = [(Qp(*(s*np.eye(4)[i])) - Qp(*(-s*np.eye(4)[i])))/(2*s) for i in range(4)]
    v = d[0]**2 + d[1]**2 + d[2]**2 + 2*d[3]**2
    nu2 = 2*gr*h; B = np.array([[h/2, 0], [rho, 0]]); N1 = v*np.outer([h/2, rho], [h/2, rho]) + np.diag([0, rho**2*nu2*rs])
    q = h*h*(rs + h*h/4) + 2*gn*h; Zs = np.cosh(np.sqrt(q)) - h*h/2*a1(q); lh = 1/Zs; bh = h/Zs*(a1(q) - h*h/2*a2(q))
    J2 = np.array([[1 - bh*h/2, h/2*(1 + lh - bh*h/2)], [-rho*bh, rho*(lh - bh*h/2)]])
    N2 = (bh*sig)**2*np.outer([h/2, rho], [h/2, rho]) + np.diag([0, rho**2*nu2])
    return rs, (J1, N1), (J2, N2)
def stat(J, N): return np.linalg.solve(np.eye(4) - np.kron(J, J), N.ravel()).reshape(2, 2)
def tau(J, S, power=1):
    r, M, tot = 1., np.eye(2), 1.
    while abs(r) > 1e-13 or np.abs(M).max() > 1e-9:
        M = J@M; r = (M@S)[0, 0]/S[0, 0]; tot += 2*r**power
    return tot
for gn, gr in ((.4, 0.), (1., 0.), (.5, .8), (2.5, 0.)):
    g = gn + gr
    for h in (.1, .02, .004):
        rs, A, B = blocks(h, gn, gr); S1, S2 = stat(*A), stat(*B)
        t = [h*tau(B[0], S2), h*tau(B[0], S2, 2), h*tau(A[0], S1)]
        print("gn %.1f gr %.1f h %.3f: Var x1 - R_sigma %.1e, h*tau:" % (gn, gr, h, S2[0, 0] - rs), np.round(t, 4), "limits", np.round([2*g, g + 1/g, g], 4), " Cov radius", np.round(S1.ravel(), 3)[[0, 1, 3]])

# 6. simulation of the stationary radius
D, h, gn, gr, M = 100, .2, 1., .5, 400
x = rng.normal(size=(M, D)); u = rng.normal(size=(M, D)); u /= nr(u, axis=1)[:, None]; cD = D/(D - 1); acc = []
for k in range(4000):
    y = x + h/2*np.sqrt(D)*u; w = cD*h*(-y + np.sqrt(2*gn/h)*rng.normal(size=(M, D)))/np.sqrt(D)
    q = (w*w).sum(1); c = (u*w).sum(1); A, B = a1(q), a2(q); u = (u + ((A + B*c))[:, None]*w)/(1 + B*q + A*c)[:, None]
    x = y + h/2*np.sqrt(D)*u; u = u + np.sqrt(2*gr*h/D)*rng.normal(size=(M, D)); u /= nr(u, axis=1)[:, None]
    if k >= 200: acc.append((x*x).sum(1).mean()/D)
acc = np.array(acc); b = acc.reshape(38, -1).mean(1)
print("D = 100: E|x|^2/D = %.4f +- %.4f, R_sigma = %.4f" % (b.mean(), b.std()/np.sqrt(38), Rs(h, gn)))
