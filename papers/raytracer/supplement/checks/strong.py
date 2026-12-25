"""Checks for Section S5: expansions, one step of both chains, the drift identity, the five inequalities, and the size of the distance."""
import numpy as np
rng = np.random.default_rng(1)
nr = np.linalg.norm

def turn(u, w):
    d = nr(w)
    if d == 0: return u.copy()
    e = w/d; c = u@e
    return (u + (np.sinh(d) + (np.cosh(d) - 1)*c)*e)/(np.cosh(d) + c*np.sinh(d))
def parts(u, w):
    q = u@w; wp = w - q*u; p = wp@wp
    A = -p/2*u - q/2*wp; B = q*p/2*u + (q*q/6 - p/3)*wp
    Ah = -p/2*u - q*wp; Bh = q*p*u + (q*q - p/2)*wp
    return wp, A, B, Ah, Bh

# 1. expansions
r1 = r2 = 0
for _ in range(20000):
    D = rng.integers(2, 7); u = rng.normal(size=D); u /= nr(u)
    w = rng.normal(size=D); w *= 10**rng.uniform(-1.5, 0.7)/nr(w); n = nr(w)
    wp, A, B, Ah, Bh = parts(u, w)
    r1 = max(r1, nr(turn(u, w) - (u + wp + A + B))/n**4)
    if nr(u + w) > 1e-9: r2 = max(r2, nr((u + w)/nr(u + w) - (u + wp + Ah + Bh))/n**4)
print("expansion constants (claims 24, 800):", r1, r2)
D = 6; u = np.eye(D)[0]; Zt = rng.normal(size=(400000, D))
q = Zt@u; wp = Zt - q[:, None]*u; p = (wp**2).sum(1)
A = -p[:, None]/2*u - q[:, None]/2*wp; Ah = -p[:, None]/2*u - q[:, None]*wp
print("mean of A, Ah along u (claim %.2f):" % (-(D-1)/2), A.mean(0)[0], Ah.mean(0)[0], " sq. dist/D:", ((A + (D-1)/2*u)**2).sum(1).mean()/D, ((Ah + (D-1)/2*u)**2).sum(1).mean()/D)

# 2. one step of both chains, target L = sum(a x^2/2 + b log cosh x)
a, b = 0.6, 0.7
score = lambda x: -(a*x + b*np.tanh(x))
def ham(x, v, t, n=40):
    k = t/n
    for _ in range(n):   # fourth-order composition of leapfrog
        for g in (1.3512071919596578, -1.7024143839193153, 1.3512071919596578):
            x = x + g*k/2*v; v = v + g*k*score(x); x = x + g*k/2*v
    return x, v
def step(D, h, gn, gr, X, seed):
    r = np.random.default_rng(seed)
    g = gn + gr; tn, tr = np.sqrt(gn/g), np.sqrt(gr/g); cD = D/(D-1); sD = np.sqrt(D)
    xt = r.normal(size=D); vt = r.normal(size=D)
    u = vt/nr(vt) + 0.1*r.normal(size=D)/sD; u /= nr(u); x = xt + X*r.normal(size=D)
    z, xi = r.normal(size=D), r.normal(size=D); zb = tn*z + tr*xi
    al = np.sqrt(1 - np.exp(-2*g*h)); a0 = al/sD; b1 = cD*np.sqrt(2*gn*h/D); nu = np.sqrt(2*gr*h/D); tau = nu**2*(D-1)/2
    y = x + h/2*sD*u; Ss = score(y)/sD; St = score(xt)/sD
    w = cD*h*Ss + b1*z; u1 = turn(u, w); xn = y + h/2*sD*u1; un = (u1 + nu*xi)/nr(u1 + nu*xi)
    x1, v1 = ham(xt, vt, h/2); v1 = np.exp(-g*h)*v1 + al*zb; xtn, vtn = ham(x1, v1, h/2)
    p, pn = vt/sD, vtn/sD; Zz, Zn = u - p, un - pn; Xx, Xn = (x - xt)/sD, (xn - xtn)/sD
    aa, bb = cD*h*Ss, z
    qa, qb = u@aa, u@bb; ap, bp = aa - qa*u, bb - qb*u
    Bil = b1*(-(ap@bp)*u - 0.5*(qa*bp + qb*ap))
    _, A, B, _, _ = parts(u, z); _, _, _, Ah, Bh = parts(u1, xi)
    m1 = (b1 - tn*a0)*z - b1*(u@z)*u + Bil + b1**2*(A + (D-1)/2*u) + b1**3*B
    m2 = (nu - tr*a0)*xi - nu*(u1@xi)*u1 + nu**2*(Ah + (D-1)/2*u1) + nu**3*Bh
    mu = (1-tau)*(tn*a0*z + m1) + tr*a0*xi + m2; mZ = (1-tau)*m1 - tau*tn*a0*z + m2; mX = -h/2*(tr*a0*xi + m2)
    Ww = Ss - (u@Ss)*u - g*u; Vv = Ss - St - (u@Ss)*u - g*Zz
    eps = 1/D + h*h
    ru = un - u - h*Ww - mu; rZ = Zn - Zz - h*Vv - mZ; rX = Xn - Xx - h/2*(Zz + Zn) - mX
    # drift identity
    m, M = a, a + b; Mp, Mm = (M+m)/2, (M-m)/2
    k1 = min(g/10, m*g**3/75/M**2); k2 = k1*m*g/6/M; be = Mp + k1*g; P = u@Xx
    Dr = be*Xx@Zz + Zz@Vv + k1*(Zz@Zz + Xx@Vv) + k2*P*(Xx@Ww + u@Zz)
    F = Ss - St + Mp*Xx; Xp = Xx - P*u
    D2 = -(g-k1)*Zz@Zz + Zz@F - (u@Ss)*(u@Zz) + k1*(Xp@F - Mp*Xp@Xp - P*((Zz + p)@St)) + k2*P*(Xp@Ss) - k2*g*P*P + k2*P*(u@Zz)
    return [nr(mu)/h**.5, nr(mZ)/(h*eps)**.5, nr(mX)/h**1.5, abs(mu@Xx)/(h*eps)**.5/nr(Xx), nr(ru)/h/eps**.5, nr(rZ)/h/eps**.5, nr(rX)/h**2, abs(Dr - D2)]
print("  D     h    |mu_u|  |mu_Z|  |mu_X|  mu_u.X  |r_u|  |r_Z|  |r_X| (rms, divided by the claimed sizes), drift identity")
for D in (5, 50, 500):
    for h in (0.2, 0.05, 0.0125):
        R = np.array([step(D, h, 0.7, 0.5, 0.3, s) for s in range(200)])
        print("%4d %.4f" % (D, h), np.round(np.sqrt((R[:, :7]**2).mean(0)), 3), R[:, 7].max())

# 3. five inequalities
worst = 0
for _ in range(200000):
    m = 10**rng.uniform(-2, 2); K = 1 + 10**rng.uniform(-3, 3); M = K*m
    g = 3*np.sqrt(M)*max((K-1)**(1/3), K-1)*10**rng.uniform(0, 1)
    k1 = min(g/10, m*g**3/75/M**2); k2 = k1*m*g/6/M; Mm = (M-m)/2
    worst = max(worst, Mm**2/(.4*g*k1*m), Mm**2/(.2*k2*g*g), k1*k1*Mm**2/(k1*k2*m*g/6), 2*M*k1**2/(4/25*k2*g*g), 2*M*k2**2/(k1*k2*m*g/3))
print("five inequalities, largest quotient (claim <= 1):", worst)

# 4. two copies contract
wo = -9
for _ in range(20000):
    m = 10**rng.uniform(-1, 1); K = 1 + 10**rng.uniform(-2, 1); M = K*m; g = 3*np.sqrt(M)*max((K-1)**(1/3), K-1)
    k1 = min(g/10, m*g**3/75/M**2); be = (M+m)/2 + k1*g; Mm = (M-m)/2
    A_, B_ = rng.normal(size=2); br = Mm*abs(A_*B_) - (g-k1)*B_**2 - k1*m*A_**2
    wo = max(wo, br/(min(g-k1, k1*m)/4*(A_**2 + B_**2)))
print("bracket divided by its bound (claim <= -1):", wo)

# 5. size of the distance at time 2
def run(D, h, gn, gr, T, n):
    r = np.random.default_rng(7); g = gn + gr; tn, tr = np.sqrt(gn/g), np.sqrt(gr/g); cD = D/(D-1); sD = np.sqrt(D)
    xt = r.normal(size=(n, D))*0.9; vt = r.normal(size=(n, D)); x = xt.copy(); u = vt/nr(vt, axis=1, keepdims=True); 
    zs = r.normal(size=(n, D)); vt = u*nr(zs, axis=1, keepdims=True)
    al = np.sqrt(1 - np.exp(-2*g*h)); sig = np.sqrt(2*gn/h)
    for _ in range(int(round(T/h))):
        z, xi = r.normal(size=(n, D)), r.normal(size=(n, D)); zb = tn*z + tr*xi
        y = x + h/2*sD*u; w = cD*h/sD*(score(y) + sig*z); d = nr(w, axis=1, keepdims=True); e = w/d; c = (u*e).sum(1, keepdims=True)
        u = (u + (np.sinh(d) + (np.cosh(d)-1)*c)*e)/(np.cosh(d) + c*np.sinh(d)); x = y + h/2*sD*u
        u = u + np.sqrt(2*gr*h/D)*xi; u /= nr(u, axis=1, keepdims=True)
        xt, vt = ham(xt, vt, h/2, 1); vt = np.exp(-g*h)*vt + al*zb; xt, vt = ham(xt, vt, h/2, 1)
    return (((x - xt)**2).sum(1) + ((sD*u - vt)**2).sum(1)).mean()/D
print("mean square distance per coordinate / (1/D + h^2) at time 2:")
for D in (5, 40, 320):
    print(D, [round(run(D, h, 0.7, 0.5, 2.0, 200)/(1/D + h*h), 3) for h in (0.2, 0.1, 0.05)])
