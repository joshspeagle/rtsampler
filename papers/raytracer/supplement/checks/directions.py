"""Checks for Sections S9, S10 and S14: temperatures, generator identities of the collapse, the chain in V as a ray tracer in dimension k, moment equations of SGHMC."""
import numpy as np, sympy as sp
rng = np.random.default_rng(12); nr = np.linalg.norm
def turn(u, w): d = nr(w, axis=-1, keepdims=True); e = w/d; c = (u*e).sum(-1, keepdims=True); return (u + (np.sinh(d) + (np.cosh(d) - 1)*c)*e)/(np.cosh(d) + c*np.sinh(d))
# 1. temperatures: Lyapunov equation and a simulation
g, T = sp.symbols('gamma T'); A = sp.Matrix([[0, 1], [-1, -g]]); print("Lyapunov equation:", sp.simplify(A*T + T*A.T + sp.diag(0, 2*g*T)))
D, h, gn, gr, n = 200, .05, .8, .4, 300; C = np.ones(D); C[:50] = 0; C[50:100] = 2; x = rng.normal(size=(n, D)); u = rng.normal(size=(n, D)); u /= nr(u, axis=1)[:, None]; acc = np.zeros((2, 3)); k = 0
for t in range(6000):
    y = x + h/2*np.sqrt(D)*u; u = turn(u, D/(D - 1)*h/np.sqrt(D)*(-y + np.sqrt(2*gn/h)*np.sqrt(C)*rng.normal(size=(n, D)))); x = y + h/2*np.sqrt(D)*u; u = u + np.sqrt(2*gr*h/D)*rng.normal(size=(n, D)); u /= nr(u, axis=1)[:, None]
    if t > 600: k += 1; acc += [[(a[:, i]**2).mean() for i in (slice(0, 50), slice(50, 100), slice(100, 200))] for a in (x, np.sqrt(D)*u)]
print("temperatures for C = 0, 2, 1: x", (acc[0]/k).round(3), " v", (acc[1]/k).round(3), " theory", [round((gr + gn*c)/(gn + gr), 3) for c in (0, 2, 1)])
# 2. second order of the turn, generator identities (D = 5, k = 3)
e = 0
for _ in range(200): u = rng.normal(size=5); u /= nr(u); w = rng.normal(size=5)*1e-3; P = w - u@w*u; e = max(e, nr(turn(u, w) - u - P + .5*(P@P)*u + .5*(u@w)*P)/nr(w)**3)
print("turn to second order: remainder/|w|^3 <= %.2f" % e)
D, k = 5, 3; U = sp.symbols('u1:6'); X = sp.symbols('x1:6'); c = sp.Rational(D, D - 1); G = sp.symbols('g', positive=True); r = sp.sqrt(D)
sV = [sp.sin(X[0]) + X[1], X[0] - X[1]**2, sp.cos(X[2])]; lp = sp.Function('l')(X[3], X[4]); s = sV + [sp.diff(lp, X[3]), sp.diff(lp, X[4])]
def V(b, f): return sum((b[i] - sum(U[j]*b[j] for j in range(D))*U[i])*sp.diff(f, U[i]) for i in range(D))
E = lambda j: [1 if i == j else 0 for i in range(D)]
def Af(f): return r*sum(U[i]*sp.diff(f, X[i]) for i in range(D)) + c/r*V(s, f) + c**2*G/k*sum(V(E(j), V(E(j), f)) for j in range(k))
a = sum(U[i]**2 for i in range(k)); om = sp.exp(sp.Rational(2, D - 1)*lp); red = lambda f: sp.simplify(sp.expand(f).subs(U[4]**2, 1 - sum(U[i]**2 for i in range(4))))
pt = {**{X[i]: v for i, v in enumerate((.3, -.7, 1.1, .4, -.2))}, G: .9}; uu = rng.normal(size=5); uu /= nr(uu); pt.update({U[i]: uu[i] for i in range(5)}); lpt = sp.sin(X[3])*X[4] - X[3]**2/2
ev = lambda f: float(f.subs(lp, lpt).doit().subs(pt)); lhs = Af(om*a); rhs = 2*om*(1 - a)*(c/r*sum(U[i]*sV[i] for i in range(k)) + c**2*G/k*(k - 3*a)); print("A(omega a): %.1e" % abs(ev(lhs) - ev(rhs)))
lhs = Af(U[3]); rhs = c/r*(s[3] - sum(U[i]*s[i] for i in range(D))*U[3]) - c**2*G/k*(k - 2*a)*U[3]; print("A(e.u): %.1e" % abs(ev(lhs) - ev(rhs)))
# 3. the chain in V is a ray tracer in dimension k for pi_V^beta
D, k, h, sg = 12, 5, .2, 3.; x = rng.normal(size=k); u = rng.normal(size=k); u /= nr(u); z = rng.normal(size=k); sc = lambda x: -x**3 - x; y = x + h/2*np.sqrt(D)*u; w = D/(D - 1)*h/np.sqrt(D)*(sc(y) + sg*np.sqrt(D/k)*z)
h1 = h*np.sqrt(D/k); be = (k - 1)/(D - 1); y1 = x + h1/2*np.sqrt(k)*u; w1 = k/(k - 1)*h1/np.sqrt(k)*(be*sc(y1) + be*sg*np.sqrt(D/k)*z); print("chain in V: %.1e %.1e" % (nr(y - y1), nr(w - w1)))
n = 4000; h = .05; gn = 1.; x = rng.normal(size=(n, k)); u = rng.normal(size=(n, k)); u /= nr(u, axis=1)[:, None]; m = 0; q = 0
for t in range(12000):
    y = x + h/2*np.sqrt(D)*u; u = turn(u, D/(D - 1)*h/np.sqrt(D)*(-y + np.sqrt(2*gn/h)*np.sqrt(D/k)*rng.normal(size=(n, k)))); x = y + h/2*np.sqrt(D)*u
    if t > 3000: m += (x**2).mean(); q += 1
print("variance in V for normal pi_V, D = 12, k = 5, h = .05: %.3f, theory for h -> 0 %.3f" % (m/q, (D - 1)/(k - 1)))
# 4. moment equations
q, p, z, h, R = sp.symbols('q p z h R'); y = sp.Symbol('y'); ok = []
for i, j in ((0, 1), (1, 1), (0, 2), (2, 1), (1, 2), (0, 3), (2, 0), (4, 0)):
    f = sp.expand(q**i*(p - h*(g*p + q) + sp.sqrt(2*g*h*T)*z)**j - (q - h*p)**i*p**j); f = sum(co*{0: 1, 2: 1, 4: 3}.get(mo[0], 0)*1 for mo, co in sp.Poly(f, z).terms()); lin = sp.expand(f).coeff(h, 1); cl = (i*q**(i - 1)*p**(j + 1) if i else 0) - (j*q**(i + 1)*p**(j - 1) if j else 0) - g*j*q**i*p**j + (g*j*(j - 1)*q**i*p**(j - 2)*T if j > 1 else 0); ok.append(sp.simplify(lin - cl) == 0)
print("moment equations:", all(ok)); e30, e12, e03, t10, t01 = sp.symbols('e30 e12 e03 t10 t01'); so = sp.solve([2*e12 - e30, e03 - 2*g*e12 + 2*g*t10, e12 + g*e03 - 2*g*t01], [e30, e12, e03]); print("e30 (1 + 2 g^2) =", sp.expand(sp.simplify(so[e30]*(1 + 2*g**2))))
for gam in (.5, 1.5):
    n, hh, be = 200000, .02, .25; x = rng.normal(size=n); v = rng.normal(size=n); m = []
    for t in range(3000):
        x = x + hh*v; Tb = np.minimum(np.exp(be*x - be*be/2), 8); v = (1 - gam*hh)*v - hh*x + np.sqrt(2*gam*hh*Tb)*rng.normal(size=n)
        if t > 1000 and t % 10 == 0: m.append((x**3 - 3*x).mean())
    ss = 4*gam**2/(2*gam**2 + 1); print("gamma %.1f: E(x^3 - 3x) = %.4f, first order %.4f, with the next term s^2 beta^3/2 %.4f" % (gam, np.mean(m), ss*be, ss*be + ss**2*be**3/2))
