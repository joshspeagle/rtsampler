"""Checks for Section S13: energy error of a step on N(0, I), its limit, the tail of the cosine, the no-return identity, the map T and the distances after quarter turns from the mode."""
import numpy as np
from scipy.integrate import solve_ivp
from scipy.stats import beta
rng = np.random.default_rng(11); nr = np.linalg.norm
def turn(u, w):
    d = nr(w); e = w/d; c = u@e; Z = np.cosh(d) + c*np.sinh(d)
    return (u + (np.sinh(d) + (np.cosh(d) - 1)*c)*e)/Z, np.log(Z)
def traj(x, u, h, K):
    D = len(x); W = 0
    for _ in range(K):
        y = x + h/2*np.sqrt(D)*u; u1, l = turn(u, -D/(D - 1)*h*y/np.sqrt(D)); x1 = y + h/2*np.sqrt(D)*u1; W += (x1@x1 - x@x)/2 + (D - 1)*l; x, u = x1, u1
    return x, u, W
def flow(r, T): s = solve_ivp(lambda t, z: [2*z[1]*z[0], 1 - z[0]], [0, T], [r*r, 0.], rtol=1e-11, atol=1e-13); return s.y[:, -1]
Tmap = lambda R, T: (lambda z: z[0] + z[1]**2)(flow(np.sqrt(R), T))
# (i)
u = rng.normal(size=30); u /= nr(u); x, _, W = traj(np.zeros(30), u, .13, 9); print("from the mode: |x|/sqrt(D) - Kh = %.1e, W = %.1e" % (nr(x)/np.sqrt(30) - .13*9, W))
# one step against (eq:s-shell-energy)
e = 0
for _ in range(500):
    b, t = rng.normal()*2, rng.uniform(0, .02); f = t/2*(np.tanh(b + t/2) + np.tanh(b - t/2)) + np.log(np.cosh(b - t/2)/np.cosh(b + t/2)); e = max(e, abs(f + t**3/6*np.tanh(b)*(1 - np.tanh(b)**2))/t**4)
D = 7; x = rng.normal(size=D); u = rng.normal(size=D); u /= nr(u); h = .3; y = x + h/2*np.sqrt(D)*u; P = y@y/(D - 1); tau = np.sqrt(D/(D - 1))*h*np.sqrt(P); b = np.arctanh(u@y/nr(y)) - tau/2
print("remainder/tau^4 <= %.1e; exact form of a step: %.1e" % (e, traj(x, u, h, 1)[2]/(D - 1) - (tau/2*(np.tanh(b + tau/2) + np.tanh(b - tau/2)) + np.log(np.cosh(b - tau/2)/np.cosh(b + tau/2)))))
# (ii)
D = 200000
for r, th in ((.5, np.pi/2), (np.pi/2, np.pi/2), (2.5, np.pi/2), (3., 3.), (1.2, 1.2)):
    x = np.zeros(D); x[0] = r*np.sqrt(D); u = rng.normal(size=D); u /= nr(u); K = 100; h = th/K; x1, _, W = traj(x, u, h, K); m, q = flow(r, th)
    print("r %.3f theta %.3f: |x_K|^2/D %.4f  T %.4f;  W/(D h^2) %.4f  (r^2 - m)/12 %.4f" % (r, th, x1@x1/D, m + q*q, W/(D*h*h), (r*r - m)/12))
# (eq:s-cosine-tail): the exact tail of the cosine, from the beta distribution of its square
print("largest ratio of the exact tail of the cosine and its bound: %.3f" % max(beta.sf(d*d, .5, (D - 1)/2)/(np.sqrt(2)*np.exp(-D*d*d/4)) for D in (2, 3, 10, 100, 1000) for d in np.linspace(0, .999, 200)))
# (iii): identity (eq:s-no-return), and the strict inequality for r = theta
T = 1.9; mu = np.pi/T; w = 0
for _ in range(200):
    r = rng.uniform(.2, 3); t = rng.uniform(.2, T - .2); s = 1e-4
    def g(t): m, q = flow(r, t); c = mu/np.tan(mu*t); return c*q*q - q*(1 - m) + 2/3*q**3, m, q, c
    v, m, q, c = g(t); w = max(w, abs((g(t + s)[0] - g(t - s)[0])/(2*s) - ((2 - mu**2)*q*q - (1 - m - c*q)**2)))
print("identity for no return: %.1e" % w)
print("min of (theta^2 - m_theta)/theta^2 for r = theta in [1.02, 12]: %.4f" % min((t*t - flow(t, t)[0])/t**2 for t in np.linspace(1.02, 12, 300)), "; 3t^2 - 8 log t - 4 at 2:", round(12 - 8*np.log(2) - 4, 3))
# (iv)
R = 0.; out = []
for _ in range(8): R = Tmap(R, np.pi/2); out.append(round(np.sqrt(R), 3))
print("distances after quarter turns from the mode:", out)
print("fixed points other than one for theta <= pi/sqrt2: min |T(R) - R| over R in [0, 9], |R - 1| > .05:", round(min(abs(Tmap(R, th) - R) for th in (.3, 1., 2., np.pi/np.sqrt(2)) for R in np.linspace(0, 9, 60) if abs(R - 1) > .05), 4))
