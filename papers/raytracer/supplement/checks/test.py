"""Checks for Sections S11 and S12: the energy error at the midpoint, the bounds on the sphere (D = 3 by quadrature), the constants of the last step, the examples, the bound for tests with batches."""
import numpy as np
from scipy.special import erf
rng = np.random.default_rng(9); nr = np.linalg.norm
def turn(u, w):
    d = nr(w); e = w/d; c = u@e; Z = np.cosh(d) + c*np.sinh(d); return (u + (np.sinh(d) + (np.cosh(d) - 1)*c)*e)/Z, Z
class Pot:                                         # L = x'Px/2 + b.x + sum log(1 + exp(a_n.x))
    def __init__(s, D, N): s.A = rng.normal(size=(N, D)); B = rng.normal(size=(D, D)); s.P = B@B.T/D*.3; s.b = rng.normal(size=D); s.lam = np.linalg.eigvalsh(s.A.T@s.A)[-1]; s.M = np.linalg.norm(s.P, 2) + s.lam/4; s.MF = .1*s.lam**1.5
    def L(s, x): return .5*x@s.P@x + s.b@x + np.logaddexp(0, s.A@x).sum()
    def score(s, x): return -(s.P@x + s.b + s.A.T@(1/(1 + np.exp(-s.A@x))))
    def H(s, x): p = 1/(1 + np.exp(-s.A@x)); return s.P + (s.A*(p*(1 - p))[:, None]).T@s.A
# 1. W = a_y(omega) - a_y(-omega), and the changes of variables
e = 0
for D in (3, 8):
    for _ in range(200):
        p = Pot(D, 5); h = rng.uniform(.02, .3); r = np.sqrt(D)*h/2; x = rng.normal(size=D); u = rng.normal(size=D); u /= nr(u); y = x + r*u; w = r*p.score(y)/(D - 1); u1, Z2 = turn(u, 2*w); W = p.L(y + r*u1) - p.L(x) + (D - 1)*np.log(Z2)
        a = lambda o: p.L(y + r*turn(o, w)[0]) + (D - 1)*np.log(turn(o, w)[1]); o = turn(u, w)[0]; e = max(e, abs(W - a(o) + a(-o)), nr(u + turn(-o, w)[0]))
print("W - (a(o) - a(-o)): %.1e" % e)
# 2. derivative of the turn and its bounds; the function R
e1 = e2 = b1 = b2 = b3 = 0
for _ in range(3000):
    D = 4; d = rng.uniform(.01, .5); w = rng.normal(size=D); w *= d/nr(w); o = rng.normal(size=D); o /= nr(o); z = rng.normal(size=D); z -= z@o*o; z /= nr(z); s = 1e-5; f = lambda t: turn(o*np.cos(t) + z*np.sin(t), w); J = (f(s)[0] - f(-s)[0])/(2*s); Z = f(0)[1]; eh = w/d; t = o@eh
    e1 = max(e1, abs(nr(J) - 1/Z), nr(J - (z + (np.cosh(d) - 1)*(z@eh)*eh - (z@eh)*np.sinh(d)*f(0)[0])/Z), abs(Z*Z*nr(J - z)**2 - (Z - 1)**2 - 2*(np.cosh(d) - 1)*(z@eh)**2))
    b1 = max(b1, nr(J - z)/(np.exp(d) - 1)); b2 = max(b2, nr(f(0)[0] - o)/d)
    R = lambda d: np.log((np.cosh(d) + t*np.sinh(d))/(np.cosh(d) - t*np.sinh(d))) - d*(eh@(turn(o, d*eh)[0] - turn(-o, d*eh)[0])); q = 1 - t*t
    e2 = max(e2, abs((R(d + s) - R(d - s))/(2*s) - (4*d*t*q*np.sinh(d)*np.cosh(d)/(1 + q*np.sinh(d)**2)**2))); b3 = max(b3, abs(R(d))/(4/3*abs(t)*d**3))
print("J formulas %.1e, R' %.1e; |J z - z|/(e^d - 1) <= %.4f, |v - o|/d <= %.4f, |R|/(4/3 |t| d^3) <= %.4f" % (e1, e2, b1, b2, b3))
# 3. sphere in D = 3 by quadrature
g, wg = np.polynomial.legendre.leggauss(24); ph = np.arange(48)*2*np.pi/48; O = np.array([[np.sqrt(1 - c*c)*np.cos(f), np.sqrt(1 - c*c)*np.sin(f), c] for c in g for f in ph]); wt = np.repeat(wg, 48)/96
m = [0]*5; ed = 0
for _ in range(25):
    p = Pot(3, 4); d = 2; y = rng.normal(size=3)*1.5; sc = p.score(y); q = nr(sc)/np.sqrt(d); r = rng.uniform(.3, 1)*min((np.sqrt(d)/(5*(p.M + q*q)))**.5, .5*np.sqrt(d)/q); w = r*sc/d; dl = nr(w); T = np.array([turn(o, w)[0] for o in O]); Tm = np.array([turn(-o, w)[0] for o in O]); Z = np.array([turn(o, w)[1] for o in O]); Zm = np.array([turn(-o, w)[1] for o in O])
    ap = np.array([p.L(y + r*v) for v in T]) + d*np.log(Z); am = np.array([p.L(y + r*v) for v in Tm]) + d*np.log(Zm); rho = r*rng.uniform(.2, 1)
    Bo = np.array([(p.H(y + rho*a) - p.H(y + rho*b))@o for a, b, o in zip(T, Tm, O)]); kap = np.exp(dl)
    m[0] = max(m[0], d*(wt@(Bo**2).sum(1))/((2*kap + 2)*rho*p.MF)**2)
    m[1] = max(m[1], np.sqrt(wt@(ap - am)**2)/(r**3/d*(3.06*p.MF + 4.6*p.M*q + 4/3*q**3)))
    m[2] = max(m[2], (wt@np.exp(-2*ap))/(wt@np.exp(-ap))**2/(25/16))
    m[3] = max(m[3], (wt@abs(np.exp(-ap) - np.exp(-am)))/(r**3/d*(153/40*p.MF + 23/4*p.M*q + 5/3*q**3)*(wt@np.exp(-ap))))
    V = lambda o: (lambda B: B@B@o)(p.H(y + rho*turn(o/nr(o), w)[0]) - p.H(y + rho*turn(-o/nr(o), w)[0])) ; s = 1e-4
    div = np.array([sum(((V(o + s*(np.eye(3)[i] - o[i]*o)) - V(o - s*(np.eye(3)[i] - o[i]*o)))/(2*s))[i] for i in range(3)) for o in O]) if _ < 3 else None
    if _ < 3: ed = max(ed, abs(wt@div/(d*(wt@(Bo**2).sum(1))) - 1))
print("D = 3, quotients of the two sides (claims <= 1): change of Hessian %.3f, energy error %.3f, second moment %.3f, asymmetry %.3f; divergence identity %.1e" % (*m[:4], ed))
# 4. constants
t = np.linspace(0, 40, 400001); ex = np.expm1(t); print("5.2 + 13.5 t + 8.7 t^2 <= 5.8 + 13.2 (e^t - 1):", bool((5.2 + 13.5*t + 8.7*t*t <= 5.8 + 13.2*ex).all()), "; e^-z z^3 at 9: %.4f;" % (np.exp(-9)*729), "coefficients:", [round(v, 4) for v in (1.05*2*2, 21*.00442, (5.75 + 0)*2.89/3.4 + (5.75 + 5/3*2.89)/3.4*.093 + 5/3/3.4*.093**2, ((5.75 + 5/3*2.89)/3.4 + 2*5/3/3.4*.093)*4.2, 5/3/3.4*4.2**2, .977/4.2 - 5*.00442/45.2, 1406.25*.00442**1.5)])
# 5. examples
s = np.linspace(0, .25, 100001); print("max (psi''')^2 = %.6f = 1/108 = %.6f" % ((s*s*(1 - 4*s)).max(), 1/108)); w = 0
for _ in range(300): p = Pot(5, 7); x, z = rng.normal(size=(2, 5)); w = max(w, np.linalg.norm(p.H(x) - p.H(z))/(p.MF*nr(x - z)), np.linalg.norm(p.H(x), 2)/p.M, p.MF/(.8*p.M**1.5))
print("quotients for logistic regressions (claims <= 1): %.3f" % w)
for D in (20, 100):
    ell, th = 1/9, 1.; h = ell*D**-.25; K = max(1, int(th/h)); n = 40000; x = rng.normal(size=(n, D)); u = rng.normal(size=(n, D)); u /= nr(u, axis=1)[:, None]; W = np.zeros(n)
    for _ in range(K):
        y = x + h/2*np.sqrt(D)*u; w = -D/(D - 1)*h*y/np.sqrt(D); dl = nr(w, axis=1); e_ = w/dl[:, None]; c = (u*e_).sum(1); Z = np.cosh(dl) + c*np.sinh(dl); u = (u + (np.sinh(dl) + (np.cosh(dl) - 1)*c)[:, None]*e_)/Z[:, None]; x1 = y + h/2*np.sqrt(D)*u; W += ((x1**2).sum(1) - (x**2).sum(1))/2 + (D - 1)*np.log(Z); x = x1
    print("N(0, I), D = %d: rejection %.5f, bound %.5f" % (D, np.maximum(0, 1 - np.exp(-W)).mean(), 2.5*np.sqrt(D)*K*h**3))
# 6. tests with batches
Ph = lambda x: .5*(1 + erf(x/np.sqrt(2))); W_, S_ = np.meshgrid(np.linspace(-12, 12, 241), np.linspace(.05, 6, 120)); f = Ph(-S_/2 - W_/S_) + np.exp(-W_)*Ph(W_/S_ - S_/2); print("penalty test: detailed balance %.1e, max f_s(w) exp(w/2 + s^2/8) = %.4f" % (abs(f - np.exp(-W_)*(Ph(-S_/2 + W_/S_) + np.exp(W_)*Ph(-W_/S_ - S_/2))).max(), (f*np.exp(W_/2 + S_**2/8)).max()))
s2 = np.linspace(1e-3, 60, 100000); print("s^2 a/8 <= 1 - a for a = exp(-s^2/8):", bool((s2/8*np.exp(-s2/8) <= 1 - np.exp(-s2/8) + 1e-15).all())); bad = -9; bad2 = -9
for _ in range(100000):
    mm = np.exp(rng.normal()*2); al = rng.uniform()*min(1, mm); a = 2*al/(1 + mm); y, y1 = rng.normal(size=2); bad = max(bad, 2*al*(2 - a)*(y1 - y)**2 - 4*y*y - 4*mm*y1*y1); Dd = rng.uniform(1, 9); X = rng.uniform(0, 4*Dd); Y = rng.uniform(0, min(X, 4*Dd - X)); bad2 = max(bad2, 4*Dd*Y - 2*X*(4*Dd - X))
print("pair inequality %.1e <= 0, jump inequality %.1e <= 0" % (bad, bad2)); r = .7; print("autoregression: (1 + r)/(1 - r) = %.6f, v(4v - J)/J = %.6f" % ((1 + r)/(1 - r), (4 - 2*(1 - r))/(2*(1 - r))))
