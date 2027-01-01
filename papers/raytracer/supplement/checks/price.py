"""Checks for Sections S7 and S8: autocorrelation of the refreshed oscillator, first zero, best refresh time, variance balance, density ratio, exact cost of the mean."""
import numpy as np, sympy as sp
from scipy.linalg import expm, solve_discrete_lyapunov
from scipy.optimize import brentq
A2 = lambda g: np.array([[0, 1], [-1, -g]])
c = lambda t, g: expm(A2(g)*t)[0, 0]                  # autocorrelation of x under the Langevin equation with friction g
# 1. first positive solution of c(t) + ... : full refreshes after the duration t give the autoregression with coefficient C(t); its first zero
def first_zero(g):
    f = lambda t: c(t, g); t = 1e-3
    while f(t) > 0: t += .01
    return brentq(f, t - .01, t)
def closed(t, g):
    w = np.sqrt(complex(1 - g*g/4)); return (np.exp(-g*t/2)*(np.cos(w*t) + g/2*np.sin(w*t)/w)).real
print("closed form of the autocorrelation: %.1e" % max(abs(c(t, g) - closed(t, g)) for t in (.3, 1.1, 4.) for g in (.01, .7, 1.9, 2.6)))
print("first zeros for gamma = 0+, .3, 1:", [round(first_zero(g), 4) for g in (1e-6, .3, 1.)], "; zero 2 at gamma =", round(brentq(lambda g: first_zero(g) - 2, .1, 1.5), 3))
z0 = lambda g: (np.pi/2 + np.arcsin(g/2))/np.sqrt(1 - g*g/4); best = lambda g: 2*z0(g) - np.exp(g*z0(g)/2)   # the first zero is the best refresh time if and only if best(g) >= 0
g1 = brentq(best, 1, 1.9); print("first zero is the best refresh time up to gamma = %.4f:" % g1, all((best(g) >= 0) == (g <= g1) for g in np.linspace(.001, 1.999, 1999)))
def cost(t, g):                                       # larger cost of x_1 and x_1^2 at refreshes after the time t, divided by sigma_1^2
    C = closed(t, g); return t/(2*g)*max((1 + C)/(1 - C), (1 + C*C)/(1 - C*C))
T = np.linspace(.01, 12, 6000)
print("minimum of the cost over the time, minus its value at the first zero (zero up to 1.226, then negative):",
      [float(round(min(min(cost(t, g) for t in T), cost(z0(g), g)) - cost(z0(g), g), 6)) for g in (.01, .3, .638, 1., 1.2, 1.3, 1.6)])
# 2. Cramer-Rao: density ratio of N(theta, s^2/B) for a shift t
t, x, th, s = sp.symbols('t x theta s', positive=True)
ratio = sp.exp(-(x - th - t)**2/(2*s**2) + (x - th)**2/(2*s**2))
m2 = sp.integrate(sp.simplify(ratio**2*sp.exp(-(x - th)**2/(2*s**2))/sp.sqrt(2*sp.pi)/s), (x, -sp.oo, sp.oo)); print("E l_t^2 - exp(t^2/s^2) =", sp.simplify(m2 - sp.exp(t**2/s**2)))
# 3. exact price: linear recursion of the mean with noise, no refresh. x -> x + h/2 (v + v'), v' = lam v + bet(-(x + h v/2) + sig z)
bad = 0
for _ in range(300):
    h, gn = 10**np.random.default_rng(_).uniform(-2, -.3), 10**np.random.default_rng(_ + 999).uniform(-1, .5); sig2 = 2*gn/h
    lam, bet = np.random.default_rng(_ + 5).uniform(.2, .99), np.random.default_rng(_ + 7).uniform(.01, h)
    Jv = np.array([-bet, lam - bet*h/2]); J = np.array([np.array([1, h/2]) + h/2*Jv, Jv]); n = bet*np.sqrt(sig2)*np.array([h/2, 1])
    S = solve_discrete_lyapunov(J, np.outer(n, n)); tau = 2*np.linalg.solve(np.eye(2) - J, S)[0, 0]/S[0, 0] - 1; bad = max(bad, abs(S[0, 0]*tau/sig2 - 1))
print("R tau / sigma^2 - 1 for 300 random recursions: %.1e" % bad)
# 4. example with errors +-s1: probability that n >= 3 signs agree
print("2^(1-n) < 1/n for n = 3..60:", all(2.**(1 - n) < 1/n for n in range(3, 61)))
