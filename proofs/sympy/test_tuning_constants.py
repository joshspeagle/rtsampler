"""Printed constants of prop:tuning and prop:penalty, and score rescaling (prop:detemper)."""

import mpmath as mp
import sympy as sp

mp.mp.dps = 30


def _root(c, start):
    """Root of c Phi(-w/2) = w phi(w/2)."""
    return mp.findroot(lambda w: c * mp.ncdf(-w / 2) - w * mp.npdf(w / 2), start)


def test_tuning_constants():
    # Every printed digit of prop:tuning.
    w = _root(1, 0.9)
    acc = 2 * mp.ncdf(-w / 2)
    for value, printed, digits in [
        (w, "0.9040256", 7), (w**2, "0.8172623", 7), (acc, "0.6512598", 7),
        (18 * w**2, "14.7107", 4), (16 * w**2, "13.0762", 4),
        (2 * acc * mp.sqrt(w), "1.238439", 6),
    ]:
        assert abs(value - mp.mpf(printed)) <= mp.mpf(10) ** -digits / 2


def test_penalty_constants():
    # sup 2 t^2 Phi(-t/2) and the cost constant 4 / sup.
    w = _root(4, 2.4)
    kappa = 2 * w**2 * mp.ncdf(-w / 2)
    for value, printed, digits in [
        (w, "2.381202", 6), (kappa, "1.325733", 6), (4 / kappa, "3.0172", 4),
    ]:
        assert abs(value - mp.mpf(printed)) <= mp.mpf(10) ** -digits / 2
    # The paper prints the lower bound rounded down.
    assert mp.mpf("3.0171") < 4 / kappa < mp.mpf("3.0172")


def test_rescaled_chain_is_a_rescaled_step():
    # prop:detemper(ii): y = sqrt(r) x turns kicks c h r (-x + sigma z) on N(0, I)
    # into kicks c h' (-y + sigma' z) with h' = sqrt(r) h, sigma' = sqrt(r) sigma.
    r, h, c, sig, x, z, u = sp.symbols("r h c sigma x z u", positive=True)
    h2, sig2, y = sp.sqrt(r) * h, sp.sqrt(r) * sig, sp.sqrt(r) * x
    assert sp.simplify(c * h * r * (-x + sig * z) - c * h2 * (-y + sig2 * z)) == 0
    assert sp.simplify(sp.sqrt(r) * (x + h * u) - (y + h2 * u)) == 0


def test_rescaling_cancels_leading_noise_bias():
    # prop:detemper(ii): E_pi f(x / sqrt r) + eta' Cov(f(x / sqrt r), L) = E_pi f + O(eta^2)
    # with r = 1 + eta and eta' = r^2 eta, for f = exp(t.x) with |t|^2 = tau.
    eta, tau, a = sp.symbols("eta tau a", positive=True)
    r = 1 + eta
    # For g = exp(sqrt(a) t.x): E g = exp(a tau / 2) and Cov(g, |x|^2 / 2) = (a tau / 2) E g.
    mean = sp.exp(a * tau / 2)
    total = (mean + r**2 * eta * a * tau / 2 * mean).subs(a, 1 / r)
    assert sp.simplify(sp.diff(total, eta).subs(eta, 0)) == 0
    assert sp.simplify(total.subs(eta, 0) - sp.exp(tau / 2)) == 0
