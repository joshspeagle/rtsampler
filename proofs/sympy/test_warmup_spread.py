"""The number kappa of thm:warm-up for errors along one direction, and the cost factors of its part (iii).

Setting of the text after thm:warm-up: normal errors along one direction, batches of B draws. With the noise variance
z = h^2 sigma^2 / B of one kick, the eigenvalue of one half is h^2 lambda_a = (z / k) Y with Y chi-square, k = B/2 - 1.
At h_+ either z = 8/15 (first condition) or E (h^2 lambda_a - 3/2)_+ = (4/3) 0.41 tanh(gamma h_+ / 2) (second condition).

Monotonicity. Let G1(u) = E (Y - u)_+ and G2(u) = E (Y - u)_+^2.
(a) E (z Y / k - 3/2)_+ increases with z. So h_+ is an increasing function of z while the second condition limits the step,
    and the first condition limits it exactly for h_+ >= h_star(B), where both are equalities.
(b) The derivative of log(G2 / G1^2) is 2 (P(Y > u) G2 - G1^2) / (G1 G2), which is not negative by the Cauchy-Schwarz
    inequality. So kappa = (G2 / G1^2 + 1) / 2 at u = 3 k / (2 z) does not increase with z, and hence not with h_+.
(c) Y / k is the mean of k independent squares of normal variables, and the mean of k + 1 of them is the conditional
    expectation of the mean of k of them. By Jensen's inequality E (z Y / k - 3/2)_+ does not increase with k, so h_star(B)
    does not increase with B.
The values at the ends of a range of h_+ therefore bound kappa on the range, and h_star(16) bounds h_star(B) for B >= 16.
"""

import itertools

import mpmath as mp

mp.mp.dps = 30
CUT, ZMAX, EXC, GAMMA = mp.mpf(3) / 2, mp.mpf(8) / 15, mp.mpf(4) / 3 * mp.mpf("0.41"), mp.mpf("0.7")


def tail(k, t):
    """P(Y > t) for a chi-square variable Y with k degrees of freedom."""
    return mp.gammainc(mp.mpf(k) / 2, t / 2, mp.inf, regularized=True)


def excess(B, z):
    """First and second moment of (h^2 lambda_a - 3/2)_+ at the noise variance z."""
    k = B // 2 - 1
    a = mp.mpf(z) / k
    p0, p2, p4 = (tail(k + j, CUT / a) for j in (0, 2, 4))
    return a * k * p2 - CUT * p0, a**2 * k * (k + 2) * p4 - 2 * a * CUT * k * p2 + CUT**2 * p0


def step(B, z):
    """h_+ if the second condition limits the step at the noise variance z."""
    return 2 / GAMMA * mp.atanh(excess(B, z)[0] / EXC)


def spread(B, z):
    """kappa for the mean of the two halves if the second condition limits the step."""
    m1, m2 = excess(B, z)
    return (m2 / m1**2 + 1) / 2


def noise(B, h):
    """The noise variance at h_+ = h if the second condition limits the step."""
    return mp.findroot(lambda z: step(B, z) - h, (mp.mpf("0.05"), ZMAX), solver="illinois", maxsteps=200, tol=1e-24)


def test_moments_of_the_excess():
    for B, z in ((4, 0.2), (8, 0.3), (16, 0.5)):
        k, a = B // 2 - 1, mp.mpf(z) / (B // 2 - 1)
        pdf = lambda y: y ** (mp.mpf(k) / 2 - 1) * mp.exp(-y / 2) / (2 ** (mp.mpf(k) / 2) * mp.gamma(mp.mpf(k) / 2))
        for power, value in zip((1, 2), excess(B, z)):
            grid = [CUT / a, CUT / a + 10, CUT / a + 40, CUT / a + 160, mp.inf]
            assert mp.almosteq(mp.quad(lambda y: (a * y - CUT) ** power * pdf(y), grid), value, 1e-15)


def test_first_condition_gives_a_small_kappa():
    # kappa = 1 + 2/(B-2): the variance of Y is 2 k, and the mean of two halves has half the variance of one.
    for B in (4, 8, 16, 30):
        k = B // 2 - 1
        assert mp.mpf(2 * k) / k**2 == mp.mpf(4) / (B - 2)  # Var(lambda_1) / E(lambda_1)^2
        assert 1 + mp.mpf(2 * k) / k**2 / 2 == 1 + mp.mpf(2) / (B - 2)
    # The law on 0, +-sqrt(3) with the probabilities 2/3, 1/6, 1/6 has the same first four moments: all batches of 4 and 6.
    law = [(mp.mpf(2) / 3, mp.mpf(0)), (mp.mpf(1) / 6, mp.sqrt(3)), (mp.mpf(1) / 6, -mp.sqrt(3))]
    for n in (2, 3):
        halves = []
        for draw in itertools.product(law, repeat=n):
            mean = sum(a for _, a in draw) / n
            halves.append((mp.fprod(p for p, _ in draw), sum((a - mean) ** 2 for _, a in draw) / (2 * n * (n - 1))))
        m1 = sum(p * v for p, v in halves)
        m2 = sum(p * q * ((v + w) / 2) ** 2 for (p, v), (q, w) in itertools.product(halves, repeat=2))
        assert mp.almosteq(m1, mp.mpf(1) / (2 * n), 1e-25)
        assert mp.almosteq(m2 / m1**2, 1 + mp.mpf(2) / (2 * n - 2), 1e-25)


def test_which_condition_limits_the_step():
    star = [step(B, ZMAX) for B in range(4, 66, 2)]
    print({4 + 2 * j: mp.nstr(star[j], 5) for j in (0, 2, 6, 13)})
    assert star[0] > mp.mpf("0.4")
    assert star[6] < mp.mpf("0.01")
    assert all(a > b for a, b in zip(star, star[1:]))


def test_range_of_kappa_for_batches_of_four():
    ends = [noise(4, mp.mpf(h)) for h in ("0.005", "0.4")]
    values = [spread(4, z) for z in ends]
    print([mp.nstr(v, 6) for v in ends + values])
    assert 333 < values[0] < 334 and 12 < values[1] < mp.mpf("12.5")
    grid = [ends[0] + (ends[1] - ends[0]) * j / 400 for j in range(401)]
    steps, kappas = [step(4, z) for z in grid], [spread(4, z) for z in grid]
    assert all(a < b for a, b in zip(steps, steps[1:])) and all(a > b for a, b in zip(kappas, kappas[1:]))


def bound(kappa, R):
    return mp.exp(-mp.mpf(R) / (32 * kappa - 29))


def test_probability_with_the_default():
    assert bound(9, 1000) < mp.mpf("0.0212") and mp.mpf("3.7e-6") * mp.sqrt(7 * 10**6) < mp.mpf("0.0098")
    assert bound(mp.mpf(8) / 7, 1000) < mp.mpf("1e-57")
    low, high = (bound(spread(4, noise(4, mp.mpf(h))), 1000) for h in ("0.4", "0.005"))
    print(mp.nstr(low, 4), mp.nstr(high, 4))
    assert mp.mpf("0.06") < low < mp.mpf("0.07") and high > mp.mpf("0.9")


def factors(z, g, r):
    """The factors of the variances, of the velocity and of the cost law in pf:warm-up."""
    u = 1 - (mp.mpf(19) / 16 * z + g) / 4
    tau = max(1 / (mp.mpf("1.1875") - mp.mpf("0.2645") / u), 1 + r / (4 * u**2))
    return min(u, mp.mpf("0.94")), tau, tau / u, u**2, 1 + mp.mpf(1083) / 4096 * tau / u


def test_factors():
    old = factors(mp.mpf("0.4"), mp.mpf("0.16"), mp.mpf("0.41"))
    new = factors(ZMAX, mp.mpf(1) / 2, EXC)
    print([mp.nstr(v, 6) for v in old + new])
    assert old[0] >= 0.841 and old[1] <= 1.146 and old[2] <= 1.363 and old[3] >= 0.707 and old[4] <= 1.361
    assert new[0] >= 0.716 and new[1] <= 1.267 and new[2] <= 1.767 and new[3] >= 0.513 and new[4] <= 1.468


def chain(h, z, curv, B=4):
    """Stationary moments and cost of the algorithm in one dimension with the law on three points, by enumeration.

    The target is N(0, 1/curv) and the noise variance of one kick is z. Returns the second moments of x and v in units of the
    target, the cost of an effective sample of x, c_Sigma1 and lambda_r c_I.
    """
    n, sigma = B // 2, mp.sqrt(z * B) / h
    c = mp.exp(-GAMMA * h)
    halves = {}
    for draw in itertools.product([(mp.mpf(2) / 3, 0), (mp.mpf(1) / 6, 1), (mp.mpf(1) / 6, -1)], repeat=n):
        a = [mp.sqrt(3) * sigma * s for _, s in draw]
        mean = sum(a) / n
        key = (min(h**2 * sum((v - mean) ** 2 for v in a) / (2 * n * (n - 1)), CUT), mean)
        halves[key] = halves.get(key, 0) + mp.fprod(p for p, _ in draw)
    M, S2, N = mp.zeros(2), mp.zeros(3), mp.zeros(3, 1)
    for ((x1, m1), p), ((x2, m2), q) in itertools.product(halves.items(), repeat=2):
        damp, err = 1 - (x1 + x2) / 4 - (x1 - x2) ** 2 / 32, (m1 + m2) / 2
        # v1 = damp v - h curv (x + h v / 2) + h err, x1 = x + h v / 2 + h v1 / 2, then v2 = c v1 + refresh
        vx, vv = -h * curv, damp - h**2 * curv / 2
        T = mp.matrix([[1 + h * vx / 2, h / 2 + h * vv / 2], [c * vx, c * vv]])
        nu = (h**2 * err / 2, c * h * err)
        M += p * q * T
        for i, (r, s) in enumerate(((0, 0), (0, 1), (1, 1))):
            S2[i, 0] += p * q * T[r, 0] * T[s, 0]
            S2[i, 1] += p * q * (T[r, 0] * T[s, 1] + T[r, 1] * T[s, 0])
            S2[i, 2] += p * q * T[r, 1] * T[s, 1]
            N[i] += p * q * nu[r] * nu[s]
    N[2] += 1 - c**2
    xx, xv, vv = mp.lu_solve(mp.eye(3) - S2, N)
    cov = mp.matrix([[xx, xv], [xv, vv]])
    total = (mp.inverse(mp.eye(2) - M) * cov)[0, 0]  # sum over j >= 0 of Cov(x_j, x_0)
    return curv * xx, vv, B * curv * (2 * total - xx), sigma**2 / curv, 4 * B / h**2 * mp.tanh(GAMMA * h / 2) / curv


def relaxed(h):
    """The largest noise variance for which the law on three points satisfies both relaxed conditions at h with B = 4."""
    # h^2 lambda_a = 3 z |s1 - s2|^2 / 2 for the signs s1, s2 in {0, 1, -1}: the values are 0, 3 z / 2 and 6 z.
    mean = lambda z: mp.mpf(4) / 9 * max(3 * z / 2 - CUT, 0) + mp.mpf(1) / 18 * max(6 * z - CUT, 0)
    lim = EXC * mp.tanh(GAMMA * h / 2)
    return ZMAX if mean(ZMAX) <= lim else (18 * lim + CUT) / 6


def test_bounds_hold_at_the_largest_step():
    # thm:warm-up (i) and (iii) in one dimension, at the largest steps that the event allows, with exact expectations.
    for h in ("0.4", "0.1", "0.01", "0.001"):
        for g in ("0.5", "0.16", "0.01", "0.0001"):
            x2, v2, cost, noise_part, refresh = chain(mp.mpf(h), relaxed(mp.mpf(h)), mp.mpf(g) / mp.mpf(h) ** 2)
            print(h, g, *(mp.nstr(v, 5) for v in (x2, v2, (cost - refresh) / noise_part, (cost - noise_part) / refresh)))
            assert 0.716 <= x2 <= 1.267 and 0.716 <= v2 <= 1.767
            assert noise_part + 0.513 * refresh <= cost <= 1.468 * noise_part + refresh
