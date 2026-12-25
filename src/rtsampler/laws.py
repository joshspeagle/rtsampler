# SPDX-License-Identifier: MIT
"""Closed forms that the samplers, the tests and the papers use.

Unless a function says otherwise, the target is the standard normal law in D
dimensions, the step size h is the step per coordinate, and every coordinate of
the score has independent normal errors of variance sigma^2. For batches of B
independent data this is sigma_1^2 / B with the variance sigma_1^2 of one datum.
The noise friction is gamma_n = sigma^2 h / 2. Orbital time is the number of
steps times h. The two papers that the docstrings cite are named in `rtsampler`.
"""

from collections.abc import Callable
import math

import numpy as np
import numpy.typing as npt
from scipy import optimize

# Factors (beta, f) of `cost_bounds`: for a step that satisfies the step rule
# with exact averages (False) and for the step that a warm-up finds (True). The
# first pair is in the thermostat paper. The proof there gives
# beta = (1 - q / 4)^2 and f = 1 + 3 / 16 tau (19 / 16)^2 / (1 - q / 4) with two
# numbers q and tau from the proof of the step rule. The second pair is not in
# the paper. It uses q = 17 / 15 and tau = 1.2661 from the proof of the theorem
# "Automatic step" (Online Appendix 1).
_COST_FACTORS = {False: (0.707, 1.361), True: (0.513, 1.468)}


def _root(function: Callable[[float], float], low: float, high: float) -> float:
    """Solve function(x) = 0 for x between `low` and a multiple of `high`."""
    while function(low) * function(high) > 0:
        low, high = high, 2 * high
    return float(optimize.brentq(function, low, high, xtol=1e-300, rtol=1e-15))


def _check_step(step_size: float) -> None:
    if not 0 < step_size < 2:
        raise ValueError(f"the chain is stable for 0 < h < 2: {step_size=}")


# --- Energy errors of trajectories with exact gradients ----------------------


def energy_variance(step_size: float, n_steps: int) -> float:
    """Give the variance of the energy error of one HMC trajectory, over D.

    The trajectory starts from the exact law and has K steps of the form half
    drift, kick, half drift. Such a step turns the pair
    (x, (1 - h^2 / 4)^(1/2) v) by the angle phi with cos(phi) = 1 - h^2 / 2, so
    the energy error of a coordinate is h^2 / 8 times the change of v^2. With
    q = h^4 sin(K phi)^2 / (4 (4 - h^2)) its variance is q + q^2 / 2.

    Args:
        step_size: Step h, between 0 and 2.
        n_steps: Number K of steps.

    Returns:
        Var W / D.
    """
    _check_step(step_size)
    phase = n_steps * math.acos(1 - step_size**2 / 2)
    part = step_size**4 * math.sin(phase) ** 2 / (4 * (4 - step_size**2))
    return part + part**2 / 2


def energy_profile(angle: float, dynamics: str = "constant_speed") -> float:
    """Give the limit of Var W / (D h^4) for small steps in high dimension.

    For the ray tracer it is sin(theta / sqrt(2))^2 / 18 (theorem "Limit of the
    tested chain", Online Appendix 2 of the ray tracer paper). For HMC it is
    sin(theta)^2 / 16, which is the limit of `energy_variance`.

    Args:
        angle: Length theta of the trajectory in orbital time.
        dynamics: "constant_speed" or "hamiltonian".

    Returns:
        The limit G(theta).
    """
    if dynamics == "constant_speed":
        return math.sin(angle / math.sqrt(2)) ** 2 / 18
    if dynamics == "hamiltonian":
        return math.sin(angle) ** 2 / 16
    raise ValueError(
        f'dynamics must be "constant_speed" or "hamiltonian": {dynamics=}'
    )


def acceptance_rate(variance: float) -> float:
    """Give the mean acceptance rate for a normal energy error.

    In many dimensions the energy error W of a trajectory as in `energy_profile`
    is normal with mean s^2 / 2 and variance s^2. The rate is 2 Phi(-s / 2).

    Args:
        variance: Variance s^2 of the energy error.

    Returns:
        The mean of min(1, exp(-W)).
    """
    return math.erfc(math.sqrt(variance / 8))


def jittered_correlation(mean_steps: int, phase: float) -> float:
    """Average cos(k phi) over a uniformly random number k of steps.

    This is the correlation between the ends of a trajectory with
    k = 1, ..., 2 m steps along a coordinate that turns by phi per step.

    Args:
        mean_steps: Number m, half the largest number of steps.
        phase: Angle phi per step, not a multiple of 2 pi.

    Returns:
        sin(m phi) cos((2 m + 1) phi / 2) / (2 m sin(phi / 2)).
    """
    wave = math.sin(mean_steps * phase)
    wave *= math.cos((2 * mean_steps + 1) * phase / 2)
    return wave / (2 * mean_steps * math.sin(phase / 2))


# --- Stationary variances of samplers without a Metropolis test --------------


def ray_variance(step_size: float, noise_variance: float = 0.0) -> float:
    """Give the variance of a coordinate under the ray tracer as D grows.

    It is the fixed point of the squared radius |x|^2 / D. With exact gradients
    this is delta / sinh(delta), where 2 delta tanh(delta / 2) = h^2. For small
    steps it is 1 - h^2 / 6 + sigma^2 h^2 / 12. The refreshes do not change it.
    The ray tracer paper treats full refreshes in the theorem "Variance at a
    fixed step" (Online Appendix 2), and partial or no refreshes in the theorem
    "Stationary distribution and autocorrelation times, full version" (Online
    Appendix 1).

    Args:
        step_size: Step h, between 0 and 2.
        noise_variance: Variance sigma^2 of the errors of the score.

    Returns:
        The variance R in the limit of many dimensions.
    """
    _check_step(step_size)
    if not 0 <= noise_variance < math.inf:
        raise ValueError(f"a variance cannot be negative: {noise_variance=}")

    def orbit(rapidity: float) -> float:
        """Mean square per dimension of the midpoints of the orbit."""
        slope = math.tanh(rapidity / 2)
        ratio = step_size**2 / (2 * rapidity)
        return rapidity / 2 * (1 / slope - ratio) / (1 - ratio * slope)

    def mismatch(rapidity: float) -> float:
        return (rapidity / step_size) ** 2 - orbit(rapidity) - noise_variance

    # The kick of a midpoint score s has the rapidity h |s| / sqrt(D).
    guess = step_size * math.sqrt(1 + noise_variance)
    rapidity = _root(mismatch, guess / 2, guess)
    return orbit(rapidity) - step_size**2 / 4


def noise_excess(step_size: float, noise_variance: float, dim: int) -> float:
    """Predict the excess variance that score noise gives the ray tracer.

    See the theorem "Weak noise" of the ray tracer paper.

    Args:
        step_size: Step h.
        noise_variance: Variance sigma^2 of the errors of the score.
        dim: Number D of dimensions, at least 2.

    Returns:
        The leading term eta = D / (D - 1) sigma^2 h^2 / 12.
    """
    return dim / (dim - 1) * noise_variance * step_size**2 / 12


def hmc_variance(
    step_size: float, n_steps: int, noise_variance: float = 0.0
) -> float:
    """Give the variance of a coordinate under HMC without a Metropolis test.

    A trajectory has K steps of the form half drift, kick, half drift with new
    noise in every kick. With cos(phi) = 1 - h^2 / 2 the ends have the variance

        1 - h^2 / 4 + sigma^2 h^2 (K / 2 - sin(2 K phi) / (4 sin(phi)))
                                   / sin(K phi)^2.

    For small steps the noise term is H(theta) sigma^2 h, see `hmc_heating`.
    This is part (ii) of the theorem "Other samplers, full version" (Online
    Appendix 1 of the ray tracer paper).

    Args:
        step_size: Step h, between 0 and 2.
        n_steps: Number K of steps. K phi must not be a multiple of pi.
        noise_variance: Variance sigma^2 of the errors of the score.

    Returns:
        The stationary variance.
    """
    _check_step(step_size)
    phase = math.acos(1 - step_size**2 / 2)
    kicks = n_steps / 2 - math.sin(2 * n_steps * phase) / (4 * math.sin(phase))
    heating = step_size**2 * kicks / math.sin(n_steps * phase) ** 2
    return 1 - step_size**2 / 4 + noise_variance * heating


def hmc_heating(angle: float) -> float:
    """Give the coefficient of sigma^2 h in the variance of noisy HMC.

    Args:
        angle: Length theta of the trajectory in orbital time, not a multiple
            of pi.

    Returns:
        H(theta) = (2 theta - sin(2 theta)) / (4 sin(theta)^2).
    """
    return (2 * angle - math.sin(2 * angle)) / (4 * math.sin(angle) ** 2)


def sgld_variance(step_size: float, noise_variance: float) -> float:
    """Give the variance of a coordinate under stochastic gradient Langevin.

    A step moves by h^2 / 2 times the noisy score and adds a normal error of
    variance h^2. This is part (i) of the theorem "Other samplers, full version"
    (Online Appendix 1 of the ray tracer paper).

    Args:
        step_size: Step h, between 0 and 2.
        noise_variance: Variance sigma^2 of the errors of the score.

    Returns:
        (4 + sigma^2 h^2) / (4 - h^2).
    """
    _check_step(step_size)
    square = step_size**2
    return (4 + noise_variance * square) / (4 - square)


def sghmc_variance(
    step_size: float,
    friction: float,
    noise_variance: float,
    added_noise: float,
) -> float:
    """Give the variance of a coordinate under stochastic gradient HMC.

    A step is a half drift, v <- (1 - gamma h) v + h (noisy score) + noise of
    variance Q_0, and a half drift. The recorded positions between the steps
    have the variance (sigma^2 h^2 + Q_0) / (2 gamma h). With Q_0 = 2 gamma h
    this is 1 + gamma_n / gamma. See part (iii) of the theorem "Other samplers,
    full version" (Online Appendix 1 of the ray tracer paper), which calls these
    positions the midpoints.

    Args:
        step_size: Step h.
        friction: Friction gamma.
        noise_variance: Variance sigma^2 of the errors of the score.
        added_noise: Variance Q_0 of the noise added in each step.

    Returns:
        The stationary variance.

    Raises:
        ValueError: Unless h^2 + 2 gamma h < 4. The chain is not stable then.
    """
    if not (step_size > 0 and friction > 0):
        raise ValueError(f"both must be positive: {step_size=}, {friction=}")
    if not step_size**2 + 2 * friction * step_size < 4:
        raise ValueError(
            "the chain is stable only if step_size^2 + 2 friction step_size "
            f"< 4: {step_size=}, {friction=}"
        )
    total = noise_variance * step_size**2 + added_noise
    return total / (2 * friction * step_size)


def sgnht_variance(
    step_size: float, noise_variance: float, diffusion: float
) -> float:
    """Give the variance of a coordinate under the Nose-Hoover thermostat.

    The step of `baselines.sgnht` is symmetric: kick, half drift, friction with
    its noise, half drift. In many dimensions the friction xi is constant, and
    the average of v^2 before and after the friction is 1. In the stationary law
    of this linear step v^2 is then 1 + d on average before the friction and
    1 - d after it, with d = 2 h^2 sigma^2 / (4 - h^2). The friction turns the
    first number into the second one if

        A / xi + d / tanh(xi h) = 1,

    and the recorded positions have the variance 1 - d tanh(xi h / 2) / 2. The
    papers do not contain this formula.

    Args:
        step_size: Step h, between 0 and 2.
        noise_variance: Variance sigma^2 of the errors of the score.
        diffusion: Rate A of the added noise, whose variance is 2 A h per step.

    Returns:
        The stationary variance in the limit of many dimensions.

    Raises:
        ValueError: If 2 h^2 sigma^2 >= 4 - h^2. No friction can then cool the
            velocities to the variance 1.
    """
    _check_step(step_size)
    if not diffusion > 0:
        raise ValueError(f"the added noise must be positive: {diffusion=}")
    change = 2 * step_size**2 * noise_variance / (4 - step_size**2)
    if not change < 1:
        raise ValueError(
            f"no friction balances this noise: {step_size=}, {noise_variance=}"
        )

    def mismatch(friction: float) -> float:
        return (
            diffusion / friction + change / math.tanh(friction * step_size) - 1
        )

    friction = _root(mismatch, diffusion, 2 * diffusion)
    return 1 - change * math.tanh(friction * step_size / 2) / 2


def thermostat_variance(precision: float, step_size: float) -> float:
    """Give the variance under the directional thermostat without noise.

    With exact gradients on a normal target the variance along an eigenvector of
    the precision is too small by h^2 / 4, for every refresh friction. This is
    in part (iii) of the theorem "Bias at a given step" (Online Appendix 2 of
    the thermostat paper).

    Args:
        precision: Eigenvalue m of the precision of the target.
        step_size: Step h with m h^2 < 4.

    Returns:
        1 / m - h^2 / 4.
    """
    if not 0 < precision * step_size**2 < 4:
        raise ValueError(
            f"need 0 < precision step_size^2 < 4: {precision=}, {step_size=}"
        )
    return 1 / precision - step_size**2 / 4


# --- Temperatures, refreshes and costs of the noisy ray tracer ---------------


def amplification(
    noise_friction: float,
    refresh_friction: float = 0.0,
    angle: float | None = None,
) -> float:
    """Tell how much of the anisotropy of the noise reaches the variances.

    If the noise variance along a direction is 1 + alpha times its average,
    then the variance of the position there is 1 + alpha Y. See the proposition
    "Temperatures of the coordinates" of the ray tracer paper, and for full
    refreshes the proposition "Temperatures with full refreshes" in its Online
    Appendix 2.

    Args:
        noise_friction: Friction gamma_n of the noise, positive.
        refresh_friction: Friction gamma_r of a partial refresh in every step.
        angle: Orbital time between full refreshes, if there are any. Then
            `refresh_friction` must be 0.

    Returns:
        Y = gamma_n / (gamma_n + gamma_r) without full refreshes. With them
        Y = (1 - a^2 - b^2) / (1 - a^2), where (a, b) is the first column of
        exp(angle ((0, 1), (-1, -gamma_n))).
    """
    if not (noise_friction > 0 and refresh_friction >= 0):
        raise ValueError(
            "need a positive noise friction and no negative refresh friction: "
            f"{noise_friction=}, {refresh_friction=}"
        )
    if angle is None:
        return noise_friction / (noise_friction + refresh_friction)
    if refresh_friction or not 0 < noise_friction < 2:
        raise ValueError(
            "full refreshes need refresh_friction = 0 and noise_friction < 2: "
            f"{noise_friction=}, {refresh_friction=}"
        )
    rate = math.sqrt(1 - noise_friction**2 / 4)
    decay = math.exp(-noise_friction * angle / 2)
    momentum = -decay * math.sin(rate * angle) / rate
    position = decay * math.cos(rate * angle) - noise_friction * momentum / 2
    return 1 - momentum**2 / (1 - position**2)


def temperature(
    noise_share: float, noise_friction: float, refresh_friction: float = 0.0
) -> float:
    """Give the variance along a direction under anisotropic noise.

    See the proposition "Temperatures of the coordinates" of the ray tracer
    paper.

    Args:
        noise_share: Noise variance C along the direction over its average.
        noise_friction: Friction gamma_n of the average noise.
        refresh_friction: Friction gamma_r of the partial refreshes.

    Returns:
        (gamma_r + gamma_n C) / (gamma_r + gamma_n).
    """
    share = amplification(noise_friction, refresh_friction)
    return 1 + (noise_share - 1) * share


def autocorrelation_times(friction: float) -> tuple[float, float]:
    """Give the autocorrelation times of x and x^2 in orbital time.

    See the proposition "Variance and autocorrelation times" of the ray tracer
    paper.

    Args:
        friction: Total friction gamma of noise and refreshes.

    Returns:
        2 gamma and (1 + gamma^2) / gamma.
    """
    return 2 * friction, (1 + friction**2) / friction


def refresh_angle(noise_friction: float) -> float:
    """Give the orbital time after which a coordinate has forgotten its start.

    Full refreshes at the first zero of the autocorrelation function of x make
    the recorded positions uncorrelated. See the proposition "Full refreshes"
    (Online Appendix 1 of the ray tracer paper).

    Args:
        noise_friction: Friction gamma of the noise, 0 <= gamma < 2.

    Returns:
        (pi - arctan(2 omega / gamma)) / omega with
        omega = (1 - gamma^2 / 4)^(1/2). It is pi / 2 without noise.
    """
    if not 0 <= noise_friction < 2:
        raise ValueError(f"need 0 <= noise_friction < 2: {noise_friction=}")
    rate = math.sqrt(1 - noise_friction**2 / 4)
    return (math.pi - math.atan2(2 * rate, noise_friction)) / rate


def refresh_strength(friction: float, step_size: float, dim: int) -> float:
    """Convert a friction into the strength of a partial refresh.

    Args:
        friction: Friction gamma_r that a refresh after every step should give.
        step_size: Step h per coordinate.
        dim: Number D of parameters.

    Returns:
        nu = (2 gamma_r h / D)^(1/2) for `kicks.partial_refresh`. The refresh
        then keeps about the part 1 - gamma_r h of the velocity on average.
    """
    return math.sqrt(2 * friction * step_size / dim)


# Friction above which partial refreshes are cheaper than full ones if all
# posterior standard deviations are 1: there `refresh_angle` is 2 (proposition
# "Full refreshes", Online Appendix 1 of the ray tracer paper).
CROSSOVER = _root(lambda friction: refresh_angle(friction) - 2, 0.5, 0.7)


def sampling_cost(noise_friction: float, refresh: str) -> float:
    """Give the cost of an effective sample of the worse of x and x^2.

    See the proposition "Partial refreshes" of the ray tracer paper, and for
    full refreshes the proposition "Full refreshes" in its Online Appendix 1.
    The unit is the noise variance sigma_1^2 of one datum, in datum-gradients.
    No sampler that sees only noisy scores needs less than one unit for x
    (theorem "A lower bound for the cost" of the same paper).

    Args:
        noise_friction: Friction gamma_n of the noise, positive.
        refresh: "none", "partial" (in every step, up to a total friction of 1)
            or "full" (at `refresh_angle`).

    Returns:
        max(1, (1 + gamma_n^-2) / 2), 1 / gamma_n or
        refresh_angle(gamma_n) / (2 gamma_n).
    """
    if not noise_friction > 0:
        raise ValueError(f"the friction must be positive: {noise_friction=}")
    if refresh == "none":
        return max(1.0, (1 + noise_friction**-2) / 2)
    if refresh == "partial" and noise_friction <= 1:
        return 1 / noise_friction
    if refresh == "full":
        return refresh_angle(noise_friction) / (2 * noise_friction)
    raise ValueError(
        'refresh must be "none", "partial" (for a friction of at most 1) or '
        f'"full": {refresh=}, {noise_friction=}'
    )


def cost_bounds(
    direction: npt.ArrayLike,
    precision: npt.ArrayLike,
    noise_covariance: npt.ArrayLike,
    *,
    step_size: float,
    friction: float,
    batch_size: int,
    from_warm_up: bool = True,
) -> tuple[float, float]:
    """Bound the cost of an effective sample of the directional thermostat.

    See the theorem "Cost of the directional thermostat" of the thermostat
    paper, for a normal target with the precision H and errors with the
    covariance S of one score. Let u = H^-1 w for the direction w. The cost of
    w . x is between c + beta r and f c + r, where c = u'Su / (w . u) is the
    part of the score noise and r = 4 B h^-2 tanh(gamma h / 2) |u|^2 / (w . u)
    the part of the refresh.

    Args:
        direction: Vector w, shape (D,).
        precision: Matrix H, shape (D, D).
        noise_covariance: Matrix S, shape (D, D).
        step_size: Step h.
        friction: Refresh friction gamma.
        batch_size: Number B of data in a batch.
        from_warm_up: Whether the warm-up has found the step. Then
            (beta, f) = (0.513, 1.468), which follows from the proof of the
            theorem. Otherwise the step satisfies the step rule with exact
            averages, and the numbers of the theorem are (0.707, 1.361).

    Returns:
        Lower and upper bound in datum-gradients.
    """
    low, high = _COST_FACTORS[from_warm_up]
    along = np.asarray(direction, dtype=np.float64)
    moved = np.linalg.solve(np.asarray(precision, dtype=np.float64), along)
    variance = float(along @ moved)
    noise = float(moved @ np.asarray(noise_covariance) @ moved) / variance
    level = 4 * batch_size * math.tanh(friction * step_size / 2) / step_size**2
    refresh = level * float(moved @ moved) / variance
    return noise + low * refresh, high * noise + refresh
