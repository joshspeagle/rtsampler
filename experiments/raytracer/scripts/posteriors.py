"""The posteriors of the comparison with exact gradients.

All data are part of installed packages: scikit-learn, statsmodels, and the
README of NumPyro for the eight schools. The normal and the curved target follow
the definitions in the benchmark of Robnik, Cohn-Gordon and Seljak (2025).
"""

from __future__ import annotations

from collections.abc import Callable
import math
import pathlib
from typing import NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
import problems
from rtsampler import core
from rtsampler.models import regression
from scipy import stats
from sklearn import datasets
import statsmodels.api as sm

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"


class Moments(NamedTuple):
    """Moments of the single coordinates of a posterior.

    Attributes:
        mean: Means m, shape (D,).
        variance: Variances V, shape (D,).
        spread: Variances of the squares (x - m)^2, shape (D,). This is 2 V^2
            for a normal law.
        error: Standard errors of the variances V, shape (D,), 0 for exact ones.
    """

    mean: np.ndarray
    variance: np.ndarray
    spread: np.ndarray
    error: np.ndarray


class Posterior(NamedTuple):
    """A posterior and what is known about it.

    Attributes:
        label: Name for the figure.
        model: The posterior.
        moments: Exact moments, or None.
    """

    label: str
    model: core.Model
    moments: Moments | None


def _normal_moments(mean: np.ndarray, covariance: np.ndarray) -> Moments:
    variance = np.diag(covariance)
    exact = np.zeros(len(variance))
    return Moments(np.asarray(mean), variance, 2 * variance**2, exact)


def normal(condition: float) -> Posterior:
    """Build a normal target in 100 dimensions.

    The variances along the principal axes go from 1 to the given number in
    equal steps of the logarithm, and the axes have random directions.
    """
    dim = 100
    rng = np.random.default_rng(9000)
    axes = np.linalg.qr(rng.standard_normal((dim, dim)))[0]
    variances = np.geomspace(1.0, condition, dim)
    precision = jnp.asarray((axes / variances) @ axes.T)
    model = core.Model(dim, 1, lambda x: x @ precision @ x / 2, None)
    covariance = (axes * variances) @ axes.T
    return Posterior(
        f"normal, condition number {condition:.0f}",
        model,
        _normal_moments(np.zeros(dim), covariance),
    )


def curved() -> Posterior:
    """Build 18 independent pairs with x ~ N(1, 1) and y ~ N(x^2, 0.1)."""

    def loss(position: jax.Array) -> jax.Array:
        x, y = position.reshape(2, 18)
        return jnp.sum((x - 1) ** 2 / 2 + (y - x**2) ** 2 / 0.2)

    # Moments of y by Gauss-Hermite quadrature in x. The rule with 20 points is
    # exact for polynomials up to the degree 39.
    nodes, weights = np.polynomial.hermite_e.hermegauss(20)
    weights = weights / weights.sum()
    shift = (nodes + 1) ** 2 - 2.0
    variance = weights @ shift**2 + 0.1
    fourth = weights @ shift**4 + 6 * 0.1 * (weights @ shift**2) + 3 * 0.1**2
    pairs = np.array([[1.0, 1.0, 2.0], [2.0, variance, fourth - variance**2]])
    moments = Moments(*np.repeat(pairs, 18, axis=0).T, error=np.zeros(36))
    return Posterior("curved", core.Model(36, 1, loss, None), moments)


def diabetes() -> Posterior:
    """Linear regression, 442 patients and 11 coefficients."""
    found = problems.diabetes()
    moments = _normal_moments(found.mean, found.covariance)
    return Posterior("linear regression, diabetes", found.model, moments)


def housing() -> Posterior:
    """Regression with Student errors, 20,640 districts, 9 coefficients."""
    model = problems.housing_student().model
    return Posterior("Student regression, housing", model, None)


def cancer() -> Posterior:
    """Logistic regression, 569 patients and 31 coefficients."""
    model = problems.breast_cancer().model
    return Posterior("logistic regression, cancer", model, None)


def digits() -> Posterior:
    """Logistic regression, odd against even digits, 1,797 images, D = 62."""
    data = datasets.load_digits()
    features = problems.standardize(data.data)
    model = regression.logistic(features, (data.target % 2).astype(float))
    return Posterior("logistic regression, digits", model, None)


def schools() -> Posterior:
    """Effects of coaching in eight schools (Rubin, 1981), non-centered.

    The effect of school j is m + t z_j with z_j ~ N(0, 1), m ~ N(0, 5^2), and a
    half-Cauchy prior of scale 5 for t. The parameters are (m / 5, log t, z).
    """
    effects = jnp.array([28.0, 8.0, -3.0, 7.0, -1.0, 1.0, 18.0, 12.0])
    errors = jnp.array([15.0, 10.0, 16.0, 11.0, 9.0, 11.0, 10.0, 18.0])

    def loss(position: jax.Array) -> jax.Array:
        mean, log_scale, z = position[0], position[1], position[2:]
        scale = jnp.exp(log_scale)
        misfit = (effects - 5 * mean - scale * z) / errors
        prior = jnp.log1p((scale / 5) ** 2) - log_scale
        return (misfit @ misfit + mean**2 + z @ z) / 2 + prior

    return Posterior("eight schools", core.Model(10, 8, loss, None), None)


def survey_data() -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Read 1,000 random answers of the survey on marriages (Fair, 1978).

    Returns:
        Four standardized covariates with a column of ones, shape (1000, 5), the
        levels of four factors, shape (1000, 4), and whether the person told of
        an affair, shape (1000,).
    """
    table = sm.datasets.fair.load_pandas().data
    chosen = np.random.default_rng(9000).choice(len(table), 1000, replace=False)
    table = table.iloc[np.sort(chosen)]
    numbers = ["rate_marriage", "age", "yrs_married", "children"]
    factors = ["religious", "educ", "occupation", "occupation_husb"]
    levels = [
        np.unique(table[name], return_inverse=True)[1] for name in factors
    ]
    features = problems.standardize(table[numbers].to_numpy())
    labels = (table["affairs"] > 0).to_numpy(np.float64)
    return features, np.column_stack(levels), labels


def survey() -> Posterior:
    """Logistic regression with four crossed random effects, D = 31.

    Religion, education, and the occupations of both partners shift the
    intercept. This is `hierarchical.logistic` of the package, non-centered with
    log scales of N(-1, 0.5^2), but with a dense matrix for the levels, which is
    faster for many chains on a CPU.
    """
    features, levels, labels = survey_data()
    n_levels = levels.max(0) + 1
    columns = [np.eye(n)[column] for n, column in zip(n_levels, levels.T)]
    design = jnp.asarray(np.hstack([features, *columns]))
    factor = np.repeat(np.arange(4), n_levels)
    responses = jnp.asarray(labels)

    def loss(position: jax.Array) -> jax.Array:
        mean, log_scales, z = jnp.split(position, [5, 9])
        shifts = jnp.exp(-1.0 + 0.5 * log_scales)[factor] * z
        predictor = design @ jnp.concatenate([mean, shifts])
        misfit = jnp.sum(jax.nn.softplus(predictor) - responses * predictor)
        return misfit + position @ position / 2

    dim = 9 + int(n_levels.sum())
    model = core.Model(dim, len(labels), loss, None)
    return Posterior("random effects, survey", model, None)


ALL: dict[str, Callable[[], Posterior]] = {
    "isotropic": lambda: normal(1.0),
    "normal": lambda: normal(100.0),
    "curved": curved,
    "diabetes": diabetes,
    "housing": housing,
    "cancer": cancer,
    "digits": digits,
    "schools": schools,
    "survey": survey,
}


def moments(name: str) -> Moments:
    """Return the exact moments of a posterior or pool its two references.

    A reference counts with its effective number of squares (x - m)^2.
    """
    exact = ALL[name]().moments
    if exact is not None:
        return exact
    runs = []
    for part in ("reference", "second"):
        with np.load(DATA / f"exact_gradients_{part}_{name}.npz") as stored:
            runs.append(dict(stored))

    def average(key: str) -> np.ndarray:
        return np.average([run[key] for run in runs], axis=0, weights=counts)

    counts = np.array([run["effective_squares"] for run in runs])
    mean, spread = average("mean"), average("spread")
    for run in runs:
        run["about_mean"] = run["variance"] + (run["mean"] - mean) ** 2
    error = np.sqrt(spread / counts.sum(0))
    return Moments(mean, average("about_mean"), spread, error)


def largest_square(dim: int) -> float:
    """Return the median of the largest of D squared standard normal numbers."""
    return stats.chi2.ppf(math.exp(-math.log(2) / dim), 1)
