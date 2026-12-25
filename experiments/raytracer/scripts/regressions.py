"""Five regressions on real data that outnumber the parameters by far.

The data are part of scikit-learn and statsmodels. The first two posteriors are
`doctor_visits` and `housing_student` of the companion paper, and `standardize`
is a copy as well (thermostat/scripts/problems.py). All coefficients have
standard normal priors.
"""

from __future__ import annotations

from collections.abc import Callable
import itertools
from typing import NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import core
from rtsampler import whitening
from rtsampler.models import regression
from scipy import interpolate
from scipy import stats
from sklearn import datasets
import statsmodels.api as sm


def standardize(features: np.ndarray) -> np.ndarray:
    """Center and scale the columns, and add a column of ones."""
    scaled = (features - features.mean(0)) / features.std(0)
    return np.column_stack([np.ones(len(features)), scaled])


def doctor() -> core.Model:
    """Poisson regression, 20,190 persons of the RAND experiment, D = 10."""
    table = sm.datasets.randhie.load_pandas()
    features = standardize(table.exog.to_numpy(np.float64))
    return regression.poisson(features, table.endog.to_numpy(np.float64))


def houses() -> core.Model:
    """Regression with Student errors, 20,640 districts, D = 9."""
    data = datasets.fetch_california_housing()
    features = np.array(data.data, dtype=np.float64)
    # Rooms, bedrooms, population and occupancy have extreme ratios.
    features[:, 2:6] = np.log(features[:, 2:6])
    prices = np.log(data.target)
    return regression.student(
        standardize(features),
        (prices - prices.mean()) / prices.std(),
        noise_scale=0.45,
        degrees_of_freedom=4.0,
    )


def survey() -> core.Model:
    """Logistic regression, 6,366 answers of a survey on marriages, D = 17.

    The response is whether a woman told of an affair (Fair, 1978). Six
    covariates are numbers, and the occupations of both partners are factors
    with six levels each, of which the first one is left out.
    """
    table = sm.datasets.fair.load_pandas().data
    numbers = [
        "rate_marriage",
        "age",
        "yrs_married",
        "children",
        "religious",
        "educ",
    ]
    columns = [table[numbers].to_numpy(np.float64)]
    for name in ("occupation", "occupation_husb"):
        levels = np.unique(table[name])[1:]
        columns.append(np.equal.outer(table[name].to_numpy(), levels))
    return regression.logistic(
        standardize(np.column_stack(columns).astype(np.float64)),
        (table["affairs"] > 0).to_numpy(np.float64),
    )


def cubic() -> core.Model:
    """Regression with Student errors on products of features, D = 165.

    The predictor is a polynomial of degree three in the eight features of
    `houses`. Its 164 monomials are standardized like single features.
    """
    data = datasets.fetch_california_housing()
    features = np.array(data.data, dtype=np.float64)
    features[:, 2:6] = np.log(features[:, 2:6])
    features = standardize(features)[:, 1:]
    columns = [
        np.prod(features[:, chosen], axis=1)
        for degree in (1, 2, 3)
        for chosen in itertools.combinations_with_replacement(range(8), degree)
    ]
    prices = np.log(data.target)
    return regression.student(
        standardize(np.column_stack(columns)),
        (prices - prices.mean()) / prices.std(),
        noise_scale=0.36,
        degrees_of_freedom=4.0,
    )


def additive() -> core.Model:
    """Additive regression with Student errors for house prices, D = 153.

    The predictor is a sum of eight smooth functions, one for each feature of
    `houses`. Every function is a cubic spline of the rank of the feature with
    17 intervals of the same number of data. Its first basis function is left
    out, because all of them together add up to a constant.
    """
    data = datasets.fetch_california_housing()
    n_intervals = 17
    knots = np.arange(-3, n_intervals + 4) / n_intervals
    columns = []
    for feature in np.array(data.data, dtype=np.float64).T:
        ranks = (stats.rankdata(feature) - 0.5) / len(feature)
        basis = interpolate.BSpline.design_matrix(ranks, knots, 3).toarray()
        columns.append(basis[:, 1:])
    prices = np.log(data.target)
    return regression.student(
        standardize(np.column_stack(columns)),
        (prices - prices.mean()) / prices.std(),
        noise_scale=0.33,
        degrees_of_freedom=4.0,
    )


ALL: dict[str, Callable[[], core.Model]] = {
    "doctor": doctor,
    "houses": houses,
    "survey": survey,
    "cubic": cubic,
    "additive": additive,
}


class Frame(NamedTuple):
    """Coordinates and directions that follow from derivatives at the mode.

    H is the Hessian of the loss at the mode, J the sum of the outer products of
    the gradients of single data, and N(mode, H^-1) the normal approximation of
    the posterior.

    Attributes:
        whitened: Coordinates in which J is the identity matrix.
        scaled: Parameters over their standard deviations in the approximation.
        widths: Variances of the approximation along its principal axes in the
            whitened coordinates, ascending, shape (D,). They are the
            eigenvalues of J H^-1.
        scaled_widths: The same in the scaled coordinates, descending, shape
            (D,).
        level: Mean variance of the noise of one datum in the scaled
            coordinates, over N.
        shares: Variance of this noise along the principal axes of the
            approximation in the scaled coordinates, over its mean, shape (D,).
        projections: Matrix, shape (2 D, D). It maps theta - mean to the
            components along both sets of axes, the D whitened ones first, with
            the variance 1 in the approximation.
    """

    whitened: whitening.Coordinates
    scaled: whitening.Coordinates
    widths: np.ndarray
    scaled_widths: np.ndarray
    level: float
    shares: np.ndarray
    projections: np.ndarray


def frame(model: core.Model) -> Frame:
    """Compute the coordinates and directions of a posterior.

    Args:
        model: The posterior. Its data have to determine all parameters.

    Returns:
        The `Frame`. It does not depend on random numbers.
    """
    whitened, _ = whitening.whiten(model)
    assert whitened is not None
    hessian = np.asarray(jax.hessian(model.loss)(whitened.center))
    # In coordinates x with theta = center + W x the Hessian is W'HW, and its
    # eigenvectors are the principal axes.
    factor = np.asarray(whitened.factor)
    curvatures, axes = np.linalg.eigh(factor.T @ hessian @ factor)
    curvatures, axes = curvatures[::-1], axes[:, ::-1]
    inverse = np.linalg.inv(factor)
    first = np.sqrt(curvatures)[:, None] * (axes.T @ inverse)

    deviations = np.sqrt(np.diag(np.linalg.inv(hessian)))
    scaled_hessian = hessian * np.outer(deviations, deviations)
    values, directions = np.linalg.eigh(scaled_hessian)
    second = np.sqrt(values)[:, None] * directions.T / deviations
    scatter = inverse.T @ inverse * np.outer(deviations, deviations)
    level = np.trace(scatter) / model.dim
    noise = np.einsum("ji,jk,ki->i", directions, scatter, directions)
    return Frame(
        whitened=whitened,
        scaled=whitening.Coordinates(whitened.center, jnp.asarray(deviations)),
        widths=1 / curvatures,
        scaled_widths=1 / values,
        level=level,
        shares=noise / level,
        projections=np.concatenate([first, second]),
    )
