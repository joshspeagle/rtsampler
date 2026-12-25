"""Posteriors for the experiments, each with its reference moments.

Every problem supplies a model of `rtsampler` and the mean and covariance of its
posterior. They are exact for normal posteriors. For the other posteriors they
come from importance sampling around the mode (small dimension) or from a long
run with full gradients, and the file `data/reference_*.npz` keeps them together
with their Monte Carlo errors.
"""

from __future__ import annotations

from collections.abc import Callable
import pathlib
from typing import NamedTuple

import jax
import jax.numpy as jnp
import numpy as np
import pandas as pd
from rtsampler import core
from rtsampler.models import gaussian
from rtsampler.models import hierarchical
from rtsampler.models import regression
from scipy import linalg
from sklearn import datasets
from statsmodels.datasets import randhie

DATA = pathlib.Path(__file__).resolve().parent.parent / "data"


class Problem(NamedTuple):
    """A posterior with reference moments.

    Attributes:
        name: Short name, used in file names.
        label: Name for the figures.
        model: The posterior in coordinates with standard normal priors.
        mean: Reference mean, shape (D,).
        covariance: Reference covariance, shape (D, D).
        exact: Whether the moments are exact.
        axes: Orthonormal directions of the comparison in the columns, shape
            (D, D), or None for the principal axes of the covariance.
    """

    name: str
    label: str
    model: core.Model
    mean: np.ndarray
    covariance: np.ndarray
    exact: bool
    axes: np.ndarray | None = None

    def whitener(self, most: int = 2000) -> np.ndarray:
        """Return W with W (x - mean) of unit variance along fixed axes.

        The axes are the eigenvectors of the Hessian at the mode, ordered from
        the largest curvature to the smallest (`axes.py` gives the reason). For
        normal posteriors they are the principal axes of the covariance. With
        more than `most` parameters only 64 axes are kept, the 20 with the
        smallest and the 20 with the largest variances and 24 between them.
        """
        if self.axes is None:
            values, axes = np.linalg.eigh(self.covariance)
        else:
            axes = self.axes
            values = np.einsum("ji,ji->i", axes, self.covariance @ axes)
        if len(values) > most:
            middle = np.linspace(20, len(values) - 21, 24).astype(int)
            ends = np.arange(20)
            kept = np.concatenate([ends, middle, len(values) - 1 - ends[::-1]])
            values, axes = values[kept], axes[:, kept]
        return axes.T / np.sqrt(values)[:, None]

    def spreads(self) -> tuple[float, float]:
        """Return the smallest and the largest standard deviation."""
        deviations = 1 / np.linalg.norm(self.whitener(), axis=1)
        return float(deviations.min()), float(deviations.max())


def standardize(features: np.ndarray) -> np.ndarray:
    """Center and scale the columns, and add a column of ones."""
    features = np.asarray(features, dtype=np.float64)
    scale = features.std(0)
    scaled = (features - features.mean(0)) / np.where(scale > 0, scale, 1.0)
    return np.column_stack([np.ones(len(features)), scaled[:, scale > 0]])


def unequal_gaussian() -> Problem:
    """Normal target, condition number 1000, noise of rank 20 in 100."""
    dim, n_data = 100, 2000
    rng = np.random.default_rng(1)
    axes = linalg.qr(rng.standard_normal((dim, dim)))[0]
    precision = (axes * np.geomspace(1.0, 1000.0, dim)) @ axes.T
    precision = (precision + precision.T) / 2
    loading = rng.standard_normal((dim, 20)) * np.geomspace(1.0, 0.1, 20)
    noise = loading @ loading.T
    noise = noise * (3.0e4 / np.linalg.eigvalsh(noise)[-1])
    errors = gaussian.score_errors(jax.random.key(1), n_data, noise)
    model = gaussian.gaussian(precision, errors)
    covariance = linalg.inv(precision)
    return Problem(
        "gauss_unequal",
        "normal, unequal noise",
        model,
        np.zeros(dim),
        (covariance + covariance.T) / 2,
        True,
    )


def rare_gaussian() -> Problem:
    """Normal target whose errors have a kurtosis of about 50."""
    dim, n_data = 50, 4000
    rng = np.random.default_rng(2)
    draws = rng.standard_t(3.5, size=(n_data, dim))
    draws -= draws.mean(0)
    draws *= 60.0 / draws.std(0)
    precision = np.geomspace(1.0, 100.0, dim)
    model = gaussian.gaussian(precision, draws)
    return Problem(
        "gauss_rare",
        "normal, rare outliers",
        model,
        np.zeros(dim),
        np.diag(1.0 / precision),
        True,
    )


def _linear(
    name: str,
    label: str,
    features: np.ndarray,
    responses: np.ndarray,
    noise_scale: float = 1.0,
) -> Problem:
    model = regression.linear(features, responses, noise_scale=noise_scale)
    mean, covariance = regression.linear_posterior(
        features, responses, noise_scale=noise_scale
    )
    return Problem(name, label, model, mean, covariance, True)


def diabetes() -> Problem:
    """Linear regression, 442 patients, 10 covariates."""
    data = datasets.load_diabetes(scaled=False)
    y = (data.target - data.target.mean()) / data.target.std()
    return _linear(
        "diabetes",
        "linear regression, diabetes",
        standardize(data.data),
        y,
        noise_scale=0.7,
    )


def housing() -> Problem:
    """Linear regression, 20,640 districts of California, 8 covariates."""
    features, y = _housing_data()
    return _linear(
        "housing", "linear regression, housing", features, y, noise_scale=0.63
    )


def wide() -> Problem:
    """Linear regression with 50 data and 200 correlated covariates."""
    rng = np.random.default_rng(3)
    dim, n_data = 200, 50
    lags = np.abs(np.subtract.outer(np.arange(dim), np.arange(dim)))
    root = linalg.cholesky(0.9**lags, lower=True)
    features = rng.standard_normal((n_data, dim)) @ root.T / np.sqrt(20.0)
    y = features @ rng.standard_normal(dim) + rng.standard_normal(n_data)
    return _linear("wide", "linear regression, D > N", features, y)


def _housing_data() -> tuple[np.ndarray, np.ndarray]:
    data = datasets.fetch_california_housing()
    features = np.asarray(data.data, dtype=np.float64)
    # Rooms, bedrooms, population and occupancy have extreme ratios.
    features[:, 2:6] = np.log(features[:, 2:6])
    y = np.log(data.target)
    return standardize(features), (y - y.mean()) / y.std()


def housing_student() -> Problem:
    """Regression with Student errors, 20,640 districts."""
    features, y = _housing_data()
    model = regression.student(
        features, y, noise_scale=0.45, degrees_of_freedom=4.0
    )
    return _referenced(
        "housing_student", "Student-t regression, housing", model
    )


def doctor_visits() -> Problem:
    """Poisson regression, 20,190 yearly records of the RAND experiment."""
    table = randhie.load_pandas()
    features = standardize(table.exog.to_numpy())
    counts = table.endog.to_numpy().astype(np.float64)
    model = regression.poisson(features, counts)
    return _referenced("doctor", "Poisson regression, doctor visits", model)


def breast_cancer() -> Problem:
    """Logistic regression, 569 patients, 30 covariates."""
    data = datasets.load_breast_cancer()
    model = regression.logistic(standardize(data.data), data.target)
    return _referenced("cancer", "logistic regression, breast cancer", model)


def covertype() -> Problem:
    """Logistic regression, 581,012 forest cells, 10 covariates.

    The covariates are the quantitative ones, such as the elevation. The other
    44 are indicators of the region and of the soil type. Some soil types are so
    rare that single batches with them would determine the step, see
    `covertype_all`.
    """
    data = datasets.fetch_covtype()
    labels = (data.target == 2).astype(np.float64)
    model = regression.logistic(standardize(data.data[:, :10]), labels)
    return _referenced("covertype", "logistic regression, forest cover", model)


def covertype_all() -> Problem:
    """Return the regression with all 54 covariates, for its warm-up only.

    Every cell has one region and one soil type, so two directions of the 55
    parameters do not change the likelihood, and the posterior is the prior
    there. An orthonormal basis of the other 53 directions replaces them.
    """
    data = datasets.fetch_covtype()
    labels = (data.target == 2).astype(np.float64)
    features = standardize(data.data)
    values, vectors = linalg.eigh(features.T @ features)
    basis = vectors[:, values > 1e-8 * values[-1]]
    model = regression.logistic(features @ basis, labels)
    return _referenced("covertype_all", "forest cover, all covariates", model)


def amazon() -> Problem:
    """Logistic regression with crossed random effects, 32,769 requests.

    A manager grants or refuses an employee the access to a resource. Five
    descriptions of the role of the employee are crossed factors.
    """
    names = [
        "ROLE_ROLLUP_1",
        "ROLE_ROLLUP_2",
        "ROLE_DEPTNAME",
        "ROLE_TITLE",
        "ROLE_FAMILY",
    ]
    table = amazon_table()
    levels = np.column_stack([pd.factorize(table[name])[0] for name in names])
    refused = (table["ResourceApproved"] == "No").to_numpy(np.float64)
    ones = np.ones((len(table), 1))
    model = hierarchical.logistic(ones, levels, refused)
    return _referenced("amazon", "hierarchical logistic, access data", model)


def amazon_table() -> pd.DataFrame:
    """Load the Amazon employee access dataset from OpenML (dataset 46905)."""
    data = datasets.fetch_openml(data_id=46905, as_frame=True, parser="auto")
    frame = data.frame.astype(str)
    return frame.apply(lambda column: column.str.strip("' "))


def binary() -> Problem:
    """Logistic regression with 200 features of plus or minus one.

    All features have the same length and the effects are weak, so the errors of
    single data have nearly equal lengths, and there are many more directions
    than data in a batch.
    """
    rng = np.random.default_rng(4)
    dim, n_data = 200, 20_000
    features = rng.choice([-1.0, 1.0], size=(n_data, dim))
    effects = 0.03 * rng.standard_normal(dim)
    chances = 1.0 / (1.0 + np.exp(-features @ effects))
    labels = (rng.random(n_data) < chances).astype(np.float64)
    model = regression.logistic(features, labels)
    return _referenced("binary", "logistic regression, binary", model)


def _referenced(name: str, label: str, model: core.Model) -> Problem:
    """Attach the stored reference moments, or zeros if there are none."""
    path = DATA / f"reference_{name}.npz"
    if path.exists():
        stored = np.load(path)
        mean, covariance = stored["mean"], stored["covariance"]
    else:
        mean, covariance = np.zeros(model.dim), np.eye(model.dim)
    path = DATA / f"axes_{name}.npz"
    axes = np.load(path)["axes"][:, ::-1] if path.exists() else None
    return Problem(name, label, model, mean, covariance, False, axes)


ALL: dict[str, Callable[[], Problem]] = {
    "gauss_unequal": unequal_gaussian,
    "gauss_rare": rare_gaussian,
    "diabetes": diabetes,
    "housing": housing,
    "wide": wide,
    "housing_student": housing_student,
    "doctor": doctor_visits,
    "cancer": breast_cancer,
    "covertype": covertype,
    "covertype_all": covertype_all,
    "amazon": amazon,
    "binary": binary,
}


def hessian_of(model: core.Model) -> Callable[[jax.Array], jax.Array]:
    """Return a compiled function for the Hessian of the loss.

    It computes 16 columns at a time, so the memory stays small for posteriors
    with many data and parameters.
    """
    gradient = jax.grad(model.loss)

    def hessian(x: jax.Array) -> jax.Array:
        def column(direction: jax.Array) -> jax.Array:
            return jax.jvp(gradient, (x,), (direction,))[1]

        return jax.lax.map(column, jnp.eye(model.dim), batch_size=16)

    return jax.jit(hessian)


def mode(model: core.Model, start: np.ndarray | None = None) -> np.ndarray:
    """Find the mode of a unimodal posterior with Newton's method."""
    gradient = jax.jit(jax.grad(model.loss))
    hessian = hessian_of(model)
    loss = jax.jit(model.loss)
    x = jnp.zeros(model.dim) if start is None else jnp.asarray(start)
    for _ in range(200):
        slope = gradient(x)
        values, axes = jnp.linalg.eigh(hessian(x))
        # Absolute curvatures give a descent direction also where L is concave.
        move = axes @ ((axes.T @ slope) / jnp.maximum(jnp.abs(values), 1e-3))
        size = 1.0
        while loss(x - size * move) > loss(x) and size > 1e-6:
            size /= 2
        x = x - size * move
        if slope @ move < 1e-18:
            break
    return np.asarray(x)
