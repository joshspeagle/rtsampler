# SPDX-License-Identifier: MIT
"""Checks that every model has to pass, against the definition of its posterior.

A case holds a model and the negative log likelihood of one datum, written here
from the formulas of the documentation with plain sums. Automatic
differentiation turns it into the explicit (B, D) matrix of the score estimates,
with which the closed forms and the factored batches are compared.
"""

from collections.abc import Callable
import dataclasses
import functools
import itertools

import jax
import jax.numpy as jnp
from jax.scipy import stats
import numpy as np
import pytest

from rtsampler import core
from rtsampler.models import gaussian
from rtsampler.models import hierarchical
from rtsampler.models import networks
from rtsampler.models import regression

N_DATA = 12
N_FEATURES = 3
RNG = np.random.default_rng(20261223)
FEATURES = RNG.normal(size=(N_DATA, N_FEATURES))
NUMBERS = RNG.normal(size=N_DATA)
LABELS = (NUMBERS > 0).astype(int)
CLASSES = RNG.permutation(np.arange(N_DATA) % 3)
COUNTS = RNG.poisson(1.5, size=N_DATA)
GROUPS = np.array([2, 0, 1, 1, 0, 2, 2, 2, 1, 0, 2, 1])
FACTORS = np.stack([GROUPS, np.tile([0, 1, 1, 0], 3)], axis=1)
PRIOR_SCALE = np.array([0.5, 1.0, 3.0])
TOLERANCE = 1e-10


@dataclasses.dataclass(frozen=True)
class Case:
    """A model and the definition of its posterior.

    Attributes:
        build: Builds the model from the rows of the data in a given order.
        negative_log_likelihood: Maps (x, i) to that of datum i.
        precision: Matrix H of the common term x'Hx / 2 of the loss, or None for
            the standard normal prior.
    """

    build: Callable[[np.ndarray], core.Model]
    negative_log_likelihood: Callable[[jax.Array, jax.Array], jax.Array]
    precision: np.ndarray | None = None

    @functools.cached_property
    def model(self) -> core.Model:
        """The model with the data in their original order."""
        return self.build(np.arange(N_DATA))

    @functools.cached_property
    def explicit(self) -> core.Model:
        """The same posterior from the losses of single data."""
        dim = self.model.dim
        precision = np.eye(dim) if self.precision is None else self.precision

        def datum_loss(x, i):
            common = x @ precision @ x / (2 * N_DATA)
            return self.negative_log_likelihood(x, i) + common

        return core.from_losses(dim, N_DATA, datum_loss)


def _gaussian_case(precision):
    matrix = np.diag(precision) if precision.ndim == 1 else precision
    errors = RNG.exponential(size=(N_DATA, matrix.shape[0]))
    errors -= errors.mean(0)
    return Case(
        lambda rows: gaussian.gaussian(precision, errors[rows]),
        lambda x, i: -jnp.asarray(errors)[i] @ x / N_DATA,
        matrix,
    )


def _regression_case(build, responses, log_density):
    """Define a regression by the log density of a response given eta."""

    def negative_log_likelihood(x, i):
        eta = (jnp.asarray(FEATURES)[i] * PRIOR_SCALE * x).sum()
        return -log_density(jnp.asarray(responses)[i], eta)

    return Case(
        lambda rows: build(FEATURES[rows], responses[rows], PRIOR_SCALE),
        negative_log_likelihood,
    )


def _hierarchical_case(groups, *, linear):
    """Define a hierarchical model with the scales exp(-0.5 + 0.4 tau)."""
    responses = NUMBERS if linear else LABELS
    n_scales = N_FEATURES if groups.ndim == 1 else 2

    def predictor(mu, scales, z, i):
        a, g = jnp.asarray(FEATURES)[i], jnp.asarray(groups)[i]
        if groups.ndim == 1:
            return sum(
                a[k] * (mu[k] + scales[k] * z.reshape(3, 3)[g, k])
                for k in range(N_FEATURES)
            )
        # The first factor has three levels, the second one has two.
        return a @ mu + scales[0] * z[:3][g[0]] + scales[1] * z[3:][g[1]]

    def negative_log_likelihood(x, i):
        mu, tau, nu, z = jnp.split(x, np.cumsum([3, n_scales, int(linear)]))
        eta = predictor(mu, jnp.exp(-0.5 + 0.4 * tau), z, i)
        y = jnp.asarray(responses)[i]
        if linear:
            return -stats.norm.logpdf(y, eta, jnp.exp(0.3 + 0.7 * nu[0]))
        return -stats.bernoulli.logpmf(y, jax.nn.sigmoid(eta))

    def build(rows):
        data = FEATURES[rows], groups[rows], responses[rows]
        if linear:
            return hierarchical.linear(*data, (-0.5, 0.4), (0.3, 0.7))
        return hierarchical.logistic(*data, (-0.5, 0.4))

    return Case(build, negative_log_likelihood)


def _network_case(widths, activation, likelihood, responses, scales=None):
    """Define a network by a loop over its layers.

    The arguments are those of the model. `scales` holds the prior scales of the
    weights in all layers and that of the biases, or None for the default.
    """
    sizes = [N_FEATURES, *widths]
    *weight_scales, bias_scale = scales or [n**-0.5 for n in sizes[:-1]] + [1.0]
    function = {
        "tanh": lambda u: 1 - 2 / (1 + jnp.exp(2 * u)),
        "softplus": lambda u: jnp.log(1 + jnp.exp(u)),
        "swish": lambda u: u / (1 + jnp.exp(-u)),
    }[activation]
    log_density = {
        "normal": lambda y, f: stats.norm.logpdf(y, f, 0.3).sum(),
        "logistic": lambda y, f: -jnp.log(1 + jnp.exp((1 - 2 * y) * f[0])),
        "softmax": lambda y, f: jnp.log(jnp.exp(f[y]) / jnp.exp(f).sum()),
    }[likelihood]

    def negative_log_likelihood(x, i):
        signal = jnp.asarray(FEATURES)[i]
        for k, (n, m) in enumerate(itertools.pairwise(sizes)):
            signal = function(signal) if k > 0 else signal
            weights, biases, x = jnp.split(x, [n * m, n * m + m])
            weights = weight_scales[k] * weights.reshape(n, m)
            signal = weights.T @ signal + bias_scale * biases
        return -log_density(jnp.asarray(responses)[i], signal)

    def build(rows):
        return networks.dense(
            FEATURES[rows],
            responses[rows],
            widths,
            activation,
            likelihood,
            noise_scale=0.3,
            weight_scale=None if scales is None else weight_scales,
            bias_scale=bias_scale,
        )

    return Case(build, negative_log_likelihood)


def _regression_cases():
    linear = functools.partial(regression.linear, noise_scale=0.7)
    student = functools.partial(
        regression.student, noise_scale=0.7, degrees_of_freedom=3.0
    )
    return {
        "linear": _regression_case(
            linear, NUMBERS, lambda y, eta: stats.norm.logpdf(y, eta, 0.7)
        ),
        "student": _regression_case(
            student, NUMBERS, lambda y, eta: stats.t.logpdf(y, 3.0, eta, 0.7)
        ),
        "logistic": _regression_case(
            regression.logistic,
            LABELS,
            lambda y, eta: -jnp.log(1 + jnp.exp((1 - 2 * y) * eta)),
        ),
        "poisson": _regression_case(
            regression.poisson,
            COUNTS,
            lambda y, eta: stats.poisson.logpmf(y, jnp.exp(eta)),
        ),
    }


def _network_cases():
    pairs = np.stack([NUMBERS, NUMBERS**2], axis=1)
    return {
        "network tanh normal": _network_case((4, 1), "tanh", "normal", NUMBERS),
        "network softplus logistic": _network_case(
            (3, 2, 1), "softplus", "logistic", LABELS, (1.0, 0.5, 2.0, 3.0)
        ),
        "network swish softmax": _network_case(
            (4, 2, 3), "swish", "softmax", CLASSES
        ),
        "network two outputs": _network_case((4, 2), "tanh", "normal", pairs),
        "network without hidden layer": _network_case(
            (3,), "tanh", "softmax", CLASSES
        ),
    }


ROOT = RNG.normal(size=(4, 4))
CASES = {
    "gaussian": _gaussian_case(ROOT @ ROOT.T + np.eye(4)),
    "gaussian diagonal": _gaussian_case(np.array([0.1, 1.0, 40.0])),
    "groups logistic": _hierarchical_case(GROUPS, linear=False),
    "groups linear": _hierarchical_case(GROUPS, linear=True),
    "factors logistic": _hierarchical_case(FACTORS, linear=False),
    "factors linear": _hierarchical_case(FACTORS, linear=True),
    **_regression_cases(),
    **_network_cases(),
}


@pytest.fixture(params=CASES, name="case")
def fixture_case(request):
    return CASES[request.param]


@functools.partial(jax.jit, static_argnums=0)
def _operations(model, position, indices, vector, weights):
    """Evaluate a batch, without the parts of gram and mv that are common."""
    batch = model.batch(position, indices)
    center = jnp.eye(indices.size, dtype=position.dtype) - 1 / indices.size
    return {
        "gram": center @ batch.gram @ center,
        "mv": center @ batch.mv(vector),
        "rmv": batch.rmv(weights),
    }


@functools.partial(jax.jit, static_argnums=0)
def _scores(model, position):
    """Return the score estimates of all data, from batches of one datum."""

    def one(index):
        return model.batch(position, index[None]).rmv(jnp.ones(1))

    return jax.vmap(one)(jnp.arange(N_DATA))


@functools.partial(jax.jit, static_argnums=0)
def _gradient(model, position):
    return jax.grad(model.loss)(position)


@functools.partial(jax.jit, static_argnums=0)
def _change(model, first, second):
    """Return the difference of two losses, in which constants cancel."""
    return model.loss(first) - model.loss(second)


def _normal(seed, size):
    return jax.random.normal(jax.random.key(seed), (size,))


def _assert_close(actual, desired):
    """Compare two arrays relative to the largest entry of the second one."""
    actual, desired = np.asarray(actual), np.asarray(desired)
    assert actual.shape == desired.shape
    assert np.abs(actual - desired).max() <= TOLERANCE * np.abs(desired).max()


@pytest.mark.parametrize("batch_size", [2, 7])
def test_batch_operations_agree_with_the_explicit_matrix(case, batch_size):
    dim = case.model.dim
    # Repeated indices, as in batches with independent draws.
    indices = jnp.array([5, 0, 3, 3, 11, 8, 5])[:batch_size]
    arguments = (
        _normal(1, dim),
        indices,
        _normal(2, dim),
        _normal(3, batch_size),
    )
    actual = _operations(case.model, *arguments)
    desired = _operations(case.explicit, *arguments)
    for name, value in actual.items():
        _assert_close(value, desired[name])


def test_loss_equals_the_definition_up_to_a_constant(case):
    first, second = _normal(4, case.model.dim), _normal(5, case.model.dim)
    change = _change(case.model, first, second)
    _assert_close(change, _change(case.explicit, first, second))


def test_estimates_of_all_data_average_to_the_gradient_of_the_loss(case):
    position = _normal(6, case.model.dim)
    scores = _scores(case.model, position)
    _assert_close(scores.mean(0), -_gradient(case.model, position))


def test_covariance_from_all_pairs_equals_that_of_one_estimate(case):
    """The noise covariance from the Gram matrix is unbiased, by enumeration.

    With the centering matrix C, a batch of two independent data gives the
    estimate G'CG / 2 for the covariance of its mean, which is half of the
    covariance of one datum. The mean over all N^2 batches is therefore exact.
    """
    dim = case.model.dim
    position, vector = _normal(7, dim), _normal(8, dim)
    pairs = jnp.array(list(itertools.product(range(N_DATA), repeat=2)))

    @jax.jit
    def estimate(pairs):
        signs = jnp.array([1.0, -1.0])
        operations = functools.partial(_operations, case.model, position)
        batches = jax.vmap(lambda pair: operations(pair, vector, signs))(pairs)
        along = (batches["mv"] ** 2).sum(1) / 2
        total = jnp.trace(batches["gram"], axis1=1, axis2=2) / 2
        between = (batches["rmv"] @ vector) ** 2 / 4
        return jnp.stack([along, total, between]).mean(1)

    covariance = np.cov(_scores(case.explicit, position).T, bias=True) / 2
    along = vector @ covariance @ vector
    _assert_close(estimate(pairs), [along, np.trace(covariance), along])


def test_order_of_the_data_does_not_matter(case):
    order = np.random.default_rng(0).permutation(N_DATA)
    permuted = case.build(order)
    position = _normal(9, permuted.dim)
    _assert_close(permuted.loss(position), case.model.loss(position))
    scores = _scores(case.model, position)
    _assert_close(_scores(permuted, position), scores[order])


def test_operations_keep_the_precision_of_the_position(case):
    """A single-precision run stays in it, but its loss is added in double."""
    vector = jnp.zeros(case.model.dim, jnp.float32)
    indices, weights = jnp.arange(4), jnp.zeros(4, jnp.float32)
    batch = functools.partial(_operations, case.model)
    shapes = jax.eval_shape(batch, vector, indices, vector, weights)
    assert {leaf.dtype.name for leaf in shapes.values()} == {"float32"}
    assert jax.eval_shape(case.model.loss, vector).dtype == jnp.float64


def test_position_of_wrong_length_raises_an_error(case):
    position = jnp.zeros(case.model.dim + 1)
    with pytest.raises(ValueError, match="position must have the shape"):
        case.model.loss(position)
    with pytest.raises(ValueError, match="position must have the shape"):
        case.model.batch(position, jnp.arange(2))


@pytest.mark.parametrize("name", CASES)
def test_matrix_products_ask_for_the_full_precision_of_float32(name):
    # On some GPUs JAX rounds the factors of such products to 11 bits unless an
    # operation asks for more. The compiled program shows it on every machine.
    model = CASES[name].model

    def everything(position, vector, weights):
        batch = model.batch(position, jnp.arange(4))
        results = batch.gram, batch.mv(vector), batch.rmv(weights)
        return jax.value_and_grad(model.loss)(position), results

    vector = jnp.zeros(model.dim, jnp.float32)
    weights = jnp.ones(4, jnp.float32)
    setting = jax.config.jax_default_matmul_precision
    program = jax.jit(everything).lower(vector, vector, weights).as_text()
    products = [line for line in program.splitlines() if "dot_general" in line]
    assert products
    assert all("[HIGHEST, HIGHEST]" in line for line in products)
    assert jax.config.jax_default_matmul_precision == setting


NAMED = {
    "linear": functools.partial(regression.parameters, prior_scale=PRIOR_SCALE),
    "groups linear": functools.partial(
        hierarchical.parameters,
        n_features=3,
        n_groups=3,
        log_noise_prior=(0.3, 0.7),
    ),
    "factors logistic": functools.partial(
        hierarchical.parameters, n_features=3, n_groups=(3, 2)
    ),
    "network tanh normal": functools.partial(
        networks.parameters, n_inputs=3, widths=(4, 1)
    ),
}


@pytest.mark.parametrize("name", NAMED)
def test_named_parameters_can_be_computed_in_compiled_code(name):
    parameters = NAMED[name]
    positions = jax.random.normal(
        jax.random.key(10), (2, CASES[name].model.dim)
    )
    together = jax.tree.leaves(jax.jit(jax.vmap(parameters))(positions))
    alone = jax.tree.leaves(parameters(positions[1]))
    for several, one in zip(together, alone, strict=True):
        _assert_close(several[1], one)


@pytest.mark.parametrize(
    "name", ["gaussian", "logistic", "factors linear", "network tanh normal"]
)
def test_chains_in_a_mapped_loop_equal_single_chains(name):
    model = CASES[name].model

    def step(state, params, indices, key):
        batch = model.batch(state, indices)
        score = batch.rmv(jnp.full(indices.size, 1 / indices.size))
        noise = jax.random.normal(key, state.shape)
        state = state + params**2 / 2 * score + params * noise
        return state, core.Info(state, indices.size, batch.gram.trace())

    keys = jax.random.split(jax.random.key(0), 3)
    starts = jax.random.normal(jax.random.key(1), (3, model.dim))
    inputs = core.independent_batches(jax.random.key(2), 5, N_DATA, 4)

    @jax.jit
    def chain(start, key):
        return core.run(step, start, 1e-3, inputs, key)[1].record

    together = jax.jit(jax.vmap(chain))(starts, keys)
    assert together.shape == (3, 5, model.dim)
    _assert_close(together[1], chain(starts[1], keys[1]))
