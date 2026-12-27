# Quickstart

Complete [Installation](install.md) first. The two runnable scripts below reproduce `examples/hierarchical_regression.py` and `examples/tall_regression.py` from the repository.

## Example 1: Hierarchical Logistic Regression (`directional.sample`)

Binary labels for 500 observations depend on one feature, with group-varying intercepts and slopes across 20 groups (44 parameters total). Each step uses a mini-batch of 32 random observations and records population-level means via `observe`.

```python
import jax
import numpy as np
from rtsampler import diagnostics, directional
from rtsampler.models import hierarchical

jax.config.update("jax_enable_x64", True)
rng = np.random.default_rng(1)
features = np.column_stack([np.ones(500), rng.normal(size=500)])
groups = np.arange(500) % 20
slopes = [0.5, -1.0] + [0.8, 0.4] * rng.normal(size=(20, 2))
labels = rng.random(500) < 1 / (1 + np.exp(-(features * slopes[groups]).sum(1)))


def population_means(x):
    return hierarchical.parameters(x, n_features=2, n_groups=20)["mean"]


model = hierarchical.logistic(features, groups, labels)
result = directional.sample(
    model,
    jax.random.key(0),
    n_steps=50_000,
    batch_size=32,
    observe=population_means,
)
print(result)
print(diagnostics.summary(result.draws, result.cost, ["intercept", "slope"]))
```

Expected output (verbatim package formatting):

```text
Directional thermostat
  step size       0.01425, limited by the noise
  friction        0.7
  cost            7.71e+06 datum-gradients, 17% warm-up
  finite draws    4 of 4 chains                                   ok
  split R-hat     at most 1.001, allowed 1.01                     ok
  effective size  3150 for the slowest quantity                   ok
  thermometer     1.052, allowed 0.716 to 1.767                   ok
  excess noise    0.00024 +- 2e-05, limit 0.0027                  ok
  restarts        0                                               ok
All checks were passed.
                mean         sd      error        tau        ESS      R-hat    cost/ES
intercept     0.2673     0.2027   0.003611       63.5       3150      1.001       2448
slope        -0.5035     0.1515   0.002523      55.48       3605      1.001       2139
```

`result.draws` is a NumPy array of shape `(chains, steps // thin, quantities)`. Without `observe`, all model parameters are stored in memory; pass `observe` or `thin` for high-dimensional models. Chains start near the prior center and descend with Adam before calibration unless custom positions are passed via `start`.

## Example 2: Tall Logistic Regression (`core.from_losses` and `raytrace.sample`)

For custom models, `core.from_losses` builds a `core.Model` from the negative log-likelihood of one observation and the negative log prior density (additive constants may be omitted). Data arrays must be JAX arrays so JAX can trace observation indices.

```python
import jax
import jax.numpy as jnp
import numpy as np
from rtsampler import core, diagnostics, raytrace

jax.config.update("jax_enable_x64", True)
rng = np.random.default_rng(2)
features = jnp.asarray(rng.normal(size=(10_000, 5)))
slopes = jnp.array([1.0, -1.0, 0.5, 0.0, 0.2])
signs = jnp.where(rng.logistic(size=10_000) < features @ slopes, 1, -1)


def datum_loss(x, i):
    return jax.nn.softplus(-signs[i] * (features[i] @ x))


def prior_loss(x):
    return x @ x / 2


model = core.from_losses(5, 10_000, datum_loss, prior_loss)
result = raytrace.sample(
    model, jax.random.key(0), n_steps=20_000, batch_size=500
)
print(result)
print(diagnostics.summary(result.draws, result.cost))
```

Expected output (verbatim package formatting):

```text
Ray tracer
  step size       0.07746
  refresh         partial, in every step
  expected bias   +1.25% of the variances from the noise, at most 0.16% from the step size
  cost            4.57e+07 datum-gradients, 13% warm-up
  anisotropy      0.64% of the noise, allowed 1.49%
  finite draws    4 of 4 chains                                   ok
  split R-hat     at most 1.002, allowed 1.01                     ok
  effective size  1926 for the slowest quantity                   ok
  thermometer     0.999, allowed 0.930 to 1.070                   ok
All checks were passed.
           mean         sd      error        tau        ESS      R-hat    cost/ES
x[0]     0.9846    0.02773  0.0005878      35.94       2226      1.002  2.055e+04
x[1]    -0.9756     0.0281  0.0005827      34.39       2326      1.001  1.966e+04
x[2]     0.4799    0.02473  0.0004994      32.61       2453      1.001  1.865e+04
x[3]   -0.02846    0.02425  0.0004526      27.86       2871      1.001  1.593e+04
x[4]     0.2076    0.02367  0.0005392      41.53       1926      1.002  2.374e+04
```

Both examples ship as standalone scripts at `examples/hierarchical_regression.py` and `examples/tall_regression.py`.

## Next Steps

- Choose the right sampler for your model dimensions in [Choosing a Sampler](choosing-a-sampler.md).
- Interpret warnings and rerun diagnostics using [Diagnostics & Troubleshooting](diagnostics.md).
- Read the exact parameter defaults in [defaults](../reference/defaults.md).
