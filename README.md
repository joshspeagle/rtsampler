# rtsampler

**Self-tuning constant-speed and directional-friction MCMC samplers for Bayesian models with exact and mini-batch gradients, with machine-checked Lean 4 proofs and reproducible experiments.**

This repository accompanies two companion manuscripts prepared for the *Journal of Machine Learning Research* (Speagle, 2026). It contains the installable `rtsampler` Python/JAX package (v0.2.1), the complete Lean 4 and SymPy formal proof archive (`proofs/`), self-contained experiment and figure reproduction scripts (`experiments/`), and both companion papers with their Lean-linked online supplements (`papers/`).

[Docs & Proof Explorer](https://joshspeagle.com/rtsampler/) · [Install](#installation) · [Quick start](#example-a-hierarchical-model) · [Companion papers](#companion-papers) · [Lean 4 proof archive](#machine-checked-proof-archive) · [How this was built](#how-this-work-was-built-and-checked) · [Paper reproduction](#reproducing-the-papers) · [Citation & licenses](#citation-and-licenses)

---

## Companion Papers

1. **Paper 1 (`papers/raytracer/`):** *Constant-Speed Ray Tracing MCMC: Implicit Friction, Scaling Limits, and Boundaries Under Exact and Noisy Gradients* (Speagle, 2026), with unified Lean-linked Online Supplement. Studies the constant-speed ray tracing sampler of Behroozi (2026), establishing its implicit noise friction, kinetic Langevin scaling limits, exact-gradient $D^{1/4}$ scaling, minimax cost bounds, and collapse boundaries under anisotropic noise.
2. **Paper 2 (`papers/thermostat/`):** *Self-Tuning Matrix-Free Directional Friction for Stochastic Gradient MCMC* (Speagle, 2026), with unified Lean-linked Online Supplement. Introduces a free-velocity, matrix-free directional thermostat using split-batch fluctuation damping, an automatic step-size rule, non-asymptotic bias and cost guarantees, and Bayesian neural network benchmarks.

See [papers/README.md](papers/README.md) for manuscript layout, build commands, and shared LaTeX macros ([papers/common/macros_common.tex](papers/common/macros_common.tex)).

## Repository Layout

| Path | Content |
|---|---|
| `src/rtsampler/`, `tests/`, `examples/`, `pyproject.toml` | Installable `rtsampler` v0.2.1 JAX package (`pip install .`), full test suite, and standalone examples. |
| `proofs/` | Complete Lean 4 and SymPy proof archive (21,900 audited declarations across 1,691 Lean files; 18 SymPy suites), statement ledgers, and verification guide ([proofs/README.md](proofs/README.md)). |
| `experiments/` | Paper reproduction scripts, LaTeX number macros, dataset downloader (`download_data.py`), and unmodified Behroozi (2026) C comparison driver (Apache 2.0). |
| `papers/` | LaTeX sources, vector figures, and compiled PDFs for both companion manuscripts and their online supplements. |

---

## The `rtsampler` Package

`rtsampler` draws from Bayesian posteriors using either mini-batch or exact gradients. You supply a model and a batch size, the samplers tune their own step size, and every run prints a plain-language diagnostic summary showing whether its draws passed every check. The package is written in JAX.

| | `directional.sample` | `raytrace.sample` |
|---|---|---|
| Algorithm | directional thermostat (Paper 2) | self-tuned ray tracer (Paper 1) |
| Suited to | hierarchical models, regressions, and neural networks, including $D > N$ | tall data ($N \gg D$) up to about $D \approx 1{,}000$ parameters, because whitening takes $O(D^2)$ per step |
| Parameters | priors with standard deviations near 1 | units differing by at most a factor of about 100 for mode finding; the sampler then whitens its own coordinates |
| Variance accuracy | Theory allows $-28\%$ to $+27\%$ on Gaussian posteriors. Across 1,801 directions in eleven posteriors in Paper 2, empirical variances were $0.91$ to $1.12\times$ the true values (statistical errors included). | Each run predicts the Gaussian variance bias. With default settings it is about $+1\%$ from batch noise and at most about $1\%$ from step size. |

If batch noise is too anisotropic for the ray tracer, `raytrace.sample` falls back to the directional thermostat automatically and states the reason.

### Installation

Requires Python 3.12 or later. From the repository root:

```bash
python -m pip install .
```

This installs `rtsampler` together with JAX, NumPy, and SciPy. Optional extras:

- `python -m pip install ".[nuts]"` adds NumPyro for No-U-Turn sampler (NUTS) baselines.
- `python -m pip install ".[test]"` adds `pytest` and NumPyro; run the test suite with `python -m pytest`.
- `python -m pip install ".[experiments]"` adds dependencies for reproducing paper benchmarks and figures.
- `python -m pip install ".[proofs]"` adds `sympy`, `mpmath`, and `pytest` for running `proofs/sympy/`.

### Example: a hierarchical model

The labels of 500 observations depend on one feature, with group-varying intercepts and slopes across 20 groups (44 parameters total). Every step uses a mini-batch of 32 random observations.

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

`result.draws` has shape `(chains, steps, quantities)`. Without `observe`, it stores all parameters in model coordinates. For high-dimensional models, pass `observe` or thin with `thin=10`. Chains start near the prior center and descend with Adam before step calibration; if you pass custom starting points via `start`, this descent is skipped.

### Example: tall data and a custom model

`core.from_losses` builds a model from the negative log-likelihood of one observation and the negative log prior density (additive constants may be omitted). Data must be JAX arrays so JAX can trace observation indices.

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

Both examples are available as runnable scripts in `examples/` ([hierarchical_regression.py](examples/hierarchical_regression.py) and [tall_regression.py](examples/tall_regression.py)).

### Choosing steps, batch sizes, and interpreting diagnostics

- **Batch size (thermostat):** Start with $B = 16$ or $32$. Across $B \in [4, 128]$, gradient cost per effective sample stays roughly flat until curvature limits the step size (reported in the output).
- **Batch size (ray tracer):** Use up to roughly $3\%$ of the dataset ($B / N \le 0.03$); larger batches increase total gradient cost without reducing bias.
- **Number of steps and chains:** Diagnostics require roughly 320 effective draws per chain; start with $1{,}000\,N/B$ steps and at least four chains (default) so warm-up sees enough batches to calibrate the step reliably.
- **Halving the step on an `excess noise` warning:** When excess noise above the damping cap is marked `not clear`, repeat with half the step without re-running warm-up and compare posterior standard deviations:

```python
second = directional.run(
    model,
    jax.random.key(1),
    result.warm_up,
    n_steps=100_000,
    step_factor=0.5,
    observe=population_means,
)
```

- **Diagnostics troubleshooting:**
  - `finite draws`: check for non-finite data or loss overflow; scale priors to unit standard deviation.
  - `split R-hat` / `effective size`: increase `n_steps`, or pass starting points near the bulk via `start`.
  - `thermometer`: lengthen warm-up (`phase_length`, `n_phases`) or halve the step (`step_factor=0.5`); for `raytrace.sample`, switch to `directional.sample`.
  - `restarts` / `descent`: lengthen warm-up or `n_descent`, or pass `start`.
- **Precision (`float64`):** Metropolis-adjusted samplers (`adjusted`, `raytrace.sample_tested`) always require 64-bit JAX (`jax.config.update("jax_enable_x64", True)`), and `raytrace.sample` requires 64-bit mode for very large $N$ or poorly scaled parameter units.
- **When not to use mini-batch sampling:** If full gradients are cheap, use `adjusted.sample_nuts` (zero asymptotic step/noise bias). Mini-batch chains do not jump across separated modes, and heavy-tailed Poisson regressions with hundreds of parameters can force very short steps.
- **Other modules:** `raytrace.sample_tested` (Metropolis-adjusted constant-speed ray tracer with optional `jitter`), `adjusted` (HMC, MALA, MAMS, NumPyro NUTS wrapper), `baselines` (SGLD, SGHMC, SGNHT), `chains.run_chains`, `models` (regressions, hierarchical models, neural networks), and `laws` (closed-form bias, temperature, and cost formulas). See [CHANGELOG.md](CHANGELOG.md) for changes between v0.2.0 and v0.2.1.

---

## Machine-Checked Proof Archive

Every numbered proposition, theorem, lemma, corollary, and algorithm in both manuscripts and their unified Online Supplements is machine-checked in Lean 4 and SymPy:

- **21,900 audited Lean declarations** (18,409 explicit `theorem` declarations plus generated instances/fields) across **1,691 `.lean` files** under `proofs/lean/RTS/` (1,673 non-index modules + 18 topic index files).
- **Zero `sorry` and standard axioms only** (`propext`, `Classical.choice`, `Quot.sound`), checked across the full dependency graph (including Mathlib) by [proofs/lean/Audit.lean](proofs/lean/Audit.lean).
- **Three independent external type-checkers** (`nanoda`, `con-ron`, `con-leche`) re-verify every compiled `.olean` proof term via [proofs/recheck.sh](proofs/recheck.sh).
- **18 SymPy symbolic and interval-arithmetic test suites** under `proofs/sympy/`.
- **Paper-to-proof ledgers:** [LEDGER_raytracer.md](proofs/LEDGER_raytracer.md) (77 statements for Paper 1) and [LEDGER_thermostat.md](proofs/LEDGER_thermostat.md) (52 statements for Paper 2).

See **[proofs/README.md](proofs/README.md)** for a 30-minute verification guide, core definitions table, and formalization conventions. To run the automated checks locally:

```bash
python3 proofs/check_ledger.py
bash proofs/check.sh
# Optional clean external kernel re-check (1-2 hours, ~9 GB RAM):
bash proofs/recheck.sh
```

---

## How This Work Was Built and Checked

The proofs, software, experiments, and manuscript drafts in this repository were developed with extensive AI assistance. Early exploratory work started as a summer student project, followed by prose-first drafting and blind checks separating theoretical derivations from numerical tests. Formalizing the theory in Lean 4 caught subtle missing hypotheses that prose review missed and made every proof step mechanically checkable.

A proof checker still cannot tell whether a formal Lean statement matches the English claim printed in a paper, and it does not cover heuristics that sit outside the theorems. For that reason, every numbered result in both manuscripts maps directly to one paper-facing Lean wrapper file (`25` unique main-paper wrappers covering `26` summary-table rows, because `AutomaticStep.lean` proves both Algorithm 2 and Theorem 7) and to a short list of `12` core definitions. **[proofs/README.md](proofs/README.md)** walks through how a human referee can check all of them in roughly 30 minutes, alongside `bash proofs/check.sh` and the external type-checkers in `bash proofs/recheck.sh`.

---

## Reproducing the Papers

All simulation scripts, figure-generation scripts, LaTeX number macros (`experiments/*/numbers/`), and a dataset downloader (`experiments/download_data.py`) live under `experiments/` and run directly against `src/` (`rtsampler` v0.2.1).

```bash
python -m pip install ".[experiments]"
python experiments/download_data.py
bash experiments/common/run.sh thermostat bands.py doctor
bash experiments/common/draw.sh raytracer puzzle.py
```

See **[experiments/README.md](experiments/README.md)** for the full figure-by-figure reproduction matrix and GPU Bayesian neural network timing commands.

### Unmodified Behroozi (2026) C code (Apache License 2.0)

`experiments/raytracer/scripts/published_driver/` includes the unmodified `raytrace.c` and `raytrace.h` from Peter Behroozi's Ray Tracing Sampler (commit `0184db2`, Copyright 2025 Peter Behroozi, **Apache License, Version 2.0**, full text in [LICENSE-APACHE-2.0](experiments/raytracer/scripts/published_driver/LICENSE-APACHE-2.0)) together with our lockstep driver (`ubdriver.c`) used to produce Paper 1 Figure 1:

```bash
bash experiments/raytracer/scripts/published_driver/build.sh
bash experiments/raytracer/scripts/published_driver/run_queue.sh
```

---

## Citation and Licenses

- **Citation:** See [CITATION.cff](CITATION.cff) for machine-readable metadata citing `rtsampler`, both companion JMLR manuscripts (Speagle, 2026), and Behroozi (2026, *The Open Journal of Astrophysics* 9, [doi:10.33232/001c.165932](https://doi.org/10.33232/001c.165932), arXiv:2510.25824).
- **Software, experiment scripts, and formal proofs:** Licensed under the [MIT License](LICENSE) (`Copyright (c) 2026 Josh Speagle`).
- **Companion manuscripts and online supplements (`papers/`):** Licensed under **Creative Commons Attribution 4.0 International (CC BY 4.0)** ([papers/LICENSE](papers/LICENSE)), matching JMLR's standard licensing. The bundled `jmlr2e.sty` remains under its upstream terms.
- **Unmodified Behroozi (2026) C source files (`experiments/raytracer/scripts/published_driver/raytrace.c`, `raytrace.h`):** Copyright 2025 Peter Behroozi, distributed under the **Apache License, Version 2.0** ([LICENSE-APACHE-2.0](experiments/raytracer/scripts/published_driver/LICENSE-APACHE-2.0)).
