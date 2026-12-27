# rtsampler

`rtsampler` (v0.2.1) is a Python and JAX package for self-tuning Markov chain Monte Carlo (MCMC) sampling with exact and mini-batch gradients. The repository pairs the installable package with two companion manuscripts prepared for the *Journal of Machine Learning Research* (Speagle, 2026) and a machine-checked Lean 4 and SymPy proof archive covering every numbered statement.

- **Paper 1 (Constant-Speed Ray Tracer):** *Constant-Speed Ray Tracing MCMC: Implicit Friction, Scaling Limits, and Boundaries Under Exact and Noisy Gradients* analyzes the constant-speed sampler of Behroozi (2026). Fixing velocity speed to $|v| = \sqrt{D}$ turns isotropic gradient noise into zero-lag scalar friction $\gamma_n = \sigma^2 h / 2$ while preventing energy divergence in steep tails.
- **Paper 2 (Directional Thermostat):** *Self-Tuning Matrix-Free Directional Friction for Stochastic Gradient MCMC* releases the fixed-speed sphere into unconstrained Gaussian velocity space. Two disjoint mini-batch halves cancel leading-order fluctuation heating, remove skewness mean shifts through pre-kick damping, and calibrate step sizes automatically in $O(BD)$ memory.
- **Formal Verification Archive:** Every numbered theorem, proposition, lemma, corollary, and algorithm in both manuscripts and their online supplements is formalized in Lean 4 and cross-checked with SymPy algebraic suites and three independent external proof checkers.

<!-- BEGIN GENERATED ARCHIVE STATS -->
<!-- END GENERATED ARCHIVE STATS -->

## Where to Start

<div class="rts-grid">
  <div class="rts-card rts-card-accent-ray">
    <h3><a href="concepts/index.md">Concepts &amp; Physics</a></h3>
    <p>Build geometric and statistical intuition for constant-speed ray tracing, implicit noise friction, split-batch directional damping, and the six mirror pairs linking both papers.</p>
    <p><a href="concepts/ray-tracing-physics.md">Paper 1 Physics</a> · <a href="concepts/directional-thermostat.md">Paper 2 Thermostat</a></p>
  </div>
  <div class="rts-card rts-card-accent-amber">
    <h3><a href="proofs/explorer.md">Proof Archive &amp; Explorer</a></h3>
    <p>Search all 129 formalized statements, inspect the 16-topic Lean 4 import graph, or follow the 30-minute audit guide for referees.</p>
    <p><a href="proofs/index.md">Archive Overview</a> · <a href="proofs/audit-guide.md">Audit Guide</a></p>
  </div>
  <div class="rts-card rts-card-accent-thermo">
    <h3><a href="guide/quickstart.md">User Guide</a></h3>
    <p>Install <code>rtsampler</code>, choose between <code>directional.sample</code> and <code>raytrace.sample</code>, read diagnostic summaries, and reproduce paper figures.</p>
    <p><a href="guide/install.md">Install</a> · <a href="guide/choosing-a-sampler.md">Choosing a Sampler</a></p>
  </div>
  <div class="rts-card rts-card-accent-ray">
    <h3><a href="api/index.md">API Reference</a></h3>
    <p>Look up signatures, array shapes, defaults, and closed-form Gaussian laws across samplers, models, diagnostics, and utilities.</p>
    <p><a href="api/samplers.md">Samplers</a> · <a href="api/diagnostics-and-laws.md">Diagnostics &amp; Laws</a></p>
  </div>
</div>

## Quickstart Example

Run four chains of the self-tuning directional thermostat on a hierarchical logistic regression (44 parameters, 500 observations, batch size $B = 32$):

```python
import jax
from rtsampler import diagnostics, directional

jax.config.update("jax_enable_x64", True)
result = directional.sample(
    model, jax.random.key(0), n_steps=50_000, batch_size=32, observe=observe
)
print(result)
print(diagnostics.summary(result.draws, result.cost, ["intercept", "slope"]))
```

Install with `python -m pip install .` (Python 3.12 or later). See the [Quickstart](guide/quickstart.md) for runnable model setup, verbatim diagnostic output, and a tall-data `raytrace.sample` example.

## How This Work Was Built and Checked

The proofs, software, experiments, and manuscript drafts in `rtsampler` were developed with extensive AI assistance. Early exploration began as a summer student project, followed by prose-first drafting and blind checks separating theoretical derivations from numerical tests. Formalizing every statement in Lean 4 caught subtle missing hypotheses that prose review missed and made every proof step mechanically checkable.

A formal proof checker still leaves two questions to human judgment. It cannot verify that a Lean signature matches the prose claim printed in a paper, and it does not cover runtime heuristics such as mode finding, multi-phase warm-up loops, or optimizer code. Each numbered result therefore maps to one paper-facing Lean wrapper file and to a short list of 12 core definitions, summarized in the [30-minute audit guide](proofs/audit-guide.md).

## Citation and Licenses

- **Code, experiments, and proof archive:** Released under the MIT License (`Copyright (c) 2026 Josh Speagle`).
- **Companion manuscripts and online supplements:** Released under Creative Commons Attribution 4.0 International (CC BY 4.0).
- **Published C baseline:** Includes the unmodified `raytrace.c` and `raytrace.h` files of Behroozi (2026) under the Apache License, Version 2.0.

See [Papers, Licenses & Citing](reference/papers-and-citing.md) for BibTeX metadata and upstream attributions.
