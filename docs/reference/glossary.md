# Glossary

Preferred terminology matches `papers/common/macros_common.tex` so the documentation, manuscripts, and formal proofs share one vocabulary. Code identifiers and printed stdout strings retain their exact spelling from the Python package.

## Canonical Manuscript Terminology

| Use | Avoid | Meaning |
|---|---|---|
| Gaussian | normal | Target densities, velocity variables, score errors, and Gaussian noise (except inside Python identifiers or docstrings quoting NumPy/JAX names). |
| observation | datum | One data record $i \in \{1, \dots, N\}$ contributing $L_i(x)$ to the negative log posterior. Printed stdout from `rtsampler` still displays `datum-gradients`. |
| sample, effective sample size | draw, effective draw | One MCMC output state or the count of independent samples with equivalent Monte Carlo variance. The Python attribute remains `result.draws`. |
| Metropolis-adjusted, unadjusted | tested, "a test" | Whether an accept/reject step corrects discretization error. The Python function name remains `raytrace.sample_tested`. |
| oracle query | answer | One evaluation of a noisy score oracle in Paper 1 and Paper 2 minimax lower bounds. |
| negative log posterior $L$ | loss | Objective $L(x) = -\log \pi(x) + \text{const}$. The Python API keeps `core.from_losses`, `model.loss`, `datum_loss`, and `prior_loss`. |
| stationary distribution | law | Invariant probability distribution of a Markov chain (except the module name `rtsampler.laws`). |

## Algorithm, Diagnostic, and Proof Terms

| Term | Meaning |
|---|---|
| **axiom audit** | Automated verification in `proofs/lean/Audit.lean` confirming that every theorem in `RTS` and its Mathlib dependencies uses only `propext`, `Classical.choice`, and `Quot.sound` with zero `sorry`. |
| **excess noise** | Mean positive part by which the estimated half-batch noise eigenvalues exceed the damping cap $c$ (see [defaults](defaults.md)). Printed in `directional.sample` reports and checked against the theoretical limit from Paper 2 Theorem 7. |
| **external type-checker** | Standalone proof-term verifier (`nanoda`, `con-ron`, or `con-leche`) run by `proofs/recheck.sh` to re-check compiled `.olean` proofs independently of the Lean 4 kernel. |
| **Gram dual** | Reformulation that computes functions of a rank-at-most-$(B-1)$ empirical covariance matrix via eigendecomposition of a $(B/2) \times (B/2)$ matrix of score inner products, avoiding any $D \times D$ matrix. |
| **implicit friction** | Effective damping $\gamma_n = \sigma^2 h / 2$ generated automatically in constant-speed ray tracing when tangent projection onto the velocity sphere removes the component of isotropic gradient noise parallel to $v$. |
| **noise-aligned thermometer** | Diagnostic $\hat{T} = (v \cdot \hat{u})^2$ measuring squared pre-kick velocity along the normalized difference $\hat{u}$ between two disjoint mini-batch halves. Its expectation is $1$ at equilibrium because the exact score cancels inside $\bar{g}_1 - \bar{g}_2$. |
| **split-batch cross-fitting** | Partitioning each mini-batch of even size $B$ into two disjoint halves of size $B/2$. Each half estimates the damping operator applied to the other half's score, cancelling leading-order fluctuation heating. |
| **subspace collapse** | Failure mode of scalar kinetic-energy regulators under anisotropic or low-rank noise (such as $D > N$), where excess heat on data-rich directions cancels cooling on quiet directions and drives velocity variance in quiet subspaces toward zero. |
| **wrapper** | Paper-facing Lean file under `proofs/lean/RTS/Paper/` that quotes one numbered paper statement in its docstring, states its mathematical definitions, and invokes the internal proof library in one final `theorem`. |

See [shared notation](notation.md) for mathematical symbols and the [diagnostics guide](../guide/diagnostics.md) for operational warning remedies.
