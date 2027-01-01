# Machine-Checked Proofs

This directory holds the Lean 4 and SymPy proof archive backing both companion manuscripts:

- **Paper 1 (Constant-Speed Ray Tracing MCMC):** entry index `lean/RTS/Paper/RayTracer.lean`, ledger [LEDGER_raytracer.md](LEDGER_raytracer.md) (77 statements: 12 main-paper results, 2 algorithms, 63 supplement statements).
- **Paper 2 (Self-Tuning Matrix-Free Directional Friction):** entry index `lean/RTS/Paper/Thermostat.lean`, ledger [LEDGER_thermostat.md](LEDGER_thermostat.md) (52 statements: 11 main-paper results, 2 algorithms, 39 supplement statements).

Every statement cited in prose maps one-to-one into its ledger, and every file imported by `lean/RTS/Paper/RayTracer.lean` or `lean/RTS/Paper/Thermostat.lean` quotes one numbered statement beside its Lean signature.

## Running the Verification Suite

From the repository root:

```bash
python3 proofs/check_ledger.py
bash proofs/check.sh
```

`check.sh` builds `RTS` with Lake, checks the full dependency graph (including Mathlib) for axioms and `sorry` (`audited 21950 theorems in 1691 modules: standard axioms only`), runs all 18 SymPy algebraic test suites (`proofs/sympy/`), and verifies that both ledgers match their LaTeX sources (`proofs/check_ledger.py`). The first run compiles every module and takes a few hours; later runs rebuild only modified modules.

On a new machine, install [elan](https://github.com/leanprover/elan) first. The first run downloads the pinned Lean toolchain (`lean/lean-toolchain`) and prebuilt Mathlib caches (about 8 GB) into `${RTS_LEAN_BUILD:-$HOME/.cache/rts-verify/lean}`. Set `RTS_PYTHON` if your Python environment with `sympy`, `mpmath`, `numpy`, `scipy`, and `pytest` (or `pip install ".[proofs]"`) is not `python3`.

To re-check every compiled proof term independently of Lean's kernel with three external type-checkers (`nanoda`, `con-ron`, and `con-leche`, 1 to 2 hours, ~9 GB RAM):

```bash
bash proofs/recheck.sh
```

## Quick Verification Guide (~30 Minutes)

You can check all main-paper results without reading the 1,600+ internal modules:

1. **Automated checks (5 minutes):** Run `python3 proofs/check_ledger.py` and `bash proofs/check.sh` to confirm that every paper statement matches its ledger entry, every `\lean{Module.theorem}` tag resolves, all proofs depend only on standard axioms with zero `sorry` (`Audit.lean`), and all 18 SymPy suites pass.
2. **Paper-facing wrappers (15 minutes):** Read the 25 main-paper wrapper files: 13 for Paper 1 (`lean/RTS/Paper/RayTracer.lean`) and 12 for Paper 2 (`lean/RTS/Paper/Thermostat.lean`). These cover 26 rows in the paper summary tables because `AutomaticStep.lean` proves both Algorithm 2 (`alg:step`) and Theorem 7 (`thm:automatic`); 35 files are imported in total once appendix and shared-table files are included. Each wrapper quotes the printed result in its module docstring, defines its mathematical objects in `section Definitions`, and proves a final `theorem` that calls the internal library.
3. **Core definitions & conventions (10 minutes):** Confirm that the 12 core Lean definitions below match the intended mathematics.

### Core Definitions to Inspect

| File under `lean/RTS/` | Definition |
|---|---|
| `Dynamics/Step/ExactKick.lean`, `Dynamics/Step/RayTracer.lean` | Kick, drift, move sequence, energy error, law $\pi \otimes \mathrm{Unif}$ |
| `Basics/Metropolis/PairedMapsExactness.lean` | General Metropolis-adjusted paired-map sampler |
| `Basics/MarkovChains/ReversibleChains.lean` | Markov chain, squared jumps, asymptotic variance |
| `Bias/RadialTargets/RegularTargets.lean` | Regular target class for exact and weak-noise bias |
| `Bias/RandomLength/NoisyNearClean.lean`, `Bias/RandomLength/ErgodicInfiniteSupport.lean` | Noise levels and trajectory-length laws |
| `Directional/StepRule/TwoHalvesDamping.lean`, `Directional/StepRule/StepRuleStatement.lean` | Split-batch directional thermostat step and automatic step rule |
| `Models/PoissonModels/ModelDefs.lean`, `Models/ModelAlgorithm/CheckedAgainstUnchecked.lean` | Descent-field model class and tail-checked step |
| `Optimality/LowerBound/NoisyScoreFamily.lean` | Noisy-score oracle family for minimax lower bounds |
| `LargeData/ReferencePath/LargeDataDefs.lean` | Large-$N$ dataset, algorithm, and reference chain |
| `Adjusted/GeneralAcceptance/AcceptanceDefs.lean` | Target class, trajectory, and acceptance rate |
| `Directional/MiniBatchBias/MiniBatchTorusSpace.lean` | Target classes for mini-batch bias bounds |
| `Cost/AdaptiveRuns/GaussianOracle.lean`, `Cost/Subsampling/BatchMethods.lean`, `Cost/CostLaw/EffectiveSampleCost.lean` | Adaptive Gaussian score oracles, mini-batch methods, and effective-sample cost |

### High-Level Formalization Conventions

- **Abstract inner product space:** Results stated on $\mathbb{R}^D$ are proved in any finite-dimensional real inner product space, using the maximum norm on $(x, v)$ pairs (equivalent to Euclidean norm up to $\sqrt{2}$).
- **Unit-speed ray-tracer scaling:** Internal ray-tracer modules scale velocities to unit length and measure steps by arc length $\sqrt{D}\,h$; `RTS/Paper/RayTracer/Algorithm.lean` proves equivalence with the $\lvert v\rvert = \sqrt{D}$ convention used in the paper.
- **Noise factor & limits:** Noise with covariance $C$ is written $K\zeta$ with any $KK^\top = C$, limits use ultrafilters instead of extracted subsequences, and continuous-time SDE limits state the limit semigroup and generator directly (because Mathlib does not include stochastic integrals).
- **Self-contained classical steps:** Harris's theorem (with explicit constants) and Gaussian Poincaré inequalities are proved directly in Lean rather than assumed as axioms.
- **Exact symbolic constants:** Lean proves the defining equation or inequality; SymPy and interval arithmetic in `proofs/sympy/` certify numerical digits and series expansions.

## Directory Contents

| Path | Content |
|---|---|
| `LEDGER_raytracer.md` | Statement-by-statement map of all 77 numbered results and algorithms in Paper 1 and its Online Supplement. |
| `LEDGER_thermostat.md` | Statement-by-statement map of all 52 numbered results and algorithms in Paper 2 and its Online Supplement. |
| `lean/RTS/Paper/` | Paper-facing statement files for Paper 1 (`RayTracer/`) and Paper 2 (`Thermostat/`). |
| `lean/RTS/<Topic>/<Group>/` | Internal proof library (1,691 `.lean` files total: 1,673 non-index modules + 18 topic index files). |
| `lean/INDEX.md` | Topic-ordered one-line index of all non-index Lean modules. |
| `lean/Audit.lean` | Full-graph dependency audit checking only `propext`, `Classical.choice`, `Quot.sound` and zero `sorry`. |
| `lean/names.txt` | Tracked declaration list; `check_ledger.py` fails if any tracked declaration disappears. |
| `lean/modules.tsv` | Map from short module keys used in `\lean{Module.theorem}` citations to paths under `lean/RTS/`. |
| `sympy/` | 18 SymPy and interval-arithmetic test suites verifying exact algebraic expansions, coefficients, and closed forms. |
| `check_ledger.py` | Cross-checks paper LaTeX sources, ledgers, `\lean{...}` tags, Lean declarations, and SymPy tests. |
| `check.sh` | Runs the Lean build, axiom audit, SymPy test suite, and ledger cross-check. |
| `recheck.sh` | Re-verifies all compiled `.olean` proofs using `nanoda`, `con-ron`, and `con-leche`. |

## Topics

| Topic | Content | Non-index modules |
|---|---|---:|
| `Basics` | General facts not specific to one sampler | 34 |
| `Dynamics` | One kick, one step, the flow; energy error on Gaussian and product targets | 100 |
| `Concentration` | High-dimensional Gaussian target with noise at a fixed step | 135 |
| `Directional` | Directional thermostat: damping, step rule, second-order bias | 95 |
| `Bias` | Stationary distribution of the ray tracer with exact gradients and weak noise | 229 |
| `Cost` | Information bounds for noisy scores and effective-sample cost | 39 |
| `HighDim` | Exact gradients in high dimension | 80 |
| `Collapse` | Low-rank noise: small-step limit and collapse | 74 |
| `Accuracy` | Mixing rates and accuracy of the mini-batch chain | 199 |
| `Models` | Regressions, neural networks, and hierarchical models | 81 |
| `Langevin` | Strong noise and small steps: kinetic Langevin scaling limit | 125 |
| `Adjusted` | Metropolis-adjusted trajectories, trees, and acceptance rates | 130 |
| `Optimality` | Minimax lower bounds for averages and attainment by the directional thermostat | 108 |
| `LargeData` | Near-Gaussian posteriors, warm-up, large-$N$ limits, and long runs | 176 |
| `Paper` | Numbered statements of both papers, each next to its Lean signature | 63 |
| `Extras` | Auxiliary lemmas outside the main paper statements | 5 |

Total: 1,673 non-index modules plus 18 topic index files (1,691 `.lean` files under `lean/RTS/`). Every file imports only modules from its own topic or topics above it.

## License

All Lean 4 sources, SymPy tests, and verification scripts in this directory are released under the repository root [MIT License](../LICENSE).
