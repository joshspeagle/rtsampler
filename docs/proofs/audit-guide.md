# 30-Minute Audit Guide

You can check every main-paper result in both companion manuscripts in roughly 30 minutes without reading the 1,429 internal Lean modules.

## Step 1: Run Automated Checks (5 Minutes)

1. **Cross-check ledgers and citations.** From the repository root, run `python3 proofs/check_ledger.py` to confirm every numbered statement resolves to a ledger row and every `\lean{Module.theorem}` tag matches a checked declaration.
2. **Run the full verification script.** Execute `bash proofs/check.sh` to compile `RTS` with Lake, run `proofs/lean/Audit.lean` (zero `sorry`, standard axioms only), execute all 18 [SymPy suites](sympy-suites.md), and re-run the ledger check.
3. **Note first-run build requirements.** On a fresh machine, install `elan` first; the first build downloads the pinned Lean toolchain and prebuilt Mathlib caches (about 8 GB) and can take a few hours before subsequent incremental runs become fast. Set `RTS_PYTHON` if your Python environment with `sympy`, `mpmath`, `numpy`, `scipy`, and `pytest` is not `python3`.

```bash
python3 proofs/check_ledger.py
bash proofs/check.sh
```

To re-verify every compiled `.olean` proof term independently of Lean's kernel using three external type-checkers (`nanoda`, `con-ron`, and `con-leche`, roughly 1 to 2 hours and 9 GB RAM), run:

```bash
bash proofs/recheck.sh
```

Expected success output from `Audit.lean` reports `audited 16854 theorems in 1446 modules: standard axioms only` (`propext`, `Classical.choice`, and `Quot.sound`).

## Step 2: Read the 25 Main-Paper Wrappers (15 Minutes)

Each wrapper quotes the printed paper statement in its docstring, defines its mathematical objects in `section Definitions`, and proves a final `theorem` calling the internal library. Check that each theorem's hypotheses and conclusion match the printed statement:

- **Paper 1 (13 wrappers):** Open the [Paper 1 wrapper index](paper1/index.md) covering Algorithm 1 and Propositions/Theorems 1 through 12.
- **Paper 2 (12 wrappers):** Open the [Paper 2 wrapper index](paper2/index.md) covering Algorithms 1 and 2 and Propositions/Theorems 1 through 11.

Together these 25 unique files cover 26 rows in the manuscript summary tables because `AutomaticStep.lean` proves both Algorithm 2 and Theorem 7. Counting appendix and shared-table files, 36 files are imported in total under `proofs/lean/RTS/Paper/`. Documented prose-to-Lean scope differences live directly on each wrapper page and in the [Interactive Proof Explorer](explorer.md).

## Step 3: Inspect Core Definitions and Conventions (10 Minutes)

Verify that the 12 foundational definitions match your reading of the mathematics by opening [Core Definitions (12)](core-definitions.md). Keep these global formalization conventions in mind while reading:

- **Abstract inner product spaces:** Theorems stated on $\mathbb{R}^D$ are proved in arbitrary finite-dimensional real inner product spaces using the maximum norm on $(x, v)$ pairs (equivalent to Euclidean norm up to $\sqrt{2}$).
- **Unit-speed ray-tracer scaling:** Internal ray-tracer modules scale velocity to unit length and measure steps by arc length $\sqrt{D}\,h$; `Algorithm.lean` proves equivalence with the paper's $|v| = \sqrt{D}$ convention.
- **Noise factors and limits:** Noise of covariance $C$ is written $K\zeta$ for any $KK^\top = C$. Limits use ultrafilters instead of extracted subsequences, and continuous-time SDE limits state the limit semigroup and generator directly because Mathlib lacks stochastic integrals.
- **Self-contained classical tools:** Harris's theorem (with explicit constants) and Gaussian Poincaré inequalities are proved inside Lean instead of assumed as axioms.
- **Exact numerical constants:** Lean proves defining equations and inequalities, while the 18 [SymPy suites](sympy-suites.md) certify numerical digits and series expansions.

Once all three steps pass, you have checked both the formal proofs and the prose-to-Lean boundary for every main-paper result.
