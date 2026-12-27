# Formal Proof Archive

Every numbered proposition, theorem, lemma, corollary, and algorithm in both companion manuscripts and their unified online supplements is machine-checked in Lean 4 and cross-verified with SymPy symbolic and interval-arithmetic test suites.

## Archive Summary

- **Lean 4 modules:** 1,663 `.lean` files under `proofs/lean/RTS/` (1,645 non-index modules inside the 16 topic folders, plus 16 topic index files and 2 paper-collection index files `RayTracer.lean` and `Thermostat.lean`), totaling 408,883 lines.
- **Checked declarations:** 21,726 audited declarations (18,248 explicit `theorem` declarations plus generated instances and structure fields), with 0 `sorry`.
- **Axiom footprint:** Only Lean's three standard axioms (`propext`, `Classical.choice`, and `Quot.sound`) across the full dependency graph including Mathlib, audited by `proofs/lean/Audit.lean`.
- **Independent kernel checks:** Three external type-checkers (`nanoda`, `con-ron`, and `con-leche`) re-verify every compiled `.olean` proof term via `bash proofs/recheck.sh`.
- **Algebraic suites:** 18 SymPy and interval-arithmetic test suites under `proofs/sympy/` certify exact series expansions, coefficients, and numerical digits.
- **Paper-to-proof coverage:** 129 ledger statements in total (77 for Paper 1 in `proofs/LEDGER_raytracer.md` and 52 for Paper 2 in `proofs/LEDGER_thermostat.md`).

## Audit Funnel

You can verify all main-paper claims without reading 1,600+ internal proof modules:

<div class="rts-funnel" role="list" aria-label="Lean 4 audit funnel">
  <div class="rts-funnel-step" role="listitem">
    <strong>1,663 Lean files</strong>
    <span>Full internal library (408,883 lines, 21,726 audited declarations, 0 sorry)</span>
  </div>
  <div class="rts-funnel-step" role="listitem">
    <strong>33 imported paper files</strong>
    <span>Main-paper, appendix, and shared-table wrappers under <code>RTS/Paper/</code></span>
  </div>
  <div class="rts-funnel-step rts-funnel-step--focus" role="listitem">
    <strong>25 main-paper wrappers + 12 core definitions</strong>
    <span>13 Paper 1 + 12 Paper 2 wrappers covering 26 summary-table rows (~30 min human audit)</span>
  </div>
</div>

## Browse the Archive

<div class="rts-grid">
  <div class="rts-card rts-card-accent-amber">
    <h3><a href="audit-guide.md">30-Minute Audit Guide</a></h3>
    <p>Follow the three-step referee workflow: automated checks, 25 main-paper wrappers, and 12 core definitions.</p>
  </div>
  <div class="rts-card rts-card-accent-ray">
    <h3><a href="explorer.md">Interactive Proof Explorer</a></h3>
    <p>Search and filter all 129 statements and click nodes in the 16-topic Lean import dependency graph.</p>
  </div>
  <div class="rts-card rts-card-accent-ray">
    <h3><a href="paper1/index.md">Paper 1 Wrappers (Ray Tracer)</a></h3>
    <p>Inspect all 13 main-paper wrappers and links to the 77-statement Paper 1 ledger.</p>
  </div>
  <div class="rts-card rts-card-accent-thermo">
    <h3><a href="paper2/index.md">Paper 2 Wrappers (Thermostat)</a></h3>
    <p>Inspect all 12 main-paper wrappers (including <code>AutomaticStep.lean</code> for Alg. 2 and Thm. 7) and the 52-statement Paper 2 ledger.</p>
  </div>
  <div class="rts-card rts-card-accent-amber">
    <h3><a href="core-definitions.md">Core Definitions (12)</a></h3>
    <p>Audit the 12 foundational Lean definitions connecting mathematical notation to formalized code.</p>
  </div>
  <div class="rts-card rts-card-accent-thermo">
    <h3><a href="sympy-suites.md">SymPy Test Suites (18)</a></h3>
    <p>Browse the 18 symbolic and interval-arithmetic suites verifying exact expansions and constants.</p>
  </div>
</div>

## What Lean Checks and What Sits Outside Lean

- **Verified by Lean 4 and external kernels:** Every logical deduction from explicit `section Definitions` and theorem hypotheses to the stated conclusion passes Lean's kernel, `Audit.lean`, and the three external checkers with zero `sorry`.
- **Verified by human review:** A proof checker cannot confirm that an English claim printed in a manuscript says the exact same thing as its Lean signature. The 25 wrapper pages quote each printed statement beside its formal declaration so reviewers can inspect any difference directly.
- **Verified by SymPy:** Lean proves the defining equation or inequality; the 18 SymPy suites certify numerical digits, series coefficients, and interval bounds.
- **Outside the formal proof scope:** Runtime heuristics and software engineering pieces sit outside the theorems, including Adam mode-finding descent, multi-phase warm-up loops, randomized power-iteration loops inside the sampler implementation, and JAX optimizer code. Each wrapper index documents exact scope differences between prose and Lean.
