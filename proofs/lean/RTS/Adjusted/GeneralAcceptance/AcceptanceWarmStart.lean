import RTS.Adjusted.GeneralAcceptance.AcceptanceGeneralTargets
import RTS.Adjusted.GeneralAcceptance.RejectionAtMidpointNormal
import RTS.Adjusted.GeneralAcceptance.RejectionExamples

/-!
# Refreshes and warm starts with the bound of `thm:acceptance`
(paper: `cor:acceptance-warm`)

`rate M N K h D = (5 M^{3/2} + N)/4 · K h³/(D - 1)` is the bound of `AccMain.all` for the rejection rate of `K` DKD steps of arc `h`. A trajectory is a word `w`
of steps (`none`) and refreshes of the direction (`some O`), with one test at its end.

* `path`: from the stationary law a trajectory with refreshes anywhere between its steps is rejected with a probability of at most `rate`.
* `chain`: if the word is a palindrome, the chain with these trajectories and a start with a bounded density satisfies `AccTeleFree.Warm` with `ε = rate`.
* `rounds`: the case of `K` rounds of partial refresh, step, partial refresh, with a full refresh between the trajectories.
* `gauss`: the standard normal target, where `rate = 5/4 · K h³/(D - 1)`, with a start from the stationary law restricted to a set. So the hypotheses can hold.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.AccTeleMain

open Sampler GelScore AccDefs AccTelePath TestedPath Refreshes AccTele AccTeleWarm AccTeleFree AccTeleChain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {M N : ℝ}

/-- The bound of `AccMain.all` for the rejection rate of `K` steps of arc `h` in dimension `D`. -/
noncomputable def rate (M N : ℝ) (K : ℕ) (h : ℝ) (D : ℕ) : ℝ := (5 * M ^ (3 / 2 : ℝ) + N) / 4 * K * h ^ 3 / (D - 1)

theorem one_le (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h) (small : M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E)) (K : ℕ) :
    K * (1 - pacc U s h 1) ≤ rate M N K h (Module.finrank ℝ E) := by
  refine (mul_le_mul_of_nonneg_left (AccMainOne.one_step T hD h0 (by linarith)) (Nat.cast_nonneg K)).trans (le_of_eq ?_)
  rw [rate, AccMainRun.pow_eq T.M0.le]; ring

/-- **Refreshes inside a trajectory leave the bound of `thm:acceptance` unchanged.** The refreshes may stand anywhere in the word `w`. -/
theorem path (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h) (small : M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E))
    {w : List (Option (Kernel (Dir E) (Dir E)))} (hw : ∀ O, some O ∈ w → IsMarkovKernel O ∧ IsRefresh O) :
    rej (stat U) (w.map (part U s h)) ≤ ENNReal.ofReal (rate M N (w.countP Option.isNone) h (Module.finrank ℝ E)) := by
  refine (refreshed T.toTar hD h hw).trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (one_le T hD h0 small _)

/-- **Warm starts.** Each iteration applies a kernel `Q` that preserves the stationary law and then the tested trajectory with the palindromic word `w`. For a
start with a density of at most `β` the statements of `AccTeleFree.Warm` hold with the bound of `thm:acceptance` as `ε`. -/
theorem chain {Q : Kernel (Phase E) (Phase E)} [IsMarkovKernel Q] {β : ℝ≥0∞} {μ₀ : Measure (Phase E)} [IsProbabilityMeasure μ₀] (T : Smo U s M N)
    (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h) (small : M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E))
    {w : List (Option (Kernel (Dir E) (Dir E)))} (hw : ∀ O, some O ∈ w → IsMarkovKernel O ∧ IsRefresh O) (hp : w.reverse = w)
    (hQ : Q.Invariant (stat U)) (h₀ : μ₀ ≤ β • stat U) (n : ℕ) :
    Warm (stat U) μ₀ Q (w.map (part U s h)) (paired T.toTar h 1).flipρ.measurable β
      (ENNReal.ofReal (rate M N (w.countP Option.isNone) h (Module.finrank ℝ E))) n :=
  (warm_rate T.toTar hD h hw hp hQ h₀ n (one_le T hD h0 small _)).2

/-- `K` rounds of partial refresh, step, partial refresh in every trajectory, and a new direction before every trajectory. -/
theorem rounds [Nontrivial E] {β : ℝ≥0∞} {μ₀ : Measure (Phase E)} [IsProbabilityMeasure μ₀] (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ}
    (h0 : 0 ≤ h) (small : M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E)) (K : ℕ) {ν : ℝ} (hν : ν ≠ 0) (h₀ : μ₀ ≤ β • stat U) (n : ℕ) :
    Warm (stat U) μ₀ (lift (Kernel.const (Dir E) (unif E))) ((AccTeleEx.rounds (partialO E ν) K).map (part U s h))
      (paired T.toTar h 1).flipρ.measurable β (ENNReal.ofReal (rate M N K h (Module.finrank ℝ E))) n := by
  refine (AccTeleEx.partial_warm T.toTar hD h K hν h₀ n).mono ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (one_le T hD h0 small K)

/-- **Example.** The standard normal target with `M = 1` and `N = 0`, and the start from the stationary law restricted to a set `A` of positive probability.
Every trajectory is rejected with a probability of at most `5/4 · K h³/(D - 1)` divided by the probability of `A`. -/
theorem gauss [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h) (small : h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E)) (K : ℕ) {ν : ℝ}
    (hν : ν ≠ 0) {A : Set (Phase E)} (hA : stat (fun x : E => ‖x‖ ^ 2 / 2) A ≠ 0) (n : ℕ) :
    Warm (stat fun x : E => ‖x‖ ^ 2 / 2) (ProbabilityTheory.cond (stat fun x : E => ‖x‖ ^ 2 / 2) A) (lift (Kernel.const (Dir E) (unif E)))
      ((AccTeleEx.rounds (partialO E ν) K).map (part (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) h))
      (paired (AccPointEx.gauss (E := E)).toTar h 1).flipρ.measurable (stat (fun x : E => ‖x‖ ^ 2 / 2) A)⁻¹
      (ENNReal.ofReal (5 / 4 * K * h ^ 3 / (Module.finrank ℝ E - 1))) n := by
  haveI := prob (AccPointEx.gauss (E := E)).toTar hD
  haveI := ProbabilityTheory.cond_isProbabilityMeasure hA
  have w := rounds (AccPointEx.gauss (E := E)) hD h0 (by rwa [one_mul]) K hν (start_cond A) n
  have e : rate 1 0 K h (Module.finrank ℝ E) = 5 / 4 * K * h ^ 3 / (Module.finrank ℝ E - 1) := by rw [rate, one_rpow]; ring
  rwa [e] at w

end RTS.AccTeleMain
