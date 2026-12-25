import RTS.Adjusted.GeneralAcceptance.RejectionTelescoping
import RTS.Adjusted.GeneralAcceptance.WarmStartUntested

/-!
# Warm starts and refreshes for the ray tracer
(paper: `cor:acceptance-warm`)

The chain repeats the following iteration. A kernel `Q` that preserves the stationary law moves the state. Examples are a full or a partial refresh of
the direction (`refresh_invariant`) and the identity. Then `K` DKD steps of arc `h` with exact gradients follow, with one test at the end.

* `warm_refreshed`: refreshes of the direction are placed between the steps in a palindromic order. The rejection rate in the stationary law is at most
  `ε = K (1 - pacc U s h 1)`, and the statements of `AccTeleFree.Warm` hold with this `ε` for a start with a density of at most `β`: the mean rejection
  probability at every iteration is at most `β ε`, and in `n` iterations the mean number of rejections, the probability of any rejection and the distance in
  total variation to the chain without the test are at most `n β ε`.
  `warm_rate` is the same with any bound `ε` for this number, for example the one of `thm:acceptance`.
* `warm`: without such refreshes the same holds with `ε = 1 - pacc U s h K`. The chain is then `P` of `thm:exactness` after `Q`.
* `untested`: from the stationary law, `n` trajectories without the test move the law by at most `n (1 - pacc U s h K)`.

`start_prod` and `start_cond` give starts with a bounded density.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.AccTeleChain

open Sampler GelScore AccDefs AccTelePath TestedPath Refreshes ExactChain AccTele AccTeleWarm AccTeleFree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {M : ℝ}

/-! ### Kernels between the trajectories, and starts -/

/-- A refresh of the direction preserves the stationary law. The full refresh and the partial refresh satisfy the hypothesis
(`Refreshes.full_isRefresh`, `Refreshes.partial_isRefresh`). -/
theorem refresh_invariant (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) {O : Kernel (Dir E) (Dir E)} [IsMarkovKernel O] (hO : IsRefresh O) :
    (lift O).Invariant (stat U) := by
  have st := stat_rho T
  haveI : IsProbabilityMeasure (rho fun x => U x + log (∫ x, exp (-U x))) := st ▸ prob T hD
  rw [st]; exact lift_invariant hO

/-- **A start with a bounded density**: a position with a density of at most `β` with respect to the target, and an independent uniform direction. -/
theorem start_prod {ν₀ : Measure E} [SFinite ν₀] {β : ℝ≥0∞} (hβ : β ≠ ∞) (T : Tar U s M) (h : ν₀ ≤ β • law U) : ν₀.prod (unif E) ≤ β • stat U := by
  haveI := T.prob
  haveI : SFinite (β • law U) := by
    haveI := Measure.smul_finite (law U) hβ; infer_instance
  rw [stat, ← Measure.prod_smul_left]
  exact Measure.prod_mono h le_rfl

/-- The stationary law restricted to a set of probability `p` has a density of at most `1 / p`. -/
theorem start_cond (A : Set (Phase E)) : ProbabilityTheory.cond (stat U) A ≤ (stat U A)⁻¹ • stat U := by
  rw [ProbabilityTheory.cond]
  exact Measure.le_iff.mpr fun B _ => by
    simp only [Measure.smul_apply, smul_eq_mul]; gcongr; exact Measure.restrict_le_self

/-! ### Warm starts -/

variable {Q : Kernel (Phase E) (Phase E)} [IsMarkovKernel Q] {β : ℝ≥0∞} {μ₀ : Measure (Phase E)} [IsProbabilityMeasure μ₀]

/-- **Warm starts with refreshes inside the trajectories.** The word `w` lists the segments of a trajectory: `none` is a DKD step of arc `h`, and `some O` is
a refresh of the direction. The rejection rate `ε` is the number of steps times the rejection rate of one step. -/
theorem warm_refreshed (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) {w : List (Option (Kernel (Dir E) (Dir E)))}
    (hw : ∀ O, some O ∈ w → IsMarkovKernel O ∧ IsRefresh O) (hp : w.reverse = w) (hQ : Q.Invariant (stat U)) (h₀ : μ₀ ≤ β • stat U) (n : ℕ) :
    Warm (stat U) μ₀ Q (w.map (part U s h)) (paired T h 1).flipρ.measurable β
      ((w.countP Option.isNone : ℕ) * ENNReal.ofReal (1 - pacc U s h 1)) n :=
  haveI := prob T hD
  warm_of flip_flip (paired T h 1).flipρ (by rw [← List.map_reverse, hp]) (segment_part T hD h hw) hQ h₀ (refreshed T hD h hw) n

/-- **Refreshes and warm starts with a given bound for the rejection rate.** Let `ε` be at least the number of steps times the rejection rate of one step in
the stationary law, as `thm:acceptance` provides it. Then a trajectory with refreshes inside is rejected with a probability of at most `ε` in the
stationary law, and the statements of `Warm` hold with this `ε`. -/
theorem warm_rate (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) {w : List (Option (Kernel (Dir E) (Dir E)))}
    (hw : ∀ O, some O ∈ w → IsMarkovKernel O ∧ IsRefresh O) (hp : w.reverse = w) (hQ : Q.Invariant (stat U)) (h₀ : μ₀ ≤ β • stat U) (n : ℕ)
    {ε : ℝ} (hε : (w.countP Option.isNone : ℕ) * (1 - pacc U s h 1) ≤ ε) :
    rej (stat U) (w.map (part U s h)) ≤ ENNReal.ofReal ε ∧
      Warm (stat U) μ₀ Q (w.map (part U s h)) (paired T h 1).flipρ.measurable β (ENNReal.ofReal ε) n := by
  have b : (w.countP Option.isNone : ℕ) * ENNReal.ofReal (1 - pacc U s h 1) ≤ ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]; exact ENNReal.ofReal_le_ofReal hε
  exact ⟨(refreshed T hD h hw).trans b, (warm_refreshed T hD h hw hp hQ h₀ n).mono b⟩

/-- **Warm starts.** With `K` steps and one test, the chain is the kernel `P` of `thm:exactness` after `Q`, and `ε` is one minus its acceptance rate. -/
theorem warm (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (K : ℕ) (hQ : Q.Invariant (stat U)) (h₀ : μ₀ ≤ β • stat U) (n : ℕ) :
    haveI := prob T hD
    chain Q [seg U s h K] (paired T h K).flipρ.measurable = adjusted (paired T h K) ∘ₖ Q ∧
      Warm (stat U) μ₀ Q [seg U s h K] (paired T h K).flipρ.measurable β (ENNReal.ofReal (1 - pacc U s h K)) n := by
  haveI := prob T hD
  refine ⟨(warm_paired (β := β) (paired T h K) hQ h₀ n).1, ?_⟩
  exact warm_of flip_flip (paired T h K).flipρ rfl (fun κ hκ => by rw [List.mem_singleton.mp hκ]; exact segment T hD h K) hQ h₀ (rej_seg T hD h K).le n

/-- **The sampler without the test, from the stationary law**: after `n` trajectories its law differs from the stationary law by at most `n` times the
rejection rate of a trajectory, on every event. -/
theorem untested (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (K : ℕ) (hQ : Q.Invariant (stat U)) (n : ℕ) {A : Set (Phase E)}
    (hA : MeasurableSet A) :
    stat U A ≤ ((unadj Q [seg U s h K] ^ n) ∘ₘ stat U) A + n * ENNReal.ofReal (1 - pacc U s h K) ∧
      ((unadj Q [seg U s h K] ^ n) ∘ₘ stat U) A ≤ stat U A + n * ENNReal.ofReal (1 - pacc U s h K) := by
  haveI := prob T hD
  obtain ⟨e, w⟩ := warm (β := 1) (μ₀ := stat U) T hD h K hQ (by rw [one_smul]) n
  have i : (chain Q [seg U s h K] (paired T h K).flipρ.measurable ^ n) ∘ₘ stat U = stat U := by
    rw [e]
    have hi : (adjusted (paired T h K) ∘ₖ Q).Invariant (stat U) := (ExactChain.invariant (paired T h K)).comp hQ
    induction n with
    | zero => exact law_zero _ _
    | succ n ih => rw [law_succ, ih (warm (β := 1) (μ₀ := stat U) T hD h K hQ (by rw [one_smul]) n).2]; exact hi
  have := w.untested A hA
  rwa [i, one_mul] at this

omit [IsMarkovKernel Q] [IsProbabilityMeasure μ₀] in
/-- The chain `P` of `thm:exactness` itself, without a kernel between the trajectories: after `n` iterations its law has a density of at most `β`, and the
next trajectory is rejected with a mean probability of at most `β (1 - pacc U s h K)`. -/
theorem warm_adjusted (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (K : ℕ) (h₀ : μ₀ ≤ β • stat U) (n : ℕ) :
    haveI := prob T hD
    (adjusted (paired T h K) ^ n) ∘ₘ μ₀ ≤ β • stat U ∧
      ∫⁻ z, (1 - acc (en U s h K) z) ∂((adjusted (paired T h K) ^ n) ∘ₘ μ₀) ≤ β * ENNReal.ofReal (1 - pacc U s h K) := by
  haveI := prob T hD
  have a := law_le (ExactChain.invariant (paired T h K)) h₀ n
  refine ⟨a, (lintegral_mono' a le_rfl).trans (le_of_eq ?_)⟩
  rw [lintegral_smul_measure, lintegral_reject T hD h K, smul_eq_mul]

end RTS.AccTeleChain
