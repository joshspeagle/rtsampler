import RTS.Directional.StepRule.HeavyTailedScores

/-!
# Errors that no batch of a run shows

This file belongs to the second online appendix of the paper on mini-batches, `prop:f-unseen`(ii).

`HeavyTail.no_rule` finds a law of the errors for which a friction that is computed from the batch gives a variance that is too large, and it bounds the number `R` of batches
times the probability `HeavyTail.loud` that one batch contains an error. Here we add the union bound: with a probability of at least `1 - θ` all errors in `R` batches are zero.
The batches are random elements `β 1, …, β R` of any probability space, and each of them has the law of a batch of independent draws.

* `all_silent`: the union bound.
* `unseen_errors`: the proposition.
* `independent_batches`: `R` independent batches exist.
-/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.UnseenErrorsInRuns

open HeavyTail BatchVar NoiseLimit

universe u

variable {J : Type*} [Fintype J] [DecidableEq J] {w ξ : Fin 3 → ℝ} {R : ℕ}

/-- **The union bound.** Each of the random batches `β r` has the law of independent draws with the probabilities `w`. Then all errors in all batches are zero, except with a
probability of at most `R` times the probability that one batch contains an error that is not zero. -/
theorem all_silent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : Fin R → Ω → J → Fin 3} (mβ : ∀ r, Measurable (β r))
    (hβ : ∀ r b, P.real {ω | β r ω = b} = pr w b) : 1 - R * loud J w ξ ≤ P.real {ω | ∀ r j, ξ (β r ω j) = 0} := by
  classical
  -- one batch
  have one : ∀ r, P.real {ω | ¬∀ j, ξ (β r ω j) = 0} = loud J w ξ := fun r => by
    have a := sum_measureReal_preimage_singleton (μ := P) (univ.filter fun b : J → Fin 3 => ¬∀ j, ξ (b j) = 0) (f := β r)
      fun b _ => mβ r (measurableSet_singleton b)
    have b : β r ⁻¹' ((univ.filter fun b : J → Fin 3 => ¬∀ j, ξ (b j) = 0 : Finset (J → Fin 3)) : Set (J → Fin 3)) = {ω | ¬∀ j, ξ (β r ω j) = 0} := by
      ext ω; simp
    rw [b] at a
    rw [← a, loud, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    have c : P.real (β r ⁻¹' {b}) = pr w b := hβ r b
    rw [c]
    by_cases k : ∀ j, ξ (b j) = 0
    · rw [ite_eq_right (not_not.mpr k), ite_eq_left k, mul_zero]
    · rw [ite_eq_left k, ite_eq_right k, mul_one]
  have ms : ∀ r, MeasurableSet {ω | ∀ j, ξ (β r ω j) = 0} := fun r => mβ r (Set.toFinite {b : J → Fin 3 | ∀ j, ξ (b j) = 0}).measurableSet
  have e : {ω | ∀ r j, ξ (β r ω j) = 0}ᶜ = ⋃ r, {ω | ¬∀ j, ξ (β r ω j) = 0} := by
    ext ω; simp
  have m : MeasurableSet {ω | ∀ r j, ξ (β r ω j) = 0} := by
    have : {ω | ∀ r j, ξ (β r ω j) = 0} = ⋂ r, {ω | ∀ j, ξ (β r ω j) = 0} := by ext ω; simp
    rw [this]; exact .iInter ms
  have u : P.real {ω | ∀ r j, ξ (β r ω j) = 0}ᶜ ≤ R * loud J w ξ := by
    rw [e]
    refine (measureReal_iUnion_fintype_le _).trans (le_of_eq ?_)
    rw [sum_congr rfl fun r _ => one r, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [probReal_compl_eq_one_sub m] at u
  linarith

/-- **`prop:f-unseen`(ii).** Let `f` be any function of the errors in a batch with values in `[0, 1]`, which gives the friction, and let `J` be the set of the draws in a batch.
For all `Z, θ > 0` and every `R` there is a law of the errors on three points with mean zero for which `h²` times the variance of the batch mean is `Z`, with two properties. The
stationary variance `V` is at least `1 + (Z / 4) (1 + c) / (1 - c) - θ` times the variance `V₀ > 0` of the same sampler without errors. With a probability of at least `1 - θ` all
errors in `R` batches are zero. -/
theorem unseen_errors [Nonempty J] (f : (J → ℝ) → ℝ) (f0 : ∀ g, 0 ≤ f g) (f1 : ∀ g, f g ≤ 1) {h c s m Z θ : ℝ} (h0 : 0 < h) (h2 : h ^ 2 < 2) (c0 : 0 ≤ c)
    (cs1 : c ^ 2 + s ^ 2 = 1) (s0 : 0 < s) (Z0 : 0 < Z) (θ0 : 0 < θ) (R : ℕ) :
    ∃ w ξ : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i * ξ i = 0 ∧ h ^ 2 / Fintype.card J * ∑ i, w i * ξ i ^ 2 = Z ∧
      (∃ V₀ V : ℝ, 0 < V₀ ∧ (1 + Z / 4 * ((1 + c) / (1 - c)) - θ) * V₀ ≤ V ∧
        (∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch f w 0 m h c s X k) atTop (𝓝 V₀)) ∧
        ∀ X, Fin2 m X → Tendsto (fun k => ∫ x, (x.1 - m) ^ 2 ∂ch f w ξ m h c s X k) atTop (𝓝 V)) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {β : Fin R → Ω → J → Fin 3}, (∀ r, Measurable (β r)) →
        (∀ r b, P.real {ω | β r ω = b} = pr w b) → 1 - θ ≤ P.real {ω | ∀ r j, ξ (β r ω j) = 0} := by
  obtain ⟨w, ξ, a1, a2, a3, a4, a5, a6⟩ := no_rule f f0 f1 (m := m) h0 h2 c0 cs1 s0 Z0 θ0 R
  refine ⟨w, ξ, a1, a2, a3, a4, a6, fun {Ω} _ {P} _ {β} mβ hβ => ?_⟩
  have := all_silent (ξ := ξ) mβ hβ
  linarith

/-- **`R` independent batches** of independent draws exist, so the last part of `unseen_errors` is about something. -/
theorem independent_batches (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (R : ℕ) :
    ∃ P : Measure (Fin R → J → Fin 3), IsProbabilityMeasure P ∧ (∀ r b, P.real {ω | ω r = b} = pr w b) ∧ iIndepFun (fun r ω => ω r) P := by
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (Ω := J → Fin 3) (pr_nonneg w0) (pr_sum w1)
  refine ⟨Measure.pi fun _ => ν, inferInstance, fun r b => ?_, ?_⟩
  · have a := (measurePreserving_eval (fun _ : Fin R => ν) r).measureReal_preimage (measurableSet_singleton b).nullMeasurableSet
    rw [← hν b, ← a]; rfl
  · exact iIndepFun_pi (X := fun _ b => b) fun _ => aemeasurable_id

end RTS.UnseenErrorsInRuns
