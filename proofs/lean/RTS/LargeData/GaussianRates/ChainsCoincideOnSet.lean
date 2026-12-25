import RTS.LargeData.GaussianRates.ConditionsNearMode

/-!
# Two chains that coincide on a set, compared through a weight

Supplement to the main theorem of Part B (`GsrRule.near_gauss`), last part of the statement. `GsrLocal.agree` compares two chains whose steps coincide on a set
`G` when the first one starts from its stationary law, and loses the stationary probability of the complement of `G` in every step. Here the start is
arbitrary. A weight `W` is at least one outside of `G`, and its mean grows by at most `κ` in a step from `G`. Then the laws after `k` steps differ by at
most the mean of `W` at the start plus `k κ`. `GsrLyap` and `GsrHop` construct such a weight for the algorithm.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrExit

open RandomStep

variable {Z Ω : Type*} [MeasurableSpace Z] [MeasurableSpace Ω] {N : Measure Ω} [IsProbabilityMeasure N] {F F' : Z × Ω → Z}

theorem pow_markov (P : Kernel Z Z) [IsMarkovKernel P] (k : ℕ) : IsMarkovKernel (P ^ k : Kernel Z Z) := by
  induction k with
  | zero => exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel Z Z))
  | succ k ih => rw [pow_succ]; exact inferInstanceAs (IsMarkovKernel ((P ^ k : Kernel Z Z) ∘ₖ P))

/-- The comparison from a fixed start. -/
theorem exit (mF : Measurable F) (mF' : Measurable F') (G : Set Z) (eq : ∀ z ∈ G, ∀ o, F (z, o) = F' (z, o)) {W : Z → ℝ≥0∞} (mW : Measurable W) {κ : ℝ≥0∞}
    (out : ∀ z ∉ G, 1 ≤ W z) (dr : ∀ z ∈ G, ∫⁻ o, W (F (z, o)) ∂N ≤ W z + κ) (k : ℕ) {f : Z → ℝ≥0∞} (mf : Measurable f) (f1 : ∀ z, f z ≤ 1) (z : Z) :
    ∫⁻ y, f y ∂(rk N F' ^ k : Kernel Z Z) z ≤ ∫⁻ y, f y ∂(rk N F ^ k : Kernel Z Z) z + W z + k * κ := by
  have mk := rk_markov (ν := N) mF
  have mk' := rk_markov (ν := N) mF'
  induction k generalizing z with
  | zero =>
    rw [pow_zero, pow_zero, Nat.cast_zero, zero_mul, add_zero]
    exact le_self_add
  | succ k ih =>
    by_cases hz : z ∈ G
    · have m1 : Measurable fun y => ∫⁻ x, f x ∂(rk N F' ^ k : Kernel Z Z) y := mf.lintegral_kernel
      have a1 : ∫⁻ y, f y ∂(rk N F' ^ (k + 1) : Kernel Z Z) z = ∫⁻ y, ∫⁻ x, f x ∂(rk N F' ^ k : Kernel Z Z) y ∂rk N F' z := by
        rw [pow_succ]; exact Kernel.lintegral_comp _ _ _ mf
      have a2 : ∫⁻ y, f y ∂(rk N F ^ (k + 1) : Kernel Z Z) z = ∫⁻ y, ∫⁻ x, f x ∂(rk N F ^ k : Kernel Z Z) y ∂rk N F z := by
        rw [pow_succ]; exact Kernel.lintegral_comp _ _ _ mf
      have e : ∫⁻ y, ∫⁻ x, f x ∂(rk N F' ^ k : Kernel Z Z) y ∂rk N F' z = ∫⁻ y, ∫⁻ x, f x ∂(rk N F' ^ k : Kernel Z Z) y ∂rk N F z := by
        rw [lint_rk mF' m1, lint_rk mF m1]
        exact lintegral_congr fun o => by rw [eq z hz o]
      rw [a1, a2, e]
      calc _ ≤ ∫⁻ y, (∫⁻ x, f x ∂(rk N F ^ k : Kernel Z Z) y + W y + k * κ) ∂rk N F z := lintegral_mono fun y => ih y
        _ = ∫⁻ y, ∫⁻ x, f x ∂(rk N F ^ k : Kernel Z Z) y ∂rk N F z + ∫⁻ y, W y ∂rk N F z + k * κ := by
            rw [lintegral_add_right _ measurable_const, lintegral_add_right _ mW, lintegral_const, measure_univ, mul_one]
        _ ≤ ∫⁻ y, ∫⁻ x, f x ∂(rk N F ^ k : Kernel Z Z) y ∂rk N F z + (W z + κ) + k * κ := by
            rw [lint_rk mF mW]
            exact add_le_add_left (add_le_add_right (dr z hz) _) _
        _ = _ := by push_cast; ring
    · have mp := pow_markov (rk N F') (k + 1)
      calc _ ≤ ∫⁻ _, 1 ∂(rk N F' ^ (k + 1) : Kernel Z Z) z := lintegral_mono f1
        _ = 1 := by rw [lintegral_const, measure_univ, mul_one]
        _ ≤ W z := out z hz
        _ ≤ _ := le_add_self.trans le_self_add

/-- **Two chains that coincide on `G`, from the same start law.** The probabilities of every event after `k` steps differ by at most `∫ W + k κ`. -/
theorem exit_set (mF : Measurable F) (mF' : Measurable F') (G : Set Z) (eq : ∀ z ∈ G, ∀ o, F (z, o) = F' (z, o)) {W : Z → ℝ≥0∞} (mW : Measurable W)
    {κ : ℝ≥0∞} (out : ∀ z ∉ G, 1 ≤ W z) (dr : ∀ z ∈ G, ∫⁻ o, W (F (z, o)) ∂N ≤ W z + κ) (k : ℕ) {μ : Measure Z} [IsProbabilityMeasure μ] {C : ℝ}
    (C0 : 0 ≤ C) (hC : ∫⁻ z, W z ∂μ + k * κ ≤ ENNReal.ofReal C) {S : Set Z} (mS : MeasurableSet S) :
    |((rk N F' ^ k : Kernel Z Z) ∘ₘ μ).real S - ((rk N F ^ k : Kernel Z Z) ∘ₘ μ).real S| ≤ C := by
  have mk := rk_markov (ν := N) mF
  have mk' := rk_markov (ν := N) mF'
  have i1 := pow_markov (rk N F) k
  have i2 := pow_markov (rk N F') k
  have up : ∀ {S : Set Z}, MeasurableSet S → ((rk N F' ^ k : Kernel Z Z) ∘ₘ μ).real S ≤ ((rk N F ^ k : Kernel Z Z) ∘ₘ μ).real S + C := fun {S} mS => by
    have a : ((rk N F' ^ k : Kernel Z Z) ∘ₘ μ) S ≤ ((rk N F ^ k : Kernel Z Z) ∘ₘ μ) S + ENNReal.ofReal C := by
      rw [Measure.bind_apply mS (Kernel.aemeasurable _), Measure.bind_apply mS (Kernel.aemeasurable _)]
      calc ∫⁻ z, (rk N F' ^ k : Kernel Z Z) z S ∂μ ≤ ∫⁻ z, ((rk N F ^ k : Kernel Z Z) z S + W z + k * κ) ∂μ := by
            refine lintegral_mono fun z => ?_
            have := exit mF mF' G eq mW out dr k (f := S.indicator 1) (measurable_one.indicator mS)
              (fun z => Set.indicator_le' (fun _ _ => le_rfl) (fun _ _ => zero_le_one) z) z
            rwa [lintegral_indicator_one mS, lintegral_indicator_one mS] at this
        _ = ∫⁻ z, (rk N F ^ k : Kernel Z Z) z S ∂μ + (∫⁻ z, W z ∂μ + k * κ) := by
            rw [lintegral_add_right _ measurable_const, lintegral_add_right _ mW, lintegral_const, measure_univ, mul_one, add_assoc]
        _ ≤ _ := add_le_add_right hC _
    have b := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ S, ENNReal.ofReal_ne_top⟩) a
    rw [ENNReal.toReal_add (measure_ne_top _ S) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal C0] at b
    exact b
  have a := up mS
  have b := up mS.compl
  rw [probReal_compl_eq_one_sub mS, probReal_compl_eq_one_sub mS] at b
  rw [abs_le]; constructor <;> linarith

end RTS.GsrExit
