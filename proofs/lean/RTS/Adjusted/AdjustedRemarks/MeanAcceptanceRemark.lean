import Mathlib

/-!
# The mean acceptance rate and the mean of `|W|` (paper: text after `alg:tuner`)

A mean of `|W|` of at most one gives an acceptance rate of at least `1/e`.
-/

open MeasureTheory Real

namespace RTS.AcceptMean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ}

/-- The mean of `min 1 (exp (-W))` is at least `exp (-E|W|)`. -/
theorem accept_ge (hW : Integrable W P) : exp (-∫ ω, |W ω| ∂P) ≤ ∫ ω, min 1 (exp (-W ω)) ∂P := by
  have m1 : AEStronglyMeasurable (fun ω => exp (-|W ω|)) P :=
    (continuous_exp.comp continuous_abs.neg).comp_aestronglyMeasurable hW.1
  have m2 : AEStronglyMeasurable (fun ω => min 1 (exp (-W ω))) P :=
    ((continuous_const.min (continuous_exp.comp continuous_neg))).comp_aestronglyMeasurable hW.1
  have i1 : Integrable (fun ω => exp (-|W ω|)) P := by
    refine Integrable.of_bound m1 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  have i2 : Integrable (fun ω => min 1 (exp (-W ω))) P := by
    refine Integrable.of_bound m2 1 (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (exp_pos _).le)]
    exact min_le_left _ _
  have key : exp (∫ ω, -|W ω| ∂P) ≤ ∫ ω, exp (-|W ω|) ∂P :=
    convexOn_exp.map_integral_le continuous_exp.continuousOn isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _)
      hW.abs.neg i1
  rw [integral_neg] at key
  refine key.trans (integral_mono i1 i2 fun ω => le_min ?_ ?_)
  · exact exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))
  · exact exp_le_exp.mpr (neg_le_neg (le_abs_self _))

/-- The rule of the warm-up: `E|W| ≤ 1` gives a mean acceptance rate of at least `1/e`. -/
theorem accept_rule (hW : Integrable W P) (h : ∫ ω, |W ω| ∂P ≤ 1) : exp (-1) ≤ ∫ ω, min 1 (exp (-W ω)) ∂P :=
  (exp_le_exp.mpr (neg_le_neg h)).trans (accept_ge hW)

end RTS.AcceptMean
