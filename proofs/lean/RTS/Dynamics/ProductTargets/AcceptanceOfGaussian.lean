import RTS.Basics.Metropolis.AcceptanceOfSum

/-!
# The Gaussian claims of `lem:fluct` at every `t ≥ 0`

At `t = 0` the law `N(t²/2, t²)` is the point mass at zero.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped ENNReal NNReal

namespace RTS.FluctAll

open Acceptance

variable {μ : Measure ℝ}

/-- `N(t²/2, t²)` satisfies the fluctuation relation for every `t ≥ 0`. -/
theorem fluct_gaussian (t : ℝ≥0) : Fluct (gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · intro f hf
    have m : Measurable fun x : ℝ => f (-x) * ENNReal.ofReal (exp (-x)) := by fun_prop
    simp only [NNReal.coe_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, gaussianReal_zero_var]
    rw [lintegral_dirac' _ m, lintegral_dirac' _ hf]; simp
  · exact Acceptance.fluct_gaussian ht

theorem half : gaussianReal 0 1 (Set.Iic 0) = 1 / 2 := by
  have a : gaussianReal 0 1 (Set.Iic 0) = gaussianReal 0 1 (Set.Ici 0) := by
    have := gaussianReal_map_neg (μ := 0) (v := 1)
    rw [neg_zero] at this
    conv_lhs => rw [← this]
    rw [Measure.map_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  have b : gaussianReal 0 1 (Set.Ici 0) = gaussianReal 0 1 (Set.Ioi 0) := by
    have := noAtoms_gaussianReal (μ := 0) (v := 1) one_ne_zero
    exact measure_congr Ioi_ae_eq_Ici.symm
  have c : gaussianReal 0 1 (Set.Iic 0) + gaussianReal 0 1 (Set.Ioi 0) = 1 := by
    rw [← Set.compl_Iic, prob_add_prob_compl measurableSet_Iic]
  rw [← b, ← a, ← two_mul] at c
  rw [ENNReal.eq_div_iff (by simp) (by simp)]; exact c

/-- `lem:fluct`, last claim, for every `t ≥ 0`. -/
theorem meanAcc_add_gaussian_le [IsProbabilityMeasure μ] (hμ : Fluct μ) (t : ℝ≥0) :
    meanAcc ((μ.prod (gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2))).map fun p => p.1 + p.2) ≤
      2 * gaussianReal 0 1 (Set.Iic (-(t : ℝ) / 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have e : (2 : ℝ≥0∞) * gaussianReal 0 1 (Set.Iic (-((0 : ℝ≥0) : ℝ) / 2)) = 1 := by
      simp only [NNReal.coe_zero, neg_zero, zero_div, half]
      exact ENNReal.mul_div_cancel (by simp) (by simp)
    rw [e]
    refine (lintegral_mono (g := fun _ => 1) fun x => ENNReal.ofReal_le_one.mpr (min_le_left _ _)).trans ?_
    rw [lintegral_one, measure_univ]
  · exact Acceptance.meanAcc_add_gaussian_le hμ ht

/-- Both bounds of `lem:fluct` for a sum of independent variables. -/
theorem sum_le {ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Fluct μ) (hν : Fluct ν) :
    meanAcc ((μ.prod ν).map fun p => p.1 + p.2) ≤ min (meanAcc μ) (meanAcc ν) := by
  refine le_min ?_ (meanAcc_add_le_right hμ hν)
  have e : (μ.prod ν).map (fun p => p.1 + p.2) = (ν.prod μ).map fun p => p.1 + p.2 := by
    rw [← Measure.prod_swap, Measure.map_map (by fun_prop) measurable_swap]
    congr 1; funext p; simp [add_comm]
  rw [e]; exact meanAcc_add_le_right hν hμ

end RTS.FluctAll
