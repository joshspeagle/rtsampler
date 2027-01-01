import RTS.Basics.Metropolis.AcceptanceOfSum

/-!
# The Gaussian law in `lem:fluct` at every `t ≥ 0`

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

end RTS.FluctAll
