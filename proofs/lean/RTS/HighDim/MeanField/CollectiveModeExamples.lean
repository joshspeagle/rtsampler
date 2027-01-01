import RTS.HighDim.MeanField.CollectiveMode
import RTS.Dynamics.GaussianEnergy.EnergyErrorLaw

/-!
# The collective mode: the quartic target (paper: `res:mean-field`)

`quartic_po`: the assumptions of `MeanField.mean_field` hold for `L₁ = x²/2 + x⁴/4`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace RTS.MeanGauss

open Sampler MartsLimit ProductStart MeanStart MeanResponse MeanDuhamel MeanCorrelation MeanField
open PairLaw (mu En)
open MeanFree (Po X phi phi_zero phi_deriv phi_en unique_sol lip_ball)

/-- The quartic target of the paper. -/
theorem quartic_po : Po (fun x => x ^ 2 / 2 + x ^ 4 / 4) (fun x => x + x ^ 3) fun x => 1 + 3 * x ^ 2 where
  d0 x := by
    have := ((hasDerivAt_pow 2 x).div_const 2).fun_add ((hasDerivAt_pow 4 x).div_const 4)
    exact this.congr_deriv (by push_cast; ring)
  d1 x := by
    have := (hasDerivAt_id' x).fun_add (hasDerivAt_pow 3 x)
    exact this.congr_deriv (by push_cast; ring)
  c1 := by fun_prop
  gr ε hε := by
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = ε / 8 := ⟨_, rfl⟩
    have δ0 : 0 < δ := by rw [hδ]; positivity
    obtain ⟨K, hK⟩ : ∃ K, K = 7 / 2 + 1 / (4 * δ) := ⟨_, rfl⟩
    refine ⟨3 / 2 + K ^ 2 / (4 * δ), fun x => ?_⟩
    have a1 : |x + x ^ 3| ≤ |x| + |x| ^ 3 := (abs_add_le _ _).trans (by rw [abs_pow])
    have a2 : |1 + 3 * x ^ 2| = 1 + 3 * |x| ^ 2 := by rw [sq_abs, abs_of_pos (by positivity)]
    have a3 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
    have a4 : x ^ 4 = |x| ^ 4 := (Even.pow_abs (by decide) x).symm
    rw [a2, a3, a4]
    generalize |x| = t at a1 ⊢
    have b1 : δ * t ^ 4 + 1 / (4 * δ) * t ^ 2 - t ^ 3 = t ^ 2 * (2 * δ * t - 1) ^ 2 / (4 * δ) := by field_simp; ring
    have b2 : δ * t ^ 4 + K ^ 2 / (4 * δ) - K * t ^ 2 = (2 * δ * t ^ 2 - K) ^ 2 / (4 * δ) := by field_simp; ring
    have c1 : 0 ≤ t ^ 2 * (2 * δ * t - 1) ^ 2 / (4 * δ) := by positivity
    have c2 : 0 ≤ (2 * δ * t ^ 2 - K) ^ 2 / (4 * δ) := by positivity
    have c3 : 0 ≤ ε * t ^ 2 := by positivity
    have c4 : K * t ^ 2 = 7 / 2 * t ^ 2 + 1 / (4 * δ) * t ^ 2 := by rw [hK]; ring
    have c5 : ε * (t ^ 2 / 2 + t ^ 4 / 4) = ε * t ^ 2 / 2 + 2 * (δ * t ^ 4) := by rw [hδ]; ring
    rw [c5]
    nlinarith [sq_nonneg (t - 1)]
  int := ⟨1 / 2, by norm_num, by
    refine (integrable_exp_neg_mul_sq (b := 1 / 4) (by norm_num)).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [norm_eq_abs, abs_of_pos (exp_pos _)]
    refine exp_le_exp.mpr ?_
    nlinarith [sq_nonneg (x ^ 2)]⟩

end RTS.MeanGauss
