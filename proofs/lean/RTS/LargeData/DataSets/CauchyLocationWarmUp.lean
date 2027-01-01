import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import RTS.LargeData.Window.LargeDataWarmUp
import RTS.LargeData.DataSets.CauchyLocationModel

/-!
# The derivatives of the loss of the Cauchy location model (paper: `thm:large-data`)

The location model with Cauchy errors of `BigDataEx`, `L_i(x) = log (1 + (x - a_i) ^ 2)` with `a_i = 1 / 2` for one half of the data and `a_i = -1 / 2` for
the other half. The derivatives of the losses of the orders one to three are bounded (`iter_le`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigDataHessEx

open BigDefs BigDataEx BigWin
open BatchVar (pr)
open CutSharp (pp)

/-- The second derivative of the loss of one datum. -/
noncomputable def curv (a x : ℝ) : ℝ := 2 * (1 - (x - a) ^ 2) / (1 + (x - a) ^ 2) ^ 2

/-- The third derivative of the loss of one datum. -/
noncomputable def jerk (a x : ℝ) : ℝ := 4 * (x - a) * ((x - a) ^ 2 - 3) / (1 + (x - a) ^ 2) ^ 3

theorem slope_deriv (a x : ℝ) : HasDerivAt (slope a) (curv a x) x := by
  have h1 : HasDerivAt (fun x => 2 * (x - a)) 2 x := by simpa using ((hasDerivAt_id x).sub_const a).const_mul 2
  have h2 : HasDerivAt (fun x => 1 + (x - a) ^ 2) (2 * (x - a)) x := by simpa using (((hasDerivAt_id x).sub_const a).pow 2).const_add 1
  refine (h1.div h2 (by positivity)).congr_deriv ?_
  rw [curv]; congr 1; ring

theorem curv_deriv (a x : ℝ) : HasDerivAt (curv a) (jerk a x) x := by
  have h2 : HasDerivAt (fun x => 1 + (x - a) ^ 2) (2 * (x - a)) x := by simpa using (((hasDerivAt_id x).sub_const a).pow 2).const_add 1
  have h1 : HasDerivAt (fun x => 2 * (1 - (x - a) ^ 2)) (2 * -(2 * (x - a))) x := by
    simpa using ((((hasDerivAt_id x).sub_const a).pow 2).const_sub 1).const_mul 2
  have h3 := h2.pow 2
  refine (h1.div h3 (by simp only [Pi.pow_apply]; positivity)).congr_deriv ?_
  have p : (1 + (x - a) ^ 2) ≠ 0 := by positivity
  rw [jerk]; simp only [Pi.pow_apply]; field_simp; ring

theorem iter1 (a : ℝ) : iteratedDeriv 1 (loss a) = slope a := by rw [iteratedDeriv_one]; exact funext fun x => (loss_deriv a x).deriv

theorem iter2 (a : ℝ) : iteratedDeriv 2 (loss a) = curv a := by rw [iteratedDeriv_succ, iter1]; exact funext fun x => (slope_deriv a x).deriv

theorem iter3 (a : ℝ) : iteratedDeriv 3 (loss a) = jerk a := by rw [iteratedDeriv_succ, iter2]; exact funext fun x => (curv_deriv a x).deriv

/-- The first three derivatives of the loss of one datum are bounded by `6`. -/
theorem iter_le (a x : ℝ) : ∀ k ∈ Icc 1 3, ‖iteratedFDeriv ℝ k (loss a) x‖ ≤ 6 := by
  obtain ⟨u, hu⟩ : ∃ u, u = x - a := ⟨_, rfl⟩
  have p : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
  have p0 : 0 < 1 + u ^ 2 := by positivity
  have hu1 : |u| ≤ 1 + u ^ 2 := by rw [← sq_abs u]; nlinarith [sq_nonneg (|u| - 1), abs_nonneg u]
  intro k hk
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by have := mem_Icc.mp hk; omega
  · rw [iter1, BigDataEx.slope, ← hu, Real.norm_eq_abs, abs_div, abs_of_pos p0, div_le_iff₀ p0, abs_mul, abs_two]; linarith
  · rw [iter2, curv, ← hu, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos p0 2), div_le_iff₀ (by positivity), abs_mul, abs_two]
    have : |1 - u ^ 2| ≤ 1 + u ^ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
    nlinarith
  · rw [iter3, jerk, ← hu, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos p0 3), div_le_iff₀ (by positivity), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : |u ^ 2 - 3| ≤ 3 * (1 + u ^ 2) := abs_le.mpr ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
    have h2 : 2 * |u| ≤ 1 + u ^ 2 := by rw [← sq_abs u]; nlinarith [sq_nonneg (|u| - 1)]
    calc 4 * |u| * |u ^ 2 - 3| = 2 * (2 * |u|) * |u ^ 2 - 3| := by ring
      _ ≤ 2 * (1 + u ^ 2) * (3 * (1 + u ^ 2)) := by gcongr
      _ = 6 * (1 + u ^ 2) ^ 2 := by ring
      _ ≤ 6 * (1 + u ^ 2) ^ 3 := by have := pow_le_pow_right₀ p (show 2 ≤ 3 by norm_num); linarith

end RTS.BigDataHessEx
