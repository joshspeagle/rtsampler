import RTS.LargeData.GaussianRates.GaussianRate
import RTS.LargeData.WarmUp.WarmUpExample

/-!
# The step rule in an example for `prop:gauss-rate`

The example of `WarmEx`: in the plane `H = diag(1, 4)`, and the error of a score is one of `± e₀`, `± e₁` with equal probabilities. With batches of four
draws, the step `h = 0.2` and the friction `γ = 1`, the step rule holds (`rule_holds`).
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.NoiseLimit RTS.HalvesRule RTS.WarmEx RTS.RateEss RTS.GsrMain
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrEx

theorem cov_le (e : Pl) : ⟪Cv wt err e, e⟫ ≤ 1 / 2 * ‖e‖ ^ 2 := by
  have k : ‖e‖ ^ 2 = ⟪WarmEx.e 0, e⟫ ^ 2 + ⟪WarmEx.e 1, e⟫ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [WarmEx.e, EuclideanSpace.inner_single_left, Fin.sum_univ_two]
  rw [Cv_form, k]
  simp only [wt, err, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_neg_left]
  linarith

theorem Hd_ge (x : Pl) : 1 * ‖x‖ ^ 2 ≤ ⟪Hd x, x⟫ := by rw [Hd_form]; nlinarith [sq_nonneg ⟪WarmEx.e 1, x⟫]

theorem rule_holds : Rule (Fin 2) wt err 1 0.2 := by
  have p0 : ∀ β : Fin 2 → Fin 4, 0 ≤ pr wt β := pr_nonneg wt_nonneg
  have p1 : ∑ β : Fin 2 → Fin 4, pr wt β = 1 := pr_sum wt_sum
  constructor
  · have a : ∑ b : (Fin 2 → Fin 4) × (Fin 2 → Fin 4), pp (pr wt) b * both err b ≤ 1 / 2 := by
      calc _ ≤ ∑ b : (Fin 2 → Fin 4) × (Fin 2 → Fin 4), pp (pr wt) b * (1 / 2) :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (both_le b) (mul_nonneg (p0 _) (p0 _))
        _ = 1 / 2 := by rw [← sum_mul]; simp only [pp, Fintype.sum_prod_type, ← mul_sum, p1, mul_one, one_mul]
    norm_num at a ⊢; linarith
  · have z : exc (Fin 2) wt err 0.2 = 0 := sum_eq_zero fun β _ => by
      rw [max_eq_right (by have := top_le β; norm_num at this ⊢; linarith), mul_zero]
    rw [z]
    have : 0 ≤ tanh (1 * 0.2 / 2 : ℝ) := by
      rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr (by norm_num)) (cosh_pos _).le
    positivity

end RTS.GsrEx
