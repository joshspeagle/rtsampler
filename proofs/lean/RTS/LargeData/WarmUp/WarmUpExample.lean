import RTS.LargeData.WarmUp.WarmUpTheorem
import RTS.Cost.CostLaw.CostUnderStepRule

/-!
# An example for `thm:warm-up`

In the plane let `H = diag(1, 4)`, and let the error of a score be one of `± e₀`, `± e₁` with equal probabilities. With
batches of four draws every eigenvalue that the warm-up computes at `h = 1` is at most `1/2` (`top_le`, `both_le`).
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.NoiseLimit RTS.WarmBounds RTS.WarmRule RTS.WarmUp
open scoped RealInnerProductSpace

namespace RTS.WarmEx

/-- The plane. -/
abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- The coordinate vectors. -/
noncomputable def e (i : Fin 2) : Pl := EuclideanSpace.single i 1

/-- The four errors. -/
noncomputable def err : Fin 4 → Pl := ![e 0, -e 0, e 1, -e 1]

/-- The equal probabilities. -/
noncomputable def wt : Fin 4 → ℝ := fun _ => 1 / 4

/-- The precision `diag(1, 4)`. -/
noncomputable def Hd : Pl →L[ℝ] Pl := ContinuousLinearMap.id ℝ Pl + (3 : ℝ) • (innerSL ℝ (e 1)).smulRight (e 1)

theorem e_norm (i : Fin 2) : ‖e i‖ = 1 := by simp [e]

theorem err_norm (a : Fin 4) : ‖err a‖ = 1 := by fin_cases a <;> simp [err, e_norm]

theorem err_mean : ∑ x, wt x • err x = 0 := by simp [wt, err, Fin.sum_univ_four]

theorem wt_sum : ∑ x, wt x = 1 := by simp [wt]

theorem wt_nonneg (x : Fin 4) : 0 ≤ wt x := by simp [wt]

theorem Hd_apply (x : Pl) : Hd x = x + (3 : ℝ) • ⟪e 1, x⟫ • e 1 := rfl

theorem Hd_sym (x y : Pl) : ⟪Hd x, y⟫ = ⟪x, Hd y⟫ := by
  rw [Hd_apply, Hd_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm (e 1) x]
  ring

theorem Hd_form (x : Pl) : ⟪Hd x, x⟫ = ‖x‖ ^ 2 + 3 * ⟪e 1, x⟫ ^ 2 := by
  rw [Hd_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

theorem Hd_le (x : Pl) : ⟪Hd x, x⟫ ≤ 4 * ‖x‖ ^ 2 := by
  rw [Hd_form]
  have a := abs_real_inner_le_norm (e 1) x
  rw [e_norm, one_mul] at a
  have := sq_le_sq' (abs_le.mp a).1 (abs_le.mp a).2
  linarith

/-- The estimate from a half with two draws. -/
theorem half_form (β : Fin 2 → Fin 4) (x : Pl) : ⟪Rb err 1 β x, x⟫ = ⟪err (β 0) - err (β 1), x⟫ ^ 2 / 8 := by
  change ⟪(1 / 2 : ℝ) • Zh err 1 β x, x⟫ = _
  rw [real_inner_smul_left, Zh_form]
  simp only [av, Fin.sum_univ_two, Fintype.card_fin, inner_sub_left, inner_add_left, real_inner_smul_left]
  norm_num
  ring

theorem half_le (β : Fin 2 → Fin 4) (x : Pl) : ⟪Rb err 1 β x, x⟫ ≤ 1 / 2 * ‖x‖ ^ 2 := by
  rw [half_form]
  have a := abs_real_inner_le_norm (err (β 0) - err (β 1)) x
  have b : ‖err (β 0) - err (β 1)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [err_norm, err_norm]; norm_num)
  have c : |⟪err (β 0) - err (β 1), x⟫| ≤ 2 * ‖x‖ := a.trans (by gcongr)
  have := sq_le_sq' (abs_le.mp c).1 (abs_le.mp c).2
  linarith

theorem Rb_symm (β : Fin 2 → Fin 4) (x y : Pl) : ⟪Rb err 1 β x, y⟫ = ⟪x, Rb err 1 β y⟫ :=
  (half_batch (J := Fin 2) (h := 1) wt_nonneg wt_sum err_mean (by simp)).sym β x y

theorem top_le (β : Fin 2 → Fin 4) : HalvesRule.top err β ≤ 1 / 2 :=
  CostRule.lmax_le_of (Rb_symm β) (by norm_num) (half_le β)

theorem both_le (c : (Fin 2 → Fin 4) × (Fin 2 → Fin 4)) : HalvesRule.both err c ≤ 1 / 2 := by
  refine CostRule.lmax_le_of (fun x y => ?_) (by norm_num) fun x => ?_
  · rw [← real_inner_comm x, pool_form, pool_form, Rb_symm, Rb_symm, real_inner_comm x, real_inner_comm x]
  · rw [pool_form]
    have := half_le c.1 x
    have := half_le c.2 x
    linarith

end RTS.WarmEx
