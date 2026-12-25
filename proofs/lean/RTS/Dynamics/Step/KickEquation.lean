import RTS.Dynamics.Step.KickAngles

/-!
# The kick as the solution of its equation (paper: `prop:step`(ii), `thm:kick`(i), (iv))

The curve `t ↦ kick (t a) e u` is the only solution of `u' = P_u g`, `g = a e`, on the unit sphere from `u`, and
`log Z = g · ∫₀ʰ u(t) dt`.
-/

open Real Set MeasureTheory
open scoped RealInnerProductSpace NNReal

namespace RTS.KickSolve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e u : E}

/-- The kick field `P_u g` with `g = a e`. -/
noncomputable def field (a : ℝ) (e w : E) : E := a • e - ⟪w, a • e⟫ • w

theorem field_lip (a : ℝ) (he : ‖e‖ = 1) : LipschitzOnWith (2 * ‖a‖₊) (field a e) (Metric.closedBall 0 1) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [mem_closedBall_zero_iff] at hx hy
  rw [dist_eq_norm, dist_eq_norm]
  have h : field a e x - field a e y = -(⟪x - y, a • e⟫ • x + ⟪y, a • e⟫ • (x - y)) := by
    simp only [field, inner_sub_left]; module
  have na : ‖a • e‖ = |a| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have b1 : ‖⟪x - y, a • e⟫ • x‖ ≤ |a| * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |⟪x - y, a • e⟫| * ‖x‖ ≤ (‖x - y‖ * ‖a • e‖) * 1 :=
          mul_le_mul (abs_real_inner_le_norm _ _) hx (norm_nonneg _) (by positivity)
      _ = _ := by rw [na]; ring
  have b2 : ‖⟪y, a • e⟫ • (x - y)‖ ≤ |a| * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc |⟪y, a • e⟫| ≤ ‖y‖ * ‖a • e‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * |a| := by rw [na]; gcongr
      _ = _ := one_mul _
  rw [h, norm_neg]
  refine (norm_add_le _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_))
  push_cast; rw [Real.norm_eq_abs]; ring

/-- `prop:step`(ii), `thm:kick`(i): **the kick is the only solution of the kick equation on the sphere.** -/
theorem unique (a : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {w : ℝ → E} (h0 : w 0 = u) (h1 : ∀ t, ‖w t‖ = 1)
    (hw : ∀ t, HasDerivAt w (field a e (w t)) t) (t : ℝ) : w t = kick (t * a) e u := by
  have h := ODE_solution_unique_univ (v := fun _ => field a e) (s := fun _ => Metric.closedBall 0 1) (K := 2 * ‖a‖₊) (t₀ := 0)
    (f := w) (g := fun t => kick (t * a) e u) (fun _ => field_lip a he)
    (fun t => ⟨hw t, by rw [mem_closedBall_zero_iff, h1 t]⟩)
    (fun t => ⟨hasDerivAt_kick a t he hu, by rw [mem_closedBall_zero_iff, norm_kick _ he hu]⟩) (by simp [h0])
  exact congrFun h t

/-- `thm:kick`(iv): `log Z = g · U` with the displacement `U = ∫₀ʰ u(t) dt`. -/
theorem log_Z_eq [CompleteSpace E] (a h : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    log (Z (h * a) e u) = ⟪a • e, ∫ t in (0 : ℝ)..h, kick (t * a) e u⟫ := by
  have hc : Continuous fun t => kick (t * a) e u :=
    continuous_iff_continuousAt.mpr fun t => (hasDerivAt_kick a t he hu).continuousAt
  have h1 := (innerSL ℝ (a • e)).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 h)
  simp only [innerSL_apply_apply] at h1
  rw [← h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_log_Z a t he hu)
    ((continuous_const.inner hc).intervalIntegrable _ _)]
  simp [Z]

end RTS.KickSolve
