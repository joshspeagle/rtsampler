import RTS.Concentration.UniformStep.RadialLyapunovKick

/-!
# The increment of `|Y| + C₂ ph` without noise (`lem:unif-far`, used for `thm:uniform`)
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.DstarFar

open Sampler NoisyStep DstarNear DstarMoments DstarKick DstarState DstarTurn DstarRadial DstarIncr StepMoments

/-! ### The increment without noise is at most `-h/8` -/

section turn
variable {h ρ₀ C₂ t τ Γ μ : ℝ}

theorem turn_down (h0 : 0 < h) (hr : 1 - Γ * h ≤ ρ₀) (hΓ : 0 ≤ Γ) (hΓ1 : 6 * (Γ * h) ≤ 1) (hC : 0 ≤ C₂)
    (hC' : 4 * (C₂ * Γ ^ 2) * h ≤ 1) (hτ : τ ≤ -(1 / 2)) : Bf h ρ₀ C₂ t (h / 16) τ ≤ -(h / 8) := by
  refine Bf_down (x := Γ * h) h0 hr (by linarith) (by positivity) hC le_rfl hτ ?_
  have := mul_le_mul_of_nonneg_right hC' h0.le
  have e : C₂ * (Γ * h) ^ 2 = 4 * (C₂ * Γ ^ 2) * h * h / 4 := by ring
  rw [e]; linarith

theorem turn_mid (h0 : 0 < h) (r1 : ρ₀ ≤ 1) (hr : 1 - Γ * h ≤ ρ₀) (hΓ : 0 ≤ Γ) (hΓ1 : 6 * (Γ * h) ≤ 1) (hC : 0 ≤ C₂)
    (hC' : 4 * (C₂ * Γ ^ 2) * h ≤ 1) (hμ : 9 * (μ * h) ≤ 1) (μ1 : 2 * Γ ≤ μ) (μ2 : 6 ≤ C₂ * μ) (t2 : t ≤ 1 / 2) (τ1 : τ ≤ 1)
    (hτ : τ ≤ t - μ * h) : Bf h ρ₀ C₂ t (h / 16) τ ≤ -(h / 8) := by
  rcases le_total τ (-(1 / 2)) with H | H
  · exact turn_down h0 hr hΓ hΓ1 hC hC' H
  · have m0 : 0 ≤ μ * h := mul_nonneg (by linarith) h0.le
    have := mul_le_mul_of_nonneg_right μ1 h0.le
    have := mul_le_mul_of_nonneg_right μ2 h0.le
    exact Bf_mid (x := Γ * h) h0 r1 hr (by linarith) hC le_rfl t2 (by linarith) τ1 m0 (by linarith) (by linarith) hτ
      (by linarith)

end turn

section kick
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem kick_arg {Y : E} (hY : Y ≠ 0) (l r : ℝ) (ζ : E) :
    l • (-Y + r • ζ) = -((l * ‖Y‖) • (‖Y‖⁻¹ • Y)) + (l * r) • ζ := by
  have n0 : ‖Y‖ ≠ 0 := norm_ne_zero_iff.mpr hY
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ n0, mul_one, smul_add, smul_neg, smul_smul]

theorem unit_of {Y : E} (hY : Y ≠ 0) : ‖‖Y‖⁻¹ • Y‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hY)]

end kick

end RTS.DstarFar
