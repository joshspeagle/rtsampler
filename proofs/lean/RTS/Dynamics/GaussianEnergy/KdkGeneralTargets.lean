import Mathlib

/-!
# KDK on general targets (paper: `prop:kdk-general`)
-/

open Module

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace RTS.GeneralTargets

/-- `φ^KDK + φ^DKD / 2 = uᵀHu / 16`, with `a = uᵀHu` and `b = |P_u s|²`. -/
theorem phi_combination (a b c : ℝ) :
    (1 / 12 * a - c / 24 * b) + 1 / 2 * (-(1 / 24) * a + c / 12 * b) = 1 / 16 * a := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A symmetric quadratic form is constant on the unit sphere iff the operator is `l I`. -/
theorem quadratic_const_iff {H : E →L[ℝ] E} (hH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (l : ℝ) :
    (∀ u : E, ‖u‖ = 1 → ⟪u, H u⟫ = l) ↔ H = l • ContinuousLinearMap.id ℝ E := by
  constructor
  · intro h
    have hq : ∀ x : E, ⟪x, H x⟫ = l * ‖x‖ ^ 2 := fun x => by
      by_cases hx : x = 0
      · simp [hx]
      have n0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
      have := h (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0])
      rw [map_smul, inner_smul_left, inner_smul_right] at this
      simp only [conj_trivial] at this
      field_simp at this
      linarith
    ext x
    refine ext_inner_left ℝ fun y => ?_
    have e := hq (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hq x, hq y,
      norm_add_sq_real, ← hH x y, real_inner_comm] at e
    change ⟪y, H x⟫ = ⟪y, l • x⟫
    rw [inner_smul_right]
    rw [real_inner_comm y x] at e
    linarith
  · rintro rfl u hu
    simp [inner_smul_right, hu]

/-- If the Hessian is `l(x) I` at every `x` and `D ≥ 2`, then `l` is constant: the third
derivative is symmetric. Here `g` is the gradient. -/
theorem hessian_scalar_const (hD : ∀ v : E, ∃ w : E, w ≠ 0 ∧ ⟪v, w⟫ = 0) {g : E → E} {l : E → ℝ}
    (hg : ∀ x, HasFDerivAt g (l x • ContinuousLinearMap.id ℝ E) x) (hl : Differentiable ℝ l) :
    ∃ l₀ : ℝ, ∀ x, l x = l₀ ∧ g x = l₀ • x + g 0 := by
  have hz : ∀ x, fderiv ℝ l x = 0 := fun x => by
    ext v
    obtain ⟨w, w0, hw⟩ := hD v
    have h2 : fderiv ℝ l x v • w = fderiv ℝ l x w • v := second_derivative_symmetric hg
      ((hl x).hasFDerivAt.smul_const (ContinuousLinearMap.id ℝ E)) v w
    have h3 := congrArg (fun y => ⟪y, w⟫) h2
    simp only [inner_smul_left, hw, mul_zero, conj_trivial] at h3
    simpa [w0] using h3
  have hc : ∀ x, l x = l 0 := fun x => is_const_of_fderiv_eq_zero hl hz x 0
  refine ⟨l 0, fun x => ⟨hc x, ?_⟩⟩
  have hd : ∀ y, HasFDerivAt (fun y => g y - l 0 • y) (0 : E →L[ℝ] E) y := fun y => by
    have := (hg y).sub ((hasFDerivAt_id y).const_smul (l 0))
    rw [hc y, sub_self] at this
    exact this
  have := is_const_of_fderiv_eq_zero (fun y => (hd y).differentiableAt) (fun y => (hd y).fderiv) x 0
  simp only [smul_zero, sub_zero] at this
  rw [← this]; abel

/-- The hypothesis of `hessian_scalar_const` holds in every dimension `D ≥ 2`. -/
theorem exists_orthogonal [FiniteDimensional ℝ E] (hD : 2 ≤ finrank ℝ E) (v : E) :
    ∃ w : E, w ≠ 0 ∧ ⟪v, w⟫ = 0 := by
  have h1 : finrank ℝ (ℝ ∙ v) ≤ 1 := (finrank_span_le_card ({v} : Set E)).trans (by simp)
  have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  have h3 : 0 < finrank ℝ (ℝ ∙ v)ᗮ := by omega
  have := finrank_pos_iff.mp h3
  obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ v)ᗮ)
  exact ⟨w, by simpa using hw, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2⟩

end RTS.GeneralTargets
