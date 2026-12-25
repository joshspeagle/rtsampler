import Mathlib

/-!
# Divergence of the kick field and invariance of the flow (paper: `thm:invariance`)

As in the paper, the tangent field `P_u w` is extended off the sphere to a field that is
homogeneous of degree zero and tangent to every sphere, so that its Euclidean divergence (the
trace of its derivative) at `|u| = 1` is the divergence on the sphere.
-/

open Module

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace RTS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The degree-zero extension `w - |u|⁻² (u·w) u` of `P_u w`. -/
noncomputable def kickField (w u : E) : E := w - ((‖u‖ ^ 2)⁻¹ * ⟪u, w⟫) • u

theorem kickField_tangent (w : E) {u : E} (hu : u ≠ 0) : ⟪u, kickField w u⟫ = 0 := by
  have : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  simp only [kickField, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- The derivative of `kickField w` on the unit sphere. -/
noncomputable def dkickField (w u : E) : E →L[ℝ] E :=
  -(((innerSL ℝ w) - (2 * ⟪u, w⟫) • innerSL ℝ u).smulRight u + ⟪u, w⟫ • ContinuousLinearMap.id ℝ E)

theorem hasFDerivAt_kickField (w : E) {u : E} (hu : ‖u‖ = 1) :
    HasFDerivAt (kickField w) (dkickField w u) u := by
  have h1 : HasFDerivAt (fun u : E => ‖u‖ ^ 2) (2 • innerSL ℝ u) u :=
    (hasStrictFDerivAt_norm_sq u).hasFDerivAt
  have h2 : HasFDerivAt (fun u : E => ⟪u, w⟫) (innerSL ℝ w) u := by
    have := (innerSL ℝ w).hasFDerivAt (x := u)
    refine this.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp [real_inner_comm]
  have h3 : HasFDerivAt (fun u : E => (‖u‖ ^ 2)⁻¹) (-(2 • innerSL ℝ u)) u := by
    have := (hasDerivAt_inv (x := ‖u‖ ^ 2) (by simp [hu])).comp_hasFDerivAt u h1
    refine this.congr_fderiv ?_
    simp [hu]
  refine (((h3.mul h2).smul (hasFDerivAt_id u)).const_sub w).congr_fderiv ?_
  ext v
  simp [dkickField, hu]
  module

/-- `thm:invariance`(i): the divergence of `P_u w` is `-(D - 1) u·w`. -/
theorem trace_dkickField [FiniteDimensional ℝ E] (w : E) {u : E} (hu : ‖u‖ = 1) :
    LinearMap.trace ℝ E (dkickField w u : E →ₗ[ℝ] E) = -((finrank ℝ E : ℝ) - 1) * ⟪u, w⟫ := by
  have : (dkickField w u : E →ₗ[ℝ] E) =
      -((((innerSL ℝ w) - (2 * ⟪u, w⟫) • innerSL ℝ u : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ).smulRight u
        + ⟪u, w⟫ • LinearMap.id) := by
    ext v; simp [dkickField]
  rw [this, map_neg, map_add, LinearMap.trace_smulRight, map_smul, LinearMap.trace_id]
  simp [hu, real_inner_comm u w]
  ring

/-- `thm:invariance`(iii), infinitesimal form (`eq:divergence`): along the field
`(u, c̃ P_u s)`, the derivative of `log π^{c̃ (D-1)}` cancels the divergence. -/
theorem flow_divergence_free [FiniteDimensional ℝ E] (ct : ℝ) (s : E) {u : E} (hu : ‖u‖ = 1) :
    ⟪u, (ct * ((finrank ℝ E : ℝ) - 1)) • s⟫ +
      LinearMap.trace ℝ E (ct • dkickField s u : E →L[ℝ] E).toLinearMap = 0 := by
  have : (ct • dkickField s u : E →L[ℝ] E).toLinearMap = ct • (dkickField s u : E →ₗ[ℝ] E) := rfl
  rw [this, map_smul, trace_dkickField s hu, inner_smul_right, smul_eq_mul]
  ring

/-- `thm:invariance`(ii): a ray moves at unit speed, so `|x(t) - x(0)| ≤ |t|`. -/
theorem ray_displacement {x u : ℝ → E} (hx : ∀ t, HasDerivAt x (u t) t) (hu : ∀ t, ‖u t‖ = 1)
    (t : ℝ) : ‖x t - x 0‖ ≤ |t| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := 1)
    (fun r _ => (hx r).hasDerivWithinAt) (fun r _ => (hu r).le) convex_univ
    (Set.mem_univ 0) (Set.mem_univ t)
  simpa using this

end RTS
