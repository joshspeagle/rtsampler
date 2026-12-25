import Mathlib

/-!
# The exact hyperbolic kick (paper: `prop:step`(ii), `thm:kick`)

`E` is any real inner product space, `e` the unit axis `g/|g|`, `δ` the rapidity.
-/

open Real
open scoped RealInnerProductSpace

namespace RTS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The normalizer `Z = cosh δ + (u·e) sinh δ` of `eq:kick`. -/
noncomputable def Z (δ : ℝ) (e u : E) : ℝ := cosh δ + ⟪u, e⟫ * sinh δ

/-- The kick of `eq:kick`. -/
noncomputable def kick (δ : ℝ) (e u : E) : E :=
  (Z δ e u)⁻¹ • (u + (sinh δ + (cosh δ - 1) * ⟪u, e⟫) • e)

variable {e u : E} (δ : ℝ)

/-- `thm:kick`(i): the normalizer is positive on the unit sphere. -/
theorem Z_pos (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : 0 < Z δ e u := by
  have h : |⟪u, e⟫| ≤ 1 := by simpa [he, hu] using abs_real_inner_le_norm u e
  obtain ⟨h1, h2⟩ := abs_le.mp h
  unfold Z
  have hc : cosh δ = (exp δ + exp (-δ)) / 2 := Real.cosh_eq δ
  have hs : sinh δ = (exp δ - exp (-δ)) / 2 := Real.sinh_eq δ
  have p1 := exp_pos δ
  have p2 := exp_pos (-δ)
  rw [hc, hs]
  rcases lt_or_ge ⟪u, e⟫ 1 with h3 | h3
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 + ⟪u, e⟫) p1.le,
      mul_pos (by linarith : (0:ℝ) < 1 - ⟪u, e⟫) p2]
  · have : ⟪u, e⟫ = 1 := le_antisymm h2 h3
    rw [this]; linarith

theorem inner_kick (he : ‖e‖ = 1) :
    ⟪kick δ e u, e⟫ = (⟪u, e⟫ * cosh δ + sinh δ) / Z δ e u := by
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  simp only [kick, inner_smul_left, inner_add_left, hee, RCLike.conj_to_real]
  field_simp
  ring

/-- `prop:step`(ii): the kick stays on the unit sphere. -/
theorem norm_kick (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : ‖kick δ e u‖ = 1 := by
  have hZ := Z_pos δ he hu
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hcs := Real.cosh_sq δ
  have key : ⟪kick δ e u, kick δ e u⟫ = 1 := by
    have hue : ⟪e, u⟫ = ⟪u, e⟫ := real_inner_comm _ _
    simp only [kick, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hee,
      huu, hue, RCLike.conj_to_real]
    field_simp
    unfold Z
    linear_combination (⟪u, e⟫ ^ 2 - 1) * hcs
  rw [real_inner_self_eq_norm_sq] at key
  nlinarith [norm_nonneg (kick δ e u)]

/-- Cocycle law of the normalizer, used in `thm:exactness`. -/
theorem Z_add (δ₁ δ₂ : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    Z (δ₁ + δ₂) e u = Z δ₂ e (kick δ₁ e u) * Z δ₁ e u := by
  have hZ := (Z_pos δ₁ he hu).ne'
  have h : Z δ₂ e (kick δ₁ e u) =
      cosh δ₂ + (⟪u, e⟫ * cosh δ₁ + sinh δ₁) / Z δ₁ e u * sinh δ₂ := by
    rw [← inner_kick δ₁ he]; rfl
  rw [h]
  field_simp
  simp only [Z, cosh_add, sinh_add]
  ring

/-- `thm:kick`(ii): kicks along one axis add their rapidities. -/
theorem kick_kick (δ₁ δ₂ : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    kick δ₂ e (kick δ₁ e u) = kick (δ₁ + δ₂) e u := by
  have h1 := (Z_pos δ₁ he hu).ne'
  have h2 := (Z_pos δ₂ he (norm_kick δ₁ he hu)).ne'
  have h12 := Z_add δ₁ δ₂ he hu
  rw [kick, inner_kick δ₁ he, kick.eq_1 (δ₁ + δ₂), h12, mul_inv, mul_smul]
  congr 1
  rw [kick, eq_inv_smul_iff₀ h1, smul_add, smul_inv_smul₀ h1, smul_smul, add_assoc, ← add_smul]
  congr 2
  field_simp
  simp only [Z, cosh_add, sinh_add]
  ring

@[simp] theorem kick_zero : kick 0 e u = u := by simp [kick, Z]

/-- `thm:kick`(ii): the kick of opposite rapidity is the inverse. -/
theorem kick_neg_kick (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : kick (-δ) e (kick δ e u) = u := by
  rw [kick_kick _ _ he hu]; simp

/-- `prop:step`(ii): conjugation by the velocity flip inverts the kick. -/
theorem flip_kick_flip : -kick δ e (-u) = kick (-δ) e u := by
  simp only [kick, Z, inner_neg_left, cosh_neg, sinh_neg]
  rw [← smul_neg]
  congr 1
  · ring_nf
  · module

/-- `prop:step`(ii): with `g = a e`, the curve `t ↦ kick (t a) e u` solves `u' = P_u g`. -/
theorem hasDerivAt_kick (a t : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    HasDerivAt (fun t => kick (t * a) e u)
      (a • e - ⟪kick (t * a) e u, a • e⟫ • kick (t * a) e u) t := by
  have hZ := (Z_pos (t * a) he hu).ne'
  have hm : HasDerivAt (fun t : ℝ => t * a) a t := by simpa using (hasDerivAt_id t).mul_const a
  have hc := hm.cosh
  have hs := hm.sinh
  have hZd : HasDerivAt (fun t => Z (t * a) e u)
      (sinh (t * a) * a + ⟪u, e⟫ * (cosh (t * a) * a)) t := hc.add (hs.const_mul _)
  have hv : HasDerivAt (fun t => u + (sinh (t * a) + (cosh (t * a) - 1) * ⟪u, e⟫) • e)
      ((cosh (t * a) * a + sinh (t * a) * a * ⟪u, e⟫) • e) t :=
    ((hs.add ((hc.sub_const 1).mul_const _)).smul_const e).const_add u
  have := (hZd.inv hZ).smul hv
  refine this.congr_deriv ?_
  rw [inner_smul_right, inner_kick _ he]
  simp only [kick, smul_smul, smul_add, Pi.inv_apply]
  match_scalars <;> field_simp <;> (try unfold Z) <;> ring

/-- `thm:kick`(iv): `d/dt log Z = g · u(t)`. -/
theorem hasDerivAt_log_Z (a t : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    HasDerivAt (fun t => log (Z (t * a) e u)) ⟪a • e, kick (t * a) e u⟫ t := by
  have hZ := (Z_pos (t * a) he hu).ne'
  have hm : HasDerivAt (fun t : ℝ => t * a) a t := by simpa using (hasDerivAt_id t).mul_const a
  have hZd : HasDerivAt (fun t => Z (t * a) e u)
      (sinh (t * a) * a + ⟪u, e⟫ * (cosh (t * a) * a)) t :=
    hm.cosh.add (hm.sinh.const_mul _)
  refine (hZd.log hZ).congr_deriv ?_
  have hi : ⟪a • e, kick (t * a) e u⟫ = a * ⟪kick (t * a) e u, e⟫ := by
    rw [real_inner_comm, inner_smul_right]
  rw [hi, inner_kick _ he]
  field_simp
  ring

/-- Directional derivative of the kick at `u` along `v` (the ambient formula). -/
noncomputable def dkick (δ : ℝ) (e u v : E) : E :=
  (Z δ e u)⁻¹ • (v + ((cosh δ - 1) * ⟪v, e⟫) • e) - ((Z δ e u)⁻¹ * (⟪v, e⟫ * sinh δ)) • kick δ e u

theorem hasDerivAt_kick_dir (v : E) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    HasDerivAt (fun r : ℝ => kick δ e (u + r • v)) (dkick δ e u v) 0 := by
  have hZ := (Z_pos δ he hu).ne'
  have hi : HasDerivAt (fun r : ℝ => ⟪u + r • v, e⟫) ⟪v, e⟫ 0 := by
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const ⟪v, e⟫).const_add ⟪u, e⟫
  have hl : HasDerivAt (fun r : ℝ => u + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add u
  have hZd : HasDerivAt (fun r : ℝ => Z δ e (u + r • v)) (⟪v, e⟫ * sinh δ) 0 :=
    (hi.mul_const _).const_add _
  have hZ0 : Z δ e (u + (0:ℝ) • v) ≠ 0 := by simpa using hZ
  have hw := hl.add ((((hi.const_mul (cosh δ - 1)).const_add (sinh δ))).smul_const e)
  refine ((hZd.inv hZ0).smul hw).congr_deriv ?_
  simp only [zero_smul, add_zero, dkick, kick]
  simp only [Pi.inv_apply, Pi.add_apply, zero_smul, add_zero]
  match_scalars
  all_goals first
    | (field_simp; done)
    | (field_simp; ring)

/-- `thm:kick`(iii): the kick is conformal on the tangent space with factor `Z⁻¹`.
On a tangent space of dimension `D - 1` this gives the Jacobian `Z^{-(D-1)}`. -/
theorem kick_conformal (v w : E) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (hv : ⟪u, v⟫ = 0)
    (hw : ⟪u, w⟫ = 0) :
    ⟪dkick δ e u v, dkick δ e u w⟫ = (Z δ e u)⁻¹ ^ 2 * ⟪v, w⟫ := by
  have hZ := (Z_pos δ he hu).ne'
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  have hcs := Real.cosh_sq δ
  have hv' : ⟪v, u⟫ = 0 := by rw [real_inner_comm]; exact hv
  have hue : ⟪e, u⟫ = ⟪u, e⟫ := real_inner_comm _ _
  have hwe : ⟪e, w⟫ = ⟪w, e⟫ := real_inner_comm _ _
  -- the kicked direction is a unit vector, which removes the quadratic term
  have hkk : ⟪kick δ e u, kick δ e u⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_kick δ he hu]; norm_num
  have cross : ∀ v : E, ⟪v, u⟫ = 0 →
      ⟪v + ((cosh δ - 1) * ⟪v, e⟫) • e, kick δ e u⟫ = ⟪v, e⟫ * sinh δ := by
    intro v hvu
    simp only [kick, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hee,
      hvu, hue, RCLike.conj_to_real]
    field_simp
    unfold Z
    linear_combination ⟪v, e⟫ * ⟪u, e⟫ * hcs
  have base : ⟪v + ((cosh δ - 1) * ⟪v, e⟫) • e, w + ((cosh δ - 1) * ⟪w, e⟫) • e⟫ =
      ⟪v, w⟫ + ⟪v, e⟫ * ⟪w, e⟫ * sinh δ ^ 2 := by
    simp only [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, hee, hwe,
      RCLike.conj_to_real]
    linear_combination ⟪v, e⟫ * ⟪w, e⟫ * hcs
  have cv := cross v hv'
  have cw := cross w (by rw [real_inner_comm]; exact hw)
  rw [real_inner_comm] at cw
  simp only [dkick, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, base, cv,
    cw, hkk, RCLike.conj_to_real]
  ring

end RTS
