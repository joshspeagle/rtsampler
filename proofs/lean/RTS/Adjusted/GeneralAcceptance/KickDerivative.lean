import RTS.Dynamics.Step.KickAngles
import RTS.Dynamics.Step.KickEquation

/-!
# The derivative of the kick on the unit sphere (paper: `thm:acceptance`)

`kick δ e u` is defined for every `u` of the space (`RTS.kick`). This module bounds the map and its derivative at unit vectors `u`, for a unit
axis `e` and any rapidity `δ`.

* `fderiv_kick`: the derivative at `u` in the direction `v` is `dkick δ e u v`.
* `norm_dkick`: the kick is conformal, `|dkick δ e u v| = |v| / Z` for `v` orthogonal to `u`. So the factor is at most `e^{|δ|}` (`norm_dkick_le`).
* `norm_dkick_sub`: on tangent vectors the derivative differs from the identity by at most `e^{|δ|} - 1`, and this is the best constant.
* `norm_kick_sub`: the kick moves a direction by at most `|δ|`.
* `fderiv_kick_neg`: the derivative of `u ↦ kick δ e (-u) = -kick (-δ) e u`.
-/

open Real Set
open scoped RealInnerProductSpace

namespace RTS.AccKick

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e u : E} (δ : ℝ)

/-! ### The normalizer -/

theorem cos_le (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : |⟪u, e⟫| ≤ 1 := by
  have := abs_real_inner_le_norm u e
  rwa [he, hu, one_mul] at this

/-- The normalizer lies between `e^{-|δ|}` and `e^{|δ|}`. -/
theorem Z_mem (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : exp (-|δ|) ≤ Z δ e u ∧ Z δ e u ≤ exp |δ| := by
  have h : |⟪u, e⟫ * sinh δ| ≤ sinh |δ| := by
    rw [abs_mul, abs_sinh]
    exact mul_le_of_le_one_left (sinh_nonneg_iff.mpr (abs_nonneg _)) (cos_le he hu)
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have c : cosh δ = cosh |δ| := (cosh_abs δ).symm
  constructor
  · rw [← cosh_sub_sinh, Z, c]; linarith
  · rw [← cosh_add_sinh, Z, c]; linarith

theorem inv_Z_le (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : (Z δ e u)⁻¹ ≤ exp |δ| := by
  rw [← inv_inv (exp |δ|), ← exp_neg]
  exact inv_anti₀ (exp_pos _) (Z_mem δ he hu).1

/-- `|1/Z - 1| ≤ e^{|δ|} - 1`. -/
theorem abs_inv_Z_sub (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : |(Z δ e u)⁻¹ - 1| ≤ exp |δ| - 1 := by
  have a := inv_Z_le δ he hu
  have b : exp (-|δ|) ≤ (Z δ e u)⁻¹ := by
    rw [exp_neg]; exact inv_anti₀ (Z_pos δ he hu) (Z_mem δ he hu).2
  have c := add_one_le_exp |δ|
  have d := add_one_le_exp (-|δ|)
  rw [abs_le]; constructor <;> linarith

/-- `e^{1/2} ≤ 33/20`. -/
theorem exp_half : exp (1 / 2) ≤ 33 / 20 := by
  have h : exp (1 / 2) ^ 2 = exp 1 := by rw [← exp_natCast_mul]; norm_num
  have := exp_one_lt_d9
  nlinarith [exp_pos (1 / 2 : ℝ)]

theorem exp_le {x : ℝ} (hx : x ≤ 1 / 2) : exp x ≤ 33 / 20 := (exp_le_exp.mpr hx).trans exp_half

/-- `e^x - 1 ≤ (13/10) x` for `0 ≤ x ≤ 1/2`, by convexity. -/
theorem exp_sub_one_le {x : ℝ} (x0 : 0 ≤ x) (hx : x ≤ 1 / 2) : exp x - 1 ≤ 13 / 10 * x := by
  have h := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 2 : ℝ)) (by linarith : (0 : ℝ) ≤ 1 - 2 * x) (by linarith : (0 : ℝ) ≤ 2 * x) (by ring)
  have e : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (1 / 2 : ℝ) = x := by simp only [smul_eq_mul]; ring
  rw [e, smul_eq_mul, smul_eq_mul, exp_zero] at h
  nlinarith [exp_half]

/-! ### The derivative -/

/-- **The derivative of the kick** at a unit vector is the map `dkick` of `Kick`. -/
theorem fderiv_kick (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (v : E) : fderiv ℝ (kick δ e) u v = dkick δ e u v := by
  have h := ((KickMore.contDiffAt_kick δ he hu (k := 1)).differentiableAt one_ne_zero).hasFDerivAt
  have l : HasDerivAt (fun r : ℝ => u + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have k := HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using h) l
  exact k.unique (hasDerivAt_kick_dir δ v he hu)

/-- **The kick is conformal**: tangent vectors are scaled by `1/Z`. -/
theorem norm_dkick (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {v : E} (hv : ⟪u, v⟫ = 0) : ‖dkick δ e u v‖ = (Z δ e u)⁻¹ * ‖v‖ := by
  have h := kick_conformal δ v v he hu hv hv
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← mul_pow] at h
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (inv_pos.mpr (Z_pos δ he hu)).le (norm_nonneg _)) two_ne_zero).mp h

theorem norm_dkick_le (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {v : E} (hv : ⟪u, v⟫ = 0) : ‖dkick δ e u v‖ ≤ exp |δ| * ‖v‖ := by
  rw [norm_dkick δ he hu hv]
  exact mul_le_mul_of_nonneg_right (inv_Z_le δ he hu) (norm_nonneg _)

/-- Tangent vectors: `|DK v - v|² = (1 - 1/Z)² |v|² + 2 (cosh δ - 1) (v · e)² / Z²`. -/
theorem sq_dkick_sub (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {v : E} (hv : ⟪u, v⟫ = 0) :
    ‖dkick δ e u v - v‖ ^ 2 = (1 - (Z δ e u)⁻¹) ^ 2 * ‖v‖ ^ 2 + 2 * (Z δ e u)⁻¹ ^ 2 * (cosh δ - 1) * ⟪v, e⟫ ^ 2 := by
  have hZ := (Z_pos δ he hu).ne'
  have k : ⟪kick δ e u, v⟫ = (Z δ e u)⁻¹ * ((sinh δ + (cosh δ - 1) * ⟪u, e⟫) * ⟪v, e⟫) := by
    rw [kick, real_inner_smul_left, inner_add_left, real_inner_smul_left, hv, zero_add, real_inner_comm v e]
  have i : ⟪dkick δ e u v, v⟫ = (Z δ e u)⁻¹ * ‖v‖ ^ 2 - (Z δ e u)⁻¹ ^ 2 * (cosh δ - 1) * ⟪v, e⟫ ^ 2 := by
    rw [dkick, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_add_left, real_inner_smul_left, k, real_inner_self_eq_norm_sq,
      real_inner_comm v e]
    have z : (Z δ e u)⁻¹ * (cosh δ + ⟪u, e⟫ * sinh δ) = 1 := inv_mul_cancel₀ hZ
    linear_combination -(Z δ e u)⁻¹ * (cosh δ - 1) * ⟪v, e⟫ ^ 2 * z + (Z δ e u)⁻¹ ^ 2 * ⟪v, e⟫ ^ 2 * cosh_sq δ
  rw [norm_sub_sq_real, norm_dkick δ he hu hv, i]
  ring

/-- `|sinh δ + (cosh δ - 1) t| ≤ (e^{|δ|} - 1) Z` for `|t| ≤ 1`, with equality at the antipode of the axis. -/
theorem abs_sinh_add_le {t : ℝ} (ht : |t| ≤ 1) : |sinh δ + (cosh δ - 1) * t| ≤ (exp |δ| - 1) * (cosh δ + t * sinh δ) := by
  obtain ⟨t0, t1⟩ := abs_le.mp ht
  have c1 := one_le_cosh δ
  have cs := cosh_sq δ
  rcases le_total 0 δ with h | h
  · have s0 := sinh_nonneg_iff.mpr h
    have cs1 : cosh δ ≤ 1 + sinh δ := by nlinarith
    have k : 0 ≤ (1 + t) * ((cosh δ + sinh δ) * (cosh δ - 1)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have p : 0 ≤ sinh δ + (cosh δ - 1) * t := by nlinarith
    rw [abs_of_nonneg h, ← cosh_add_sinh, abs_of_nonneg p]
    linear_combination k + t * cs
  · have s0 := sinh_nonpos_iff.mpr h
    have cs1 : cosh δ ≤ 1 - sinh δ := by nlinarith
    have k : 0 ≤ (1 - t) * ((cosh δ - sinh δ) * (cosh δ - 1)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have p : sinh δ + (cosh δ - 1) * t ≤ 0 := by nlinarith
    rw [abs_of_nonpos h, ← cosh_sub_sinh, abs_of_nonpos p]
    linear_combination k - t * cs

/-- **The derivative of the kick is close to the identity on tangent vectors**: `|DK v - v| ≤ (e^{|δ|} - 1) |v|`. -/
theorem norm_dkick_sub (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {v : E} (hv : ⟪u, v⟫ = 0) : ‖dkick δ e u v - v‖ ≤ (exp |δ| - 1) * ‖v‖ := by
  have z0 := Z_pos δ he hu
  have E0 : 0 ≤ exp |δ| - 1 := by have := add_one_le_exp |δ|; linarith [abs_nonneg δ]
  -- the component of a tangent vector along the axis
  have b : ⟪v, e⟫ ^ 2 ≤ ‖v‖ ^ 2 * (1 - ⟪u, e⟫ ^ 2) := by
    have a1 : ⟪v, e⟫ = ⟪v, e - ⟪u, e⟫ • u⟫ := by rw [inner_sub_right, real_inner_smul_right, real_inner_comm u v, hv]; ring
    have a2 : ‖e - ⟪u, e⟫ • u‖ ^ 2 = 1 - ⟪u, e⟫ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, hu, he, mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm e u]; ring
    rw [← a2, ← mul_pow, a1, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have k := abs_sinh_add_le δ (cos_le he hu)
  refine le_of_sq_le_sq ?_ (mul_nonneg E0 (norm_nonneg _))
  rw [sq_dkick_sub δ he hu hv]
  have c1 := one_le_cosh δ
  calc (1 - (Z δ e u)⁻¹) ^ 2 * ‖v‖ ^ 2 + 2 * (Z δ e u)⁻¹ ^ 2 * (cosh δ - 1) * ⟪v, e⟫ ^ 2
      ≤ (1 - (Z δ e u)⁻¹) ^ 2 * ‖v‖ ^ 2 + 2 * (Z δ e u)⁻¹ ^ 2 * (cosh δ - 1) * (‖v‖ ^ 2 * (1 - ⟪u, e⟫ ^ 2)) := by gcongr
    _ = ((Z δ e u)⁻¹ * (sinh δ + (cosh δ - 1) * ⟪u, e⟫)) ^ 2 * ‖v‖ ^ 2 := by
      have z : (Z δ e u)⁻¹ * (cosh δ + ⟪u, e⟫ * sinh δ) = 1 := inv_mul_cancel₀ z0.ne'
      have z' : 1 - (Z δ e u)⁻¹ = (Z δ e u)⁻¹ * (cosh δ + ⟪u, e⟫ * sinh δ - 1) := by linear_combination -z
      rw [z']
      linear_combination (Z δ e u)⁻¹ ^ 2 * ‖v‖ ^ 2 * (1 - ⟪u, e⟫ ^ 2) * cosh_sq δ
    _ ≤ (exp |δ| - 1) ^ 2 * ‖v‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_mul, abs_of_pos (inv_pos.mpr z0), inv_mul_le_iff₀ z0, mul_comm (Z δ e u)]
      exact k
    _ = _ := by ring

/-- **The kick moves a direction by at most `|δ|`.** The kick is the flow of a tangential field of length at most `|δ|` over unit time. -/
theorem norm_kick_sub (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : ‖kick δ e u - u‖ ≤ |δ| := by
  have b : ∀ t ∈ Ico (0 : ℝ) 1, ‖δ • e - ⟪kick (t * δ) e u, δ • e⟫ • kick (t * δ) e u‖ ≤ |δ| := fun t _ => by
    have k := norm_kick (t * δ) he hu
    have n : ‖δ • e‖ = |δ| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    refine le_of_sq_le_sq ?_ (abs_nonneg δ)
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm _ (δ • e), norm_smul _ (kick (t * δ) e u), n, k, mul_one, Real.norm_eq_abs, sq_abs ⟪_, _⟫]
    nlinarith [sq_nonneg ⟪kick (t * δ) e u, δ • e⟫]
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t : ℝ => kick (t * δ) e u)
    (fun t _ => (hasDerivAt_kick δ t he hu).hasDerivWithinAt) b
  simpa using h

/-- The component along the axis: the derivative of `e · kick δ e u` is `(e · v) / Z²`. -/
theorem inner_dkick (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (v : E) : ⟪dkick δ e u v, e⟫ = (Z δ e u)⁻¹ ^ 2 * ⟪v, e⟫ := by
  have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have z : (Z δ e u)⁻¹ * (cosh δ + ⟪u, e⟫ * sinh δ) = 1 := inv_mul_cancel₀ (Z_pos δ he hu).ne'
  rw [dkick, inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_add_left, real_inner_smul_left, ee, inner_kick δ he, div_eq_mul_inv]
  linear_combination -(Z δ e u)⁻¹ * ⟪v, e⟫ * cosh δ * z + (Z δ e u)⁻¹ ^ 2 * ⟪v, e⟫ * cosh_sq δ

/-- The derivative of `log Z` along `v` is `(e · v) sinh δ / Z`. -/
theorem hasFDerivAt_log_Z (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    HasFDerivAt (fun u => log (Z δ e u)) (((Z δ e u)⁻¹ * sinh δ) • innerSL ℝ e) u := by
  have h : HasFDerivAt (Z δ e) (sinh δ • innerSL ℝ e) u := by
    have h1 : HasFDerivAt (fun u : E => cosh δ + innerSL ℝ e u * sinh δ) (sinh δ • innerSL ℝ e) u :=
      ((innerSL ℝ e).hasFDerivAt.mul_const (sinh δ)).const_add _
    refine h1.congr_of_eventuallyEq (.of_forall fun u => ?_)
    change cosh δ + ⟪u, e⟫ * sinh δ = cosh δ + ⟪e, u⟫ * sinh δ
    rw [real_inner_comm]
  have k := h.log (Z_pos δ he hu).ne'
  rwa [smul_smul] at k

/-! ### The kick of the opposite direction -/

theorem kick_neg_dir : kick δ e (-u) = -kick (-δ) e u := by rw [← flip_kick_flip, neg_neg]

theorem fderiv_kick_neg (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (v : E) : fderiv ℝ (fun u => kick δ e (-u)) u v = -dkick (-δ) e u v := by
  have h : (fun u => kick δ e (-u)) = fun u => -kick (-δ) e u := funext fun _ => kick_neg_dir δ
  rw [h, fderiv_fun_neg, _root_.neg_apply, fderiv_kick _ he hu]

theorem contDiffAt_kick_neg (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {k : WithTop ℕ∞} : ContDiffAt ℝ k (fun u => kick δ e (-u)) u := by
  have h : (fun u => kick δ e (-u)) = fun u => -kick (-δ) e u := funext fun _ => kick_neg_dir δ
  rw [h]; exact (KickMore.contDiffAt_kick (-δ) he hu).neg

theorem norm_kick_neg_add (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : ‖kick δ e (-u) + u‖ ≤ |δ| := by
  rw [kick_neg_dir, neg_add_eq_sub, norm_sub_rev, ← abs_neg δ]; exact norm_kick_sub (-δ) he hu

end RTS.AccKick
