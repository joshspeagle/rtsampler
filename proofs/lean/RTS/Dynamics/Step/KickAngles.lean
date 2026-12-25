import RTS.Dynamics.Step.ExactKick

/-!
# Angles, displacement and smoothness of the kick (paper: `thm:kick`)
-/

open Real Set MeasureTheory
open scoped RealInnerProductSpace

namespace RTS.KickMore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e u : E}

theorem abs_inner_le (he : ‖e‖ = 1) (hu : ‖u‖ = 1) : -1 ≤ ⟪u, e⟫ ∧ ⟪u, e⟫ ≤ 1 :=
  abs_le.mp (by simpa [he, hu] using abs_real_inner_le_norm u e)

/-- `tan (ψ/2)² = (1 - cos ψ) / (1 + cos ψ)`. -/
theorem tan_half (x : ℝ) (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    tan (arccos x / 2) = √((1 - x) / (1 + x)) := by
  have a0 := arccos_nonneg x
  have a1 := arccos_le_pi x
  rw [tan_eq_sin_div_cos, sin_half_eq_sqrt a0 (by linarith [pi_pos]), cos_half (by linarith [pi_pos]) a1,
    cos_arccos h1 h2, ← sqrt_div (by linarith)]
  congr 1
  rcases h1.eq_or_lt with h | h
  · rw [← h]; norm_num
  · field_simp

/-- `thm:kick`(i): with the angle `ψ` between the direction and `e`, a kick gives
`tan (ψ_h/2) = e^{-δ} tan (ψ₀/2)`, away from the antipode `ψ₀ = π`. -/
theorem half_angle (δ : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (h : ⟪u, e⟫ ≠ -1) :
    tan (arccos ⟪kick δ e u, e⟫ / 2) = exp (-δ) * tan (arccos ⟪u, e⟫ / 2) := by
  obtain ⟨a1, a2⟩ := abs_inner_le he hu
  obtain ⟨b1, b2⟩ := abs_inner_le he (norm_kick δ he hu)
  have hZ := Z_pos δ he hu
  have a3 : 0 < 1 + ⟪u, e⟫ := by linarith [lt_of_le_of_ne a1 (Ne.symm h)]
  rw [tan_half _ b1 b2, tan_half _ a1 a2, ← sqrt_sq (exp_pos (-δ)).le, ← sqrt_mul (sq_nonneg _)]
  congr 1
  rw [inner_kick δ he]
  have e1 : cosh δ - sinh δ = exp (-δ) := cosh_sub_sinh δ
  have e2 : cosh δ + sinh δ = exp δ := cosh_add_sinh δ
  have n1 : 1 - (⟪u, e⟫ * cosh δ + sinh δ) / Z δ e u = (1 - ⟪u, e⟫) * exp (-δ) / Z δ e u := by
    rw [← e1]; field_simp; unfold Z; ring
  have n2 : 1 + (⟪u, e⟫ * cosh δ + sinh δ) / Z δ e u = (1 + ⟪u, e⟫) * exp δ / Z δ e u := by
    rw [← e2]; field_simp; unfold Z; ring
  rw [n1, n2, exp_neg]
  field_simp

/-- At the antipode the kick does nothing. -/
theorem kick_antipode (δ : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (h : ⟪u, e⟫ = -1) : kick δ e u = u := by
  have : u = -e := by
    have h1 : ⟪u, -e⟫ = 1 := by rw [inner_neg_right, h, neg_neg]
    exact (inner_eq_one_iff_of_norm_eq_one hu (by rw [norm_neg, he])).mp h1
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have c : cosh δ - sinh δ ≠ 0 := by rw [cosh_sub_sinh]; exact (exp_pos _).ne'
  subst this
  rw [kick, inv_smul_eq_iff₀ (Z_pos δ he hu).ne']
  simp only [Z, inner_neg_left, hee]
  module

/-- `thm:kick`(iii): `sin ψ_h = sin ψ₀ / Z`. -/
theorem sine_rule (δ : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    sin (arccos ⟪kick δ e u, e⟫) = sin (arccos ⟪u, e⟫) / Z δ e u := by
  have hZ := Z_pos δ he hu
  have hcs := Real.cosh_sq δ
  rw [sin_arccos, sin_arccos, ← sqrt_sq hZ.le, ← sqrt_div' _ (sq_nonneg _)]
  congr 1
  rw [inner_kick δ he]
  field_simp
  unfold Z
  linear_combination (1 - ⟪u, e⟫ ^ 2) * hcs

/-- The component of the kicked direction across the axis is `(u - (u·e) e) / Z`. -/
theorem kick_perp (δ : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    kick δ e u - ⟪kick δ e u, e⟫ • e = (Z δ e u)⁻¹ • (u - ⟪u, e⟫ • e) := by
  have hZ := (Z_pos δ he hu).ne'
  rw [inner_kick δ he, kick]
  match_scalars
  · field_simp
  · field_simp; ring

/-- `thm:kick`(iv): the displacement `∫₀ʰ u(t) dt` of a kick by `g = a e`, with
`u = cos ψ₀ e + sin ψ₀ n`. -/
theorem displacement [CompleteSpace E] {a : ℝ} (ha : a ≠ 0) (h : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {n : E}
    (hn : u = ⟪u, e⟫ • e + sin (arccos ⟪u, e⟫) • n) :
    ∫ t in (0 : ℝ)..h, kick (t * a) e u = a⁻¹ • ((log (Z (h * a) e u)) • e +
      (arccos ⟪u, e⟫ - arccos ⟪kick (h * a) e u, e⟫) • n) := by
  obtain ⟨a1, a2⟩ := abs_inner_le he hu
  have ang : ∀ t, HasDerivAt (fun t => arccos ⟪kick (t * a) e u, e⟫)
      (-(a * (sin (arccos ⟪u, e⟫) / Z (t * a) e u))) t := fun t => by
    by_cases hx : ⟪u, e⟫ ^ 2 = 1
    · -- on the axis the direction does not move
      have s0 : sin (arccos ⟪u, e⟫) = 0 := by rw [sin_arccos, hx]; simp
      have fix : ∀ t, ⟪kick (t * a) e u, e⟫ = ⟪u, e⟫ := fun t => by
        have hZ := (Z_pos (t * a) he hu).ne'
        rw [inner_kick _ he, div_eq_iff hZ]; unfold Z; linear_combination (-sinh (t * a)) * hx
      simp only [fix, s0, zero_div, mul_zero, neg_zero]
      exact hasDerivAt_const t _
    · have hZ := Z_pos (t * a) he hu
      have hk := (hasDerivAt_kick a t he hu).inner ℝ (hasDerivAt_const t e)
      have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
      have hs := sine_rule (t * a) he hu
      have s1 : 0 < 1 - ⟪u, e⟫ ^ 2 := by
        have : ⟪u, e⟫ ^ 2 ≤ 1 := by nlinarith
        exact sub_pos.mpr (lt_of_le_of_ne this hx)
      have s2 : 0 < sin (arccos ⟪kick (t * a) e u, e⟫) := by
        rw [hs, sin_arccos]; exact div_pos (sqrt_pos.mpr s1) hZ
      have s3 : sin (arccos ⟪kick (t * a) e u, e⟫) ^ 2 = 1 - ⟪kick (t * a) e u, e⟫ ^ 2 := by
        obtain ⟨b1, b2⟩ := abs_inner_le he (norm_kick (t * a) he hu)
        rw [sin_arccos, sq_sqrt]; nlinarith
      have n1 : ⟪kick (t * a) e u, e⟫ ≠ -1 := fun hc => by
        rw [hc] at s3 s2; nlinarith [pow_pos s2 2]
      have n2 : ⟪kick (t * a) e u, e⟫ ≠ 1 := fun hc => by
        rw [hc] at s3 s2; nlinarith [pow_pos s2 2]
      refine ((hasDerivAt_arccos n1 n2).comp t hk).congr_deriv ?_
      rw [← hs, ← sin_arccos]
      simp only [inner_zero_right, inner_sub_left, inner_smul_left, inner_smul_right, hee,
        RCLike.conj_to_real]
      field_simp
      linear_combination a * s3
  have key : ∀ t, HasDerivAt (fun t => a⁻¹ • ((log (Z (t * a) e u)) • e +
      (arccos ⟪u, e⟫ - arccos ⟪kick (t * a) e u, e⟫) • n)) (kick (t * a) e u) t := fun t => by
    have hZ := (Z_pos (t * a) he hu).ne'
    have h1 := (((hasDerivAt_log_Z a t he hu).smul_const e).add
      (((ang t).const_sub (arccos ⟪u, e⟫)).smul_const n)).const_smul a⁻¹
    refine h1.congr_deriv ?_
    have hp := kick_perp (t * a) he hu
    have hq : u - ⟪u, e⟫ • e = sin (arccos ⟪u, e⟫) • n := sub_eq_iff_eq_add'.mpr hn
    rw [hq] at hp
    have hi : ⟪a • e, kick (t * a) e u⟫ = a * ⟪kick (t * a) e u, e⟫ := by
      rw [real_inner_comm, inner_smul_right]
    rw [hi]
    have hr : kick (t * a) e u = ⟪kick (t * a) e u, e⟫ • e +
        ((Z (t * a) e u)⁻¹ * sin (arccos ⟪u, e⟫)) • n := by
      rw [mul_smul, ← hp]; abel
    conv_rhs => rw [hr]
    match_scalars <;> field_simp
  have hc : Continuous fun t => kick (t * a) e u := continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_kick a t he hu).continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => key t) (hc.intervalIntegrable _ _)]
  simp [Z]

/-- `thm:kick`(iii): the kick is smooth near the unit sphere. Its inverse is the kick of opposite
rapidity (`kick_neg_kick`), so it is a diffeomorphism. -/
theorem contDiffAt_kick (δ : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (kick δ e) u := by
  have hZ := (Z_pos δ he hu).ne'
  refine ContDiffAt.smul (ContDiffAt.inv ?_ hZ) ?_
  · exact contDiffAt_const.add ((contDiffAt_id.inner ℝ contDiffAt_const).mul contDiffAt_const)
  · exact contDiffAt_id.add ((contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_id.inner ℝ contDiffAt_const))).smul contDiffAt_const)

end RTS.KickMore
