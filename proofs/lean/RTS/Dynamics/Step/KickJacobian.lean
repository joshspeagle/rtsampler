import RTS.Dynamics.Step.ExactKick

/-!
# The Jacobian of the kick on the sphere (paper: `thm:kick`(iii))

`boost δ e x = x + (sinh δ |x| + (cosh δ - 1) (x·e)) e` is the space part of the Lorentz boost of the
null vector `(|x|, x)`. It maps `r u` to `r Z(u) K(u)`. Its derivative is a rank-one change of the
identity with determinant `Z(u)`, and polar coordinates turn this into the Jacobian `Z^{-D} Z`
of the kick `K` on the unit sphere.
-/

open MeasureTheory Measure Real Set Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def boost (δ : ℝ) (e x : E) : E :=
  x + (sinh δ * ‖x‖ + (cosh δ - 1) * ⟪x, e⟫) • e

variable {e : E} (δ : ℝ)

theorem boost_smul (he : ‖e‖ = 1) {u : E} (hu : ‖u‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    boost δ e (r • u) = (r * Z δ e u) • kick δ e u := by
  have hZ := (Z_pos δ he hu).ne'
  rw [kick, smul_smul, mul_assoc, mul_inv_cancel₀ hZ, mul_one, boost, norm_smul, hu,
    Real.norm_of_nonneg hr, inner_smul_left, smul_add, smul_smul]
  simp only [RCLike.conj_to_real]
  congr 2; ring

theorem polar {x : E} (hx : x ≠ 0) : ‖(‖x‖⁻¹ • x)‖ = 1 ∧ ‖x‖ • (‖x‖⁻¹ • x) = x := by
  have h := norm_ne_zero_iff.mpr hx
  exact ⟨by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h], by
    rw [smul_smul, mul_inv_cancel₀ h, one_smul]⟩

theorem boost_ne_zero (he : ‖e‖ = 1) {x : E} (hx : x ≠ 0) : boost δ e x ≠ 0 := by
  obtain ⟨h1, h2⟩ := polar hx
  rw [← h2, boost_smul δ he h1 (norm_nonneg x), ← norm_ne_zero_iff, norm_smul,
    norm_kick δ he h1, mul_one, norm_ne_zero_iff]
  exact mul_ne_zero (norm_ne_zero_iff.mpr hx) (Z_pos δ he h1).ne'

theorem Z_kick (he : ‖e‖ = 1) {u : E} (hu : ‖u‖ = 1) :
    Z (-δ) e (kick δ e u) = (Z δ e u)⁻¹ := by
  have h := Z_add δ (-δ) he hu
  have h0 : Z (δ + -δ) e u = 1 := by simp [Z]
  rw [h0] at h
  have hZ := (Z_pos δ he hu).ne'
  field_simp
  linarith

theorem boost_neg_boost (he : ‖e‖ = 1) (x : E) : boost (-δ) e (boost δ e x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [boost]
  obtain ⟨h1, h2⟩ := polar hx
  have hZ := Z_pos δ he h1
  conv_lhs => rw [← h2]
  rw [boost_smul δ he h1 (norm_nonneg x), boost_smul (-δ) he (norm_kick δ he h1) (by positivity),
    kick_neg_kick δ he h1, Z_kick δ he h1, mul_assoc, mul_inv_cancel₀ hZ.ne', mul_one, h2]

/-- The derivative of the boost is a transvection along `e`. -/
theorem hasFDerivAt_boost {x : E} (hx : x ≠ 0) :
    HasFDerivAt (boost δ e) (ContinuousLinearMap.id ℝ E +
      ((sinh δ * ‖x‖⁻¹) • innerSL ℝ x + (cosh δ - 1) • innerSL ℝ e).smulRight e) x := by
  have hn : HasFDerivAt (fun y : E => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
    simp only [sqrt_sq (norm_nonneg _)] at h
    convert h using 1
    ext v; simp; field_simp
  have hi : HasFDerivAt (fun y : E => ⟪y, e⟫) (innerSL ℝ e) x := by
    have := (innerSL ℝ e).hasFDerivAt (x := x)
    simpa [real_inner_comm] using this
  have := (hasFDerivAt_id x).add
    (((hn.const_mul (sinh δ)).add (hi.const_mul (cosh δ - 1))).smul_const e)
  rw [smul_smul] at this
  exact this

variable [FiniteDimensional ℝ E]

theorem det_boost (he : ‖e‖ = 1) (x : E) :
    (ContinuousLinearMap.id ℝ E +
      ((sinh δ * ‖x‖⁻¹) • innerSL ℝ x + (cosh δ - 1) • innerSL ℝ e).smulRight e).det =
      Z δ e (‖x‖⁻¹ • x) := by
  have h := LinearMap.transvection.det (R := ℝ)
    ((((sinh δ * ‖x‖⁻¹) • innerSL ℝ x + (cosh δ - 1) • innerSL ℝ e : E →L[ℝ] ℝ)) : E →ₗ[ℝ] ℝ) e
  have e1 : ((ContinuousLinearMap.id ℝ E +
      ((sinh δ * ‖x‖⁻¹) • innerSL ℝ x + (cosh δ - 1) • innerSL ℝ e).smulRight e : E →L[ℝ] E) :
      E →ₗ[ℝ] E) = LinearMap.transvection
    ((((sinh δ * ‖x‖⁻¹) • innerSL ℝ x + (cosh δ - 1) • innerSL ℝ e : E →L[ℝ] ℝ)) : E →ₗ[ℝ] ℝ) e := by
    ext v; simp [LinearMap.transvection.apply]
  rw [ContinuousLinearMap.det, e1, h]
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  simp [Z, inner_smul_left, he]
  ring

variable [MeasurableSpace E] [BorelSpace E]

/-- Change of variables for the boost. -/
theorem lintegral_boost (μ : Measure E) [μ.IsAddHaarMeasure] (he : ‖e‖ = 1) (F : E → ℝ≥0∞) :
    ∫⁻ x in {0}ᶜ, ENNReal.ofReal (Z δ e (‖x‖⁻¹ • x)) * F (boost δ e x) ∂μ = ∫⁻ x in {0}ᶜ, F x ∂μ := by
  have hm : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton 0).compl
  have im : boost δ e '' {0}ᶜ = {0}ᶜ := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact boost_ne_zero δ he hx
    · intro hy
      refine ⟨boost (-δ) e y, boost_ne_zero (-δ) he hy, ?_⟩
      simpa using boost_neg_boost (-δ) he y
  have inj : InjOn (boost δ e) {0}ᶜ := fun x _ y _ h => by
    rw [← boost_neg_boost δ he x, h, boost_neg_boost δ he y]
  have h := lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hm
    (fun x hx => (hasFDerivAt_boost δ (e := e) hx).hasFDerivWithinAt) inj F
  rw [im] at h
  rw [h]
  refine setLIntegral_congr_fun hm fun x hx => ?_
  rw [det_boost δ he, abs_of_pos (Z_pos δ he (polar hx).1)]

/-- Polar coordinates. -/
theorem lintegral_polar (μ : Measure E) [μ.IsAddHaarMeasure] {F : E → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in {0}ᶜ, F x ∂μ = ∫⁻ u, ∫⁻ r, F ((r : ℝ) • (u : E))
      ∂volumeIoiPow (Module.finrank ℝ E - 1) ∂μ.toSphere := by
  have hm : MeasurableSet ({0}ᶜ : Set E) := (measurableSet_singleton 0).compl
  have h := μ.measurePreserving_homeomorphUnitSphereProd
  have hG : Measurable fun p : sphere (0 : E) 1 × Ioi (0 : ℝ) => F ((p.2 : ℝ) • (p.1 : E)) := by
    fun_prop
  rw [← lintegral_prod _ hG.aemeasurable, ← h.lintegral_comp hG,
    ← lintegral_subtype_comap hm]
  refine lintegral_congr fun x => ?_
  congr 1
  have h1 : ((homeomorphUnitSphereProd E x).1 : E) = ‖(x : E)‖⁻¹ • (x : E) := by simp
  have h2 : ((homeomorphUnitSphereProd E x).2 : ℝ) = ‖(x : E)‖ := by simp
  rw [h1, h2]
  exact (polar x.2).2.symm

/-- Unit directions. -/
abbrev Dir (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem norm_dir (u : Dir E) : ‖(u : E)‖ = 1 := by simp

/-- The kick as a map of the sphere. -/
noncomputable def kickS (he : ‖e‖ = 1) (u : Dir E) : Dir E :=
  ⟨kick δ e u, by simpa using norm_kick δ he (norm_dir u)⟩

/-- `thm:kick`(iii): the kick has the Jacobian `Z^{-(D-1)}` on the unit sphere. -/
theorem lintegral_kickS (μ : Measure E) [μ.IsAddHaarMeasure] (he : ‖e‖ = 1) {g : Dir E → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ u, g (kickS δ he u) * ENNReal.ofReal ((Z δ e (u : E) ^ (Module.finrank ℝ E - 1))⁻¹)
      ∂μ.toSphere = ∫⁻ u, g u ∂μ.toSphere := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact absurd (norm_eq_zero.mpr (Subsingleton.elim e 0)) (by rw [he]; norm_num)
  have hd : 0 < Module.finrank ℝ E := Module.finrank_pos
  set n := Module.finrank ℝ E - 1 with hn
  -- test function `g(direction) 1{|x| < 1}`, with `g` extended by `0`
  let G : E → ℝ≥0∞ := Function.extend (Subtype.val : Dir E → E) g 0
  have mG : Measurable G := by
    have hs : MeasurableSet (sphere (0 : E) 1) := isClosed_sphere.measurableSet
    exact (MeasurableEmbedding.subtypeVal hs).measurable_extend hg measurable_zero
  have eG : ∀ u : Dir E, G u = g u := fun u => Subtype.val_injective.extend_apply g 0 u
  let F : E → ℝ≥0∞ := fun x => G (‖x‖⁻¹ • x) * (Iio (1 : ℝ)).indicator 1 ‖x‖
  have mF : Measurable F :=
    (mG.comp (by fun_prop)).mul ((measurable_one.indicator measurableSet_Iio).comp measurable_norm)
  have eF : ∀ (u : Dir E) (r : ℝ), 0 < r → F (r • (u : E)) = g u * (Iio (1 : ℝ)).indicator 1 r := by
    intro u r hr
    have : ‖r • (u : E)‖ = r := by rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg hr.le]
    simp only [F, this, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, eG]
  -- radial integrals
  have rad : ∀ z : ℝ, 0 < z → ∫⁻ r : Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator 1 ((r : ℝ) * z)
      ∂volumeIoiPow n = ENNReal.ofReal ((z ^ (n + 1))⁻¹ * (1 / (n + 1))) := by
    intro z hz
    have hs : (fun r : Ioi (0 : ℝ) => (Iio (1 : ℝ)).indicator (1 : ℝ → ℝ≥0∞) ((r : ℝ) * z)) =
        (Iio (⟨z⁻¹, inv_pos.mpr hz⟩ : Ioi (0 : ℝ))).indicator 1 := by
      funext r
      have : (r : ℝ) * z < 1 ↔ r < (⟨z⁻¹, inv_pos.mpr hz⟩ : Ioi (0 : ℝ)) := by
        rw [← Subtype.coe_lt_coe, lt_inv_comm₀ r.2 hz, ← one_div, lt_div_iff₀ r.2, mul_comm]
      simp only [indicator, mem_Iio, this, Pi.one_apply]
    rw [hs, lintegral_indicator_one measurableSet_Iio, volumeIoiPow_apply_Iio]
    congr 1
    simp only [inv_pow]; ring
  have mk : Measurable (kickS δ he) := by
    refine Measurable.subtype_mk ?_
    unfold kick Z; fun_prop
  have c0 : ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  -- both sides of the change of variables in polar coordinates
  have B := lintegral_boost δ μ he F
  have mZ : Measurable fun x : E => ENNReal.ofReal (Z δ e (‖x‖⁻¹ • x)) := by unfold Z; fun_prop
  have mb : Measurable (boost δ e) := by unfold boost; fun_prop
  rw [lintegral_polar μ (F := fun x => ENNReal.ofReal (Z δ e (‖x‖⁻¹ • x)) * F (boost δ e x))
    (mZ.mul (mF.comp mb)), lintegral_polar μ mF, ← hn] at B
  have R : ∀ u : Dir E, ∫⁻ r : Ioi (0 : ℝ), F ((r : ℝ) • (u : E)) ∂volumeIoiPow n =
      g u * ENNReal.ofReal (1 / (n + 1)) := by
    intro u
    have h1 := rad 1 one_pos
    simp only [mul_one, one_pow, inv_one, one_mul] at h1
    rw [← h1, ← lintegral_const_mul]
    · exact lintegral_congr fun r => eF u r r.2
    · exact (measurable_one.indicator measurableSet_Iio).comp measurable_subtypeVal
  have L : ∀ u : Dir E, ∫⁻ r : Ioi (0 : ℝ), ENNReal.ofReal (Z δ e (‖(r : ℝ) • (u : E)‖⁻¹ •
      ((r : ℝ) • (u : E)))) * F (boost δ e ((r : ℝ) • (u : E))) ∂volumeIoiPow n =
      g (kickS δ he u) * ENNReal.ofReal ((Z δ e (u : E) ^ n)⁻¹) * ENNReal.ofReal (1 / (n + 1)) := by
    intro u
    have hZ := Z_pos δ he (norm_dir u)
    have h1 : ∀ r : Ioi (0 : ℝ), ENNReal.ofReal (Z δ e (‖(r : ℝ) • (u : E)‖⁻¹ •
        ((r : ℝ) • (u : E)))) * F (boost δ e ((r : ℝ) • (u : E))) =
        ENNReal.ofReal (Z δ e (u : E)) * g (kickS δ he u) *
          (Iio (1 : ℝ)).indicator 1 ((r : ℝ) * Z δ e (u : E)) := by
      intro r
      have r0 : (0 : ℝ) < r := r.2
      have : ‖(r : ℝ) • (u : E)‖ = r := by
        rw [norm_smul, norm_dir, mul_one, Real.norm_of_nonneg r0.le]
      rw [this, smul_smul, inv_mul_cancel₀ r0.ne', one_smul,
        boost_smul δ he (norm_dir u) r0.le, mul_assoc]
      congr 1
      exact eF (kickS δ he u) _ (mul_pos r0 hZ)
    simp only [h1]
    rw [lintegral_const_mul, rad _ hZ, mul_comm (ENNReal.ofReal (Z δ e (u : E))), mul_assoc,
      mul_assoc, ← ENNReal.ofReal_mul hZ.le, ← ENNReal.ofReal_mul (by positivity)]
    · congr 2
      field_simp
      ring
    · exact (measurable_one.indicator measurableSet_Iio).comp
        (measurable_subtypeVal.mul_const _)
  simp only [L, R] at B
  have mg1 : Measurable fun u : Dir E => g (kickS δ he u) *
      ENNReal.ofReal ((Z δ e (u : E) ^ n)⁻¹) := by
    refine (hg.comp mk).mul ?_
    unfold Z; fun_prop
  rw [lintegral_mul_const _ mg1, lintegral_mul_const _ hg] at B
  exact (ENNReal.mul_left_inj c0 ENNReal.ofReal_ne_top).mp B

end RTS
