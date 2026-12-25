import RTS.Dynamics.Step.KickJacobian

/-!
# The directional thermostat (paper: `prop:directional`)

Noise along the tangent fields `V_a f (u) = Df(u)[a - (u·a) u]` adds `½ ∑ V_a²` to the generator of
the ray tracer. This operator does not preserve the uniform law on the sphere. Adding the drift
`-(D-1)/2 ∑ (u·a) a` to the kick makes it symmetric, for every family of noise directions `a`.

The input is the integration by parts `∫ V_a f = (D-1) ∫ (u·a) f`, obtained by differentiating the
change of variables of the kick (`SphereKick.lintegral_kickS`) at `δ = 0`.
-/

open MeasureTheory Measure Real Set Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Derivative of `f` along the tangent field `P_u a`. -/
noncomputable def tang (a : E) (f : E → ℝ) (u : E) : ℝ := fderiv ℝ f u (a - ⟪u, a⟫ • u)

theorem contDiff_tang {n : WithTop ℕ∞} (a : E) {f : E → ℝ} (hf : ContDiff ℝ (n + 1) f) :
    ContDiff ℝ n (tang a f) := by
  unfold tang
  exact (hf.fderiv_right le_rfl).clm_apply
    (contDiff_const.sub ((contDiff_id.inner ℝ contDiff_const).smul contDiff_id))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem continuous_Z {e : E} : Continuous fun p : ℝ × Dir E => Z p.1 e (p.2 : E) := by
  unfold Z; fun_prop

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem continuous_kick {e : E} (he : ‖e‖ = 1) :
    Continuous fun p : ℝ × Dir E => kick p.1 e (p.2 : E) := by
  unfold kick
  exact (continuous_Z.inv₀ fun p => (Z_pos p.1 he (norm_dir p.2)).ne').smul (by fun_prop)

/-- The change of variables of the kick for real functions. -/
theorem integral_kickS (μ : Measure E) [μ.IsAddHaarMeasure] (δ : ℝ) {e : E} (he : ‖e‖ = 1)
    {g : Dir E → ℝ} (hg : Continuous g) :
    ∫ u, (Z δ e (u : E) ^ (Module.finrank ℝ E - 1))⁻¹ * g (kickS δ he u) ∂μ.toSphere =
      ∫ u, g u ∂μ.toSphere := by
  set n := Module.finrank ℝ E - 1
  have ck : Continuous (kickS δ he) :=
    ((continuous_kick he).comp (by fun_prop : Continuous fun u : Dir E => (δ, u))).subtype_mk _
  have cZ : Continuous fun u : Dir E => (Z δ e (u : E) ^ n)⁻¹ :=
    ((continuous_Z.comp (by fun_prop : Continuous fun u : Dir E => (δ, u))).pow n).inv₀
      fun u => (pow_pos (Z_pos δ he (norm_dir u)) n).ne'
  have hm : (μ.toSphere.withDensity fun u => ENNReal.ofReal ((Z δ e (u : E) ^ n)⁻¹)).map
      (kickS δ he) = μ.toSphere := by
    ext s hs
    rw [← lintegral_indicator_one hs, ← lintegral_indicator_one hs,
      lintegral_map (measurable_one.indicator hs) ck.measurable,
      ← lintegral_kickS δ μ he (measurable_one.indicator hs)]
    refine (lintegral_withDensity_eq_lintegral_mul _ cZ.measurable.ennreal_ofReal
        ((measurable_one.indicator hs).comp ck.measurable)).trans ?_
    exact lintegral_congr fun u => mul_comm _ _
  conv_rhs => rw [← hm]
  rw [integral_map ck.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul cZ.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have : 0 ≤ (Z δ e (u : E) ^ n)⁻¹ := (inv_pos.mpr (pow_pos (Z_pos δ he (norm_dir u)) n)).le
  simp only [ENNReal.toReal_ofReal this, smul_eq_mul]

theorem integral_tang_unit (μ : Measure E) [μ.IsAddHaarMeasure] {e : E} (he : ‖e‖ = 1)
    {f : E → ℝ} (hf : ContDiff ℝ 1 f) :
    ∫ u : Dir E, (tang e f u - ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ⟪(u : E), e⟫ * f u)
      ∂μ.toSphere = 0 := by
  set n := Module.finrank ℝ E - 1
  let F : ℝ → Dir E → ℝ := fun δ u => (Z δ e (u : E) ^ n)⁻¹ * f (kick δ e u)
  let F' : ℝ → Dir E → ℝ := fun δ u =>
    (Z δ e (u : E) ^ n)⁻¹ * (tang e f (kick δ e u) - n * ⟪kick δ e (u : E), e⟫ * f (kick δ e u))
  have cZ : Continuous fun p : ℝ × Dir E => (Z p.1 e (p.2 : E) ^ n)⁻¹ :=
    (continuous_Z.pow n).inv₀ fun p => (pow_pos (Z_pos p.1 he (norm_dir p.2)) n).ne'
  have ck := continuous_kick (e := e) he
  have cF : Continuous fun p : ℝ × Dir E => F p.1 p.2 := cZ.mul (hf.continuous.comp ck)
  have cT : Continuous (tang e f) := (contDiff_tang (n := 0) e (by simpa using hf)).continuous
  have cF' : Continuous fun p : ℝ × Dir E => F' p.1 p.2 :=
    cZ.mul ((cT.comp ck).sub ((continuous_const.mul (ck.inner continuous_const)).mul
      (hf.continuous.comp ck)))
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_univ (X := Dir E))).exists_bound_of_continuousOn cF'.continuousOn
  have sl : ∀ δ : ℝ, Continuous fun u : Dir E => (δ, u) := fun δ => by fun_prop
  have hd : ∀ δ : ℝ, ∀ u : Dir E, HasDerivAt (fun t => F t u) (F' δ u) δ := by
    intro δ u
    have hu := norm_dir u
    have hZ := Z_pos δ he hu
    have h1 := hasDerivAt_kick (1 : ℝ) δ he hu
    simp only [mul_one, one_smul] at h1
    have h2 := ((hf.differentiable one_ne_zero _).hasFDerivAt (x := kick δ e (u : E))).comp_hasDerivAt
      δ h1
    have h3 : HasDerivAt (fun t => Z t e (u : E)) (sinh δ + ⟪(u : E), e⟫ * cosh δ) δ :=
      (hasDerivAt_cosh δ).add ((hasDerivAt_sinh δ).const_mul _)
    have h4 := (h3.pow n).inv (pow_pos hZ n).ne'
    refine (h4.mul h2).congr_deriv ?_
    simp only [F', tang, Function.comp]
    rw [inner_kick δ he]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      simp only [hm, Nat.succ_sub_one, Pi.pow_apply, Pi.inv_apply]
      generalize (fderiv ℝ f (kick δ e (u : E))) _ = A
      simp only [Nat.succ_eq_add_one, pow_succ]
      field_simp
      ring
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ.toSphere) (F := F)
    (F' := F') (x₀ := 0) (bound := fun _ => C) (s := Ioo (-1) 1) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (.of_forall fun δ => (cF.comp (sl δ)).aestronglyMeasurable)
    ((cF.comp (sl 0)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (cF'.comp (sl 0)).aestronglyMeasurable
    (.of_forall fun u δ hδ => hC (δ, u) ⟨Ioo_subset_Icc_self hδ, mem_univ _⟩)
    (integrable_const C)
    (.of_forall fun u δ _ => hd δ u)
  have hc : (fun δ => ∫ u, F δ u ∂μ.toSphere) = fun _ => ∫ u : Dir E, f u ∂μ.toSphere := by
    funext δ
    exact integral_kickS μ δ he (g := fun u : Dir E => f u) (hf.continuous.comp continuous_subtypeVal)
  have h0 := key.2
  rw [hc] at h0
  have := h0.unique (hasDerivAt_const _ _)
  rw [← this]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have k0 : kick 0 e (u : E) = u := by simp [kick, Z]
  have z0 : Z 0 e (u : E) = 1 := by simp [Z]
  simp only [F', k0, z0, one_pow, inv_one, one_mul]

/-- Integration by parts on the sphere: `∫ V_a f = (D-1) ∫ (u·a) f`. -/
theorem integral_tang (μ : Measure E) [μ.IsAddHaarMeasure] (a : E) {f : E → ℝ}
    (hf : ContDiff ℝ 1 f) :
    ∫ u : Dir E, (tang a f u - ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ⟪(u : E), a⟫ * f u)
      ∂μ.toSphere = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [tang]
  have h := integral_tang_unit μ (e := ‖a‖⁻¹ • a) (by simp [norm_smul, ha]) hf
  have hs : ∀ u : Dir E, tang a f u - ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ⟪(u : E), a⟫ * f u =
      ‖a‖ * (tang (‖a‖⁻¹ • a) f u -
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ⟪(u : E), ‖a‖⁻¹ • a⟫ * f u) := by
    intro u
    have hn : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
    have : ‖a‖⁻¹ • a - ⟪(u : E), ‖a‖⁻¹ • a⟫ • (u : E) = ‖a‖⁻¹ • (a - ⟪(u : E), a⟫ • (u : E)) := by
      rw [inner_smul_right]; module
    unfold tang
    rw [this, map_smul, smul_eq_mul, inner_smul_right]
    generalize (fderiv ℝ f (u : E)) _ = A
    field_simp
  simp_rw [hs]
  rw [integral_const_mul, h, mul_zero]

/-- The noise part of the generator with the directional drift, for noise directions `a j`. -/
noncomputable def dirGen {ι : Type*} [Fintype ι] (a : ι → E) (f : E → ℝ) (u : E) : ℝ :=
  ∑ j, (tang (a j) (tang (a j) f) u / 2 -
    ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 * ⟪u, a j⟫ * tang (a j) f u)

variable {ι : Type*} [Fintype ι]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The drift is a kick along `-(D-1)/2 Σ_w u`, with `Σ_w = ∑ a_j a_jᵀ`. -/
theorem dirGen_drift (a : ι → E) (f : E → ℝ) (u : E) :
    dirGen a f u = (∑ j, tang (a j) (tang (a j) f) u) / 2 +
      tang (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2) • ∑ j, ⟪u, a j⟫ • a j) f u := by
  have h : ∀ (c : ℝ) (b : E), tang (c • b) f u = c * tang b f u := by
    intro c b
    have : c • b - ⟪u, c • b⟫ • u = c • (b - ⟪u, b⟫ • u) := by rw [inner_smul_right]; module
    simp [tang, this]
  have hsum : tang (∑ j, ⟪u, a j⟫ • a j) f u = ∑ j, tang (⟪u, a j⟫ • a j) f u := by
    unfold tang
    rw [← _root_.map_sum, Finset.sum_sub_distrib, inner_sum, Finset.sum_smul]
  rw [h, hsum]
  simp only [dirGen, h, Finset.sum_sub_distrib, Finset.sum_div, Finset.mul_sum]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `prop:directional`: the corrected noise operator is symmetric under the uniform law, with the
Dirichlet form `½ ∑ ∫ V_j φ V_j ψ`. -/
theorem dirGen_dirichlet (μ : Measure E) [μ.IsAddHaarMeasure] (a : ι → E) {φ ψ : E → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 2 ψ) :
    ∫ u : Dir E, φ u * dirGen a ψ u ∂μ.toSphere =
      -(∑ j, ∫ u : Dir E, tang (a j) φ u * tang (a j) ψ u ∂μ.toSphere) / 2 := by
  have int : ∀ {g : E → ℝ}, Continuous g → Integrable (fun u : Dir E => g u) μ.toSphere :=
    fun hg => (hg.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have t1 : ∀ j, ContDiff ℝ 1 (tang (a j) ψ) := fun j => contDiff_tang (n := 1) _
    (by rw [one_add_one_eq_two]; exact hψ)
  have c2 : ∀ j, Continuous (tang (a j) (tang (a j) ψ)) := fun j =>
    (contDiff_tang (n := 0) _ (by simpa using t1 j)).continuous
  have cφ : ∀ j, Continuous (tang (a j) φ) := fun j =>
    (contDiff_tang (n := 0) _ (by simpa using hφ)).continuous
  have ci : ∀ j, Continuous fun u : E => ⟪u, a j⟫ := fun j => by fun_prop
  have one : ∀ j, ∫ u : Dir E, φ u * (tang (a j) (tang (a j) ψ) u / 2 -
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 * ⟪(u : E), a j⟫ * tang (a j) ψ u) ∂μ.toSphere =
      -(∫ u : Dir E, tang (a j) φ u * tang (a j) ψ u ∂μ.toSphere) / 2 := by
    intro j
    obtain ⟨G, hGe⟩ : ∃ G : E → ℝ, G = fun u => φ u * tang (a j) ψ u := ⟨_, rfl⟩
    have hG : ContDiff ℝ 1 G := hGe ▸ hφ.mul (t1 j)
    have hv : ∀ u, G u = φ u * tang (a j) ψ u := fun u => by rw [hGe]
    have h := integral_tang μ (a j) hG
    have hp : ∀ u : E, tang (a j) G u =
        φ u * tang (a j) (tang (a j) ψ) u + tang (a j) φ u * tang (a j) ψ u := by
      intro u
      have hd : fderiv ℝ G u = φ u • fderiv ℝ (tang (a j) ψ) u + tang (a j) ψ u • fderiv ℝ φ u := by
        rw [hGe]
        exact ((hφ.differentiable one_ne_zero u).hasFDerivAt.mul
          ((t1 j).differentiable one_ne_zero u).hasFDerivAt).fderiv
      have e1 : tang (a j) G u = φ u * tang (a j) (tang (a j) ψ) u +
          tang (a j) ψ u * tang (a j) φ u := by
        conv_lhs => rw [tang, hd]
        rfl
      rw [e1, mul_comm (tang (a j) ψ u)]
    have cG : Continuous (tang (a j) G) := (contDiff_tang (n := 0) _ (by simpa using hG)).continuous
    have i1 : Integrable (fun u : Dir E => tang (a j) G u -
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ⟪(u : E), a j⟫ * G u) μ.toSphere :=
      int (g := fun u => tang (a j) G u - ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ⟪u, a j⟫ * G u)
        (cG.sub ((continuous_const.mul (ci j)).mul hG.continuous))
    have i2 : Integrable (fun u : Dir E => tang (a j) φ u * tang (a j) ψ u) μ.toSphere :=
      int (g := fun u => tang (a j) φ u * tang (a j) ψ u) ((cφ j).mul (t1 j).continuous)
    have e : ∀ u : Dir E, φ u * (tang (a j) (tang (a j) ψ) u / 2 -
        ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 * ⟪(u : E), a j⟫ * tang (a j) ψ u) =
        (1 / 2) * (tang (a j) G u - ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ⟪(u : E), a j⟫ * G u) -
        (1 / 2) * (tang (a j) φ u * tang (a j) ψ u) := by
      intro u; rw [hp, hv]; ring
    simp_rw [e]
    rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, h]
    ring
  simp only [dirGen, Finset.mul_sum]
  rw [integral_finsetSum]
  · simp_rw [one]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  · intro j _
    exact int (g := fun u => φ u * (tang (a j) (tang (a j) ψ) u / 2 -
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 * ⟪u, a j⟫ * tang (a j) ψ u))
      (hφ.continuous.mul (((c2 j).div_const 2).sub
        ((continuous_const.mul (ci j)).mul (t1 j).continuous)))

/-- `prop:directional`: symmetry. -/
theorem dirGen_symm (μ : Measure E) [μ.IsAddHaarMeasure] (a : ι → E) {φ ψ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) :
    ∫ u : Dir E, φ u * dirGen a ψ u ∂μ.toSphere = ∫ u : Dir E, ψ u * dirGen a φ u ∂μ.toSphere := by
  rw [dirGen_dirichlet μ a (hφ.of_le (by norm_num)) hψ,
    dirGen_dirichlet μ a (hψ.of_le (by norm_num)) hφ]
  simp_rw [mul_comm]

/-- `prop:directional`: the uniform law on the sphere is invariant for every noise covariance. -/
theorem dirGen_invariant (μ : Measure E) [μ.IsAddHaarMeasure] (a : ι → E) {f : E → ℝ}
    (hf : ContDiff ℝ 2 f) : ∫ u : Dir E, dirGen a f u ∂μ.toSphere = 0 := by
  have h := dirGen_dirichlet μ a (φ := fun _ => 1) contDiff_const hf
  simpa [tang] using h

end RTS
