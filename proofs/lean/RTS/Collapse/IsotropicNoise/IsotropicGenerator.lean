import RTS.Collapse.LowRankNoise.RankKCollapse

/-!
# Isotropic noise and the restricted dynamics (paper: `prop:collapse`(ii), (iii))

When the covariance at `x` is `a I`, the noise part of the generator is `γ' a` times the Laplacian of the unit
sphere, for every shear. On the manifold `𝓜` this gives a `k`-dimensional ray tracer with the bending constant `c`
of the full space, and `e^{-c (k-1) L_data} dx ⊗ Unif` is annihilated by its generator. For a Gaussian target this
law is the target law dilated about its mean by `(c (k-1))^{-1/2}`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.AnisoIso

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse

section iso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Laplacian of the unit sphere, `∑_i V_i V_i g`. -/
noncomputable def lap (g : E → ℝ) (u : E) : ℝ :=
  ∑ i, tang (stdOrthonormalBasis ℝ E i) (tang (stdOrthonormalBasis ℝ E i) g) u

theorem cov_smul_id (r : ℝ) : cov (r • ContinuousLinearMap.id ℝ E) = r ^ 2 • ContinuousLinearMap.id ℝ E := by
  ext v
  refine ext_inner_left ℝ fun w => ?_
  change ⟪w, r • ContinuousLinearMap.adjoint (r • ContinuousLinearMap.id ℝ E) v⟫ = ⟪w, r ^ 2 • v⟫
  rw [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, real_inner_smul_right]
  change r * ⟪r • w, v⟫ = _
  rw [real_inner_smul_left]; ring

theorem sum_proj_basis (u : E) : ∑ i, ⟪u, stdOrthonormalBasis ℝ E i⟫ • proj u (stdOrthonormalBasis ℝ E i) = proj u u := by
  have e : ∑ i, ⟪u, stdOrthonormalBasis ℝ E i⟫ • stdOrthonormalBasis ℝ E i = u := by
    conv_rhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' u]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm]
  have h : projL u (∑ i, ⟪u, stdOrthonormalBasis ℝ E i⟫ • stdOrthonormalBasis ℝ E i) = projL u u := by rw [e]
  rw [_root_.map_sum] at h
  simpa only [map_smul, projL_apply] using h

theorem sum_norm_proj {u : E} (hu : ‖u‖ = 1) :
    ∑ i, ‖proj u (stdOrthonormalBasis ℝ E i)‖ ^ 2 = Module.finrank ℝ E - 1 := by
  have h := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right u
  simp only [norm_proj_sq hu, sum_sub_distrib, OrthonormalBasis.norm_eq_one, one_pow]
  have e : ∑ i, ⟪u, stdOrthonormalBasis ℝ E i⟫ ^ 2 = 1 := by
    rw [hu, one_pow] at h
    rw [← h]
    exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, real_inner_comm]
  rw [e]; simp

/-- The Laplacian of the sphere in terms of the derivatives in the ambient space. -/
theorem lap_eq {g : E → ℝ} (hg : ContDiff ℝ 2 g) {u : E} (hu : ‖u‖ = 1) : lap g u =
    ∑ i, fderiv ℝ (fderiv ℝ g) u (proj u (stdOrthonormalBasis ℝ E i)) (proj u (stdOrthonormalBasis ℝ E i)) -
      (Module.finrank ℝ E - 1) * fderiv ℝ g u u := by
  have h1 : ∑ i, ⟪u, stdOrthonormalBasis ℝ E i⟫ * fderiv ℝ g u (proj u (stdOrthonormalBasis ℝ E i)) = 0 := by
    have h2 : proj u u = 0 := by rw [proj, real_inner_self_eq_norm_sq, hu]; simp
    have h := congrArg (fderiv ℝ g u) (sum_proj_basis u)
    rw [_root_.map_sum, h2, map_zero] at h
    simpa only [map_smul, smul_eq_mul] using h
  simp only [lap, tang_tang hg _ hu, sum_sub_distrib, h1, ← sum_mul, sum_norm_proj hu, sub_zero]

/-- For the covariance `a I` the generator is the noise-free generator plus `γ' a` times the Laplacian of the
sphere, `γ' = c² τ² / 2`, whatever the shear. -/
theorem iso_gen (lam c τ : ℝ) (s : E → E) {K : E → E →L[ℝ] E} {z : Phase E} {a : ℝ}
    (hK : cov (K z.1) = a • ContinuousLinearMap.id ℝ E) {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) :
    gen lam c τ s K f (up z) = fderiv ℝ f (up z) ((z.2 : E), 0) + c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) +
      (c * τ) ^ 2 / 2 * a * lap (fun v => f (z.1, v)) (z.2 : E) := by
  have hu := norm_dir z.2
  have c1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have cg : ContDiff ℝ 2 fun v => f (z.1, v) := hf.comp (contDiff_const.prodMk contDiff_id)
  have h1 : (a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) (z.2 : E) = a • (z.2 : E) := rfl
  have h2 : LinearMap.trace ℝ E ((a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) = a * Module.finrank ℝ E := by
    have : ((a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) = a • LinearMap.id := rfl
    rw [this, map_smul, LinearMap.trace_id, smul_eq_mul]
  have h3 : proj (z.2 : E) (z.2 : E) = 0 := by rw [proj, real_inner_self_eq_norm_sq, hu]; simp
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = (c * τ) ^ 2 / 2 := ⟨_, rfl⟩
  rw [gen_eq, hK, ← hγ, genC]
  have e1 : ((up z).2, c • proj (up z).2 (s z.1) - γ • ((LinearMap.trace ℝ E
      ((a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) -
        ⟪(up z).2, (a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) (up z).2⟫) • (up z).2 +
        (2 * lam) • proj (up z).2 ((a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) (up z).2))) =
      ((z.2 : E), (0 : E)) + c • ((0 : E), proj (z.2 : E) (s z.1)) -
        (γ * a * (Module.finrank ℝ E - 1)) • ((0 : E), (z.2 : E)) := by
    refine Prod.ext (by simp [up]) ?_
    simp only [up]
    rw [h1, h2, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, proj_smul, h3]
    simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd]
    module
  have e2 : ∀ v, fderiv ℝ (fderiv ℝ f) (up z) (0, proj (up z).2 ((a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) v))
      (0, proj (up z).2 v) = a * fderiv ℝ (fderiv ℝ fun v => f (z.1, v)) (z.2 : E) (proj (z.2 : E) v)
        (proj (z.2 : E) v) := fun v => by
    have h4 : (a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) v = a • v := rfl
    have h5 : ((0 : E), a • proj (up z).2 v) = a • ((0 : E), proj (up z).2 v) := by simp
    rw [slice_second hf, h4, proj_smul, h5, map_smul]; rfl
  simp only [e2]
  rw [e1, ← mul_sum, lap_eq cg hu, slice_fderiv c1, map_sub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [up]
  ring

end iso

section collapse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {V : Submodule ℝ E}

/-- `prop:collapse`(ii): on `𝓜` the generator of the limit is
`u·∇_x + c P_u s_data·∇_u + γ' r² Δ_S` on the phase space of `V`, with `γ' = c² τ² / 2` and `C = r² P_V`. -/
theorem restricted_generator {sd : V → V} {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ} (hs : Continuous sd) (hn : Continuous sn)
    (h0 : sn x₀ = 0) (r c τ : ℝ) {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) (z : Phase V) :
    gen (1 / 2) c τ (score V sd sn) (fun _ => r • V.starProjection) f (up (emb V x₀ z)) =
      fderiv ℝ (f ∘ embE V x₀) (up z) ((z.2 : V), 0) +
        c * fderiv ℝ (f ∘ embE V x₀) (up z) (0, proj (z.2 : V) (sd z.1)) +
        (c * τ) ^ 2 / 2 * r ^ 2 * lap (fun v => (f ∘ embE V x₀) (z.1, v)) (z.2 : V) := by
  have sE : ContDiff ℝ 2 (embE V (x₀ : E)) :=
    (contDiff_const.add (V.subtypeL.contDiff.comp contDiff_fst)).prodMk (V.subtypeL.contDiff.comp contDiff_snd)
  rw [gen_emb hs hn h0 r c τ hf cf z]
  exact iso_gen (1 / 2) c τ sd (cov_smul_id r) ((c2_of_c3 hf).1.comp sE)

/-- `prop:collapse`(ii): the law `e^{-β L_data} dx ⊗ Unif` on the phase space of `V`, with `β = c (k - 1)`, is
annihilated by the generator on `𝓜`. For `c = 1 / (D - 1)` its density is `π_data^{(k-1)/(D-1)}`. -/
theorem restricted_invariant [Nontrivial V] {Ld : V → ℝ} (hL : ContDiff ℝ 1 Ld) {sd : V → V}
    (gd : ∀ x w, fderiv ℝ Ld x w = -⟪sd x, w⟫) {sn : Vᗮ → Vᗮ} (hn : Continuous sn) {x₀ : Vᗮ} (h0 : sn x₀ = 0)
    (r c τ : ℝ) {β : ℝ} (hβ : β = c * ((Module.finrank ℝ V - 1 : ℕ) : ℝ)) {f : E × E → ℝ} (hf : ContDiff ℝ 3 f)
    (cf : HasCompactSupport f) :
    ∫ z, gen (1 / 2) c τ (score V sd sn) (fun _ => r • V.starProjection) f (up (emb V x₀ z))
      ∂rho (fun x => β * Ld x) = 0 := by
  have sE : ContDiff ℝ 2 (embE V (x₀ : E)) :=
    (contDiff_const.add (V.subtypeL.contDiff.comp contDiff_fst)).prodMk (V.subtypeL.contDiff.comp contDiff_snd)
  simp only [gen_emb (continuous_score hL gd) hn h0 r c τ hf cf]
  rw [adjoint_formula (1 / 2) c τ hL gd continuous_const hβ ((c2_of_c3 hf).1.comp sE)
    (cf.comp_isClosedEmbedding (closed_embE x₀))]
  have : ∀ z : Phase V, defect (cov (r • ContinuousLinearMap.id ℝ V)) (z.2 : V) = 0 := fun z =>
    (defect_zero_iff _).mpr ⟨r ^ 2, cov_smul_id r⟩ z.2
  simp only [this, zero_mul, integral_zero, mul_zero]

/-- `prop:collapse`(iii): the kinetic temperature `D E (u·a)²` along a unit vector `a` of `V` is `D / k` when `u`
is uniform on the unit sphere of `V`. -/
theorem temperature [Nontrivial V] {a : V} (ha : ‖a‖ = 1) :
    Module.finrank ℝ E * ∫ u : Dir V, ⟪(u : V), a⟫ ^ 2 ∂unif V = Module.finrank ℝ E / Module.finrank ℝ V := by
  rw [SphereMoments.second, ha]; ring

end collapse

/-! ### Powers of a Gaussian density -/

section gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The probability law proportional to `e^{-L} dx ⊗ Unif`. -/
noncomputable def prob (L : E → ℝ) : Measure (Phase E) := (rho L Set.univ)⁻¹ • rho L

/-- Dilation of the position about `m`. -/
def dil (m : E) (r : ℝ) (z : Phase E) : Phase E := (m + r • (z.1 - m), z.2)

theorem measurable_dil (m : E) (r : ℝ) : Measurable (dil m r) := by
  unfold dil; fun_prop

theorem map_volume (m : E) {r : ℝ} (hr : 0 < r) :
    (volume : Measure E).map (fun x => m + r • (x - m)) = ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • volume := by
  have h1 : (volume : Measure E).map (fun x => x - m) = volume := (measurePreserving_sub_right volume m).map_eq
  have h3 : (volume : Measure E).map (fun x => m + x) = volume := (measurePreserving_add_left volume m).map_eq
  have e : (fun x : E => m + r • (x - m)) = (fun x => m + x) ∘ (fun x => r • x) ∘ fun x => x - m := rfl
  have ma : AEMeasurable (fun x : E => m + x) volume := (measurable_const_add m).aemeasurable
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) (by fun_prop), h1,
    Measure.map_addHaar_smul volume hr.ne', Measure.map_smul _ ma, h3]

/-- `L - L m` is homogeneous of degree two about `m`, as for a Gaussian density with mean `m`. -/
def Quadr (L : E → ℝ) (m : E) : Prop := ∀ (t : ℝ) (v : E), L (m + t • v) = L m + t ^ 2 * (L (m + v) - L m)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem quadr_gaussian (H : E →L[ℝ] E) (m : E) : Quadr (fun x => 1 / 2 * ⟪x - m, H (x - m)⟫) m := fun t v => by
  simp only [add_sub_cancel_left, sub_self, map_zero, inner_zero_left, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  ring

theorem lint_dil (m : E) {r : ℝ} (hr : 0 < r) {G : Phase E → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ z, G z ∂((volume : Measure E).prod (unif E)) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹|⁻¹ * ∫⁻ z, G (dil m r z) ∂((volume : Measure E).prod (unif E)) := by
  have q0 : 0 < |(r ^ Module.finrank ℝ E)⁻¹| := by positivity
  have h1 : ((volume : Measure E).prod (unif E)).map (dil m r) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • (volume : Measure E).prod (unif E) := by
    have h2 := Measure.map_prod_map (volume : Measure E) (unif E)
      (by fun_prop : Measurable fun x : E => m + r • (x - m)) measurable_id
    rw [map_volume m hr, Measure.map_id, Measure.prod_smul_left] at h2
    exact h2.symm
  have h3 : ∫⁻ z, G (dil m r z) ∂((volume : Measure E).prod (unif E)) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| * ∫⁻ z, G z ∂((volume : Measure E).prod (unif E)) := by
    rw [← lintegral_map mG (measurable_dil m r), h1, lintegral_smul_measure, smul_eq_mul]
  rw [h3, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr q0).le, inv_mul_cancel₀ q0.ne', ENNReal.ofReal_one, one_mul]

theorem weight_dil {L : E → ℝ} {m : E} (h : Quadr L m) {β r : ℝ} (hr : β * r ^ 2 = 1) (x : E) :
    exp (-(β * L (m + r • (x - m)))) = exp ((1 - β) * L m) * exp (-L x) := by
  have e1 : β * L (m + r • (x - m)) = L x - (1 - β) * L m := by
    have := h r (x - m)
    rw [add_sub_cancel] at this
    rw [this, mul_add, ← mul_assoc, hr]; ring
  rw [e1, ← exp_add]; congr 1; ring

theorem rho_dil {L : E → ℝ} (hL : Measurable L) {m : E} (h : Quadr L m) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ rho (fun x => β * L x) = C • (rho L).map (dil m (√β)⁻¹) := by
  have hr : 0 < (√β)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hβ)
  have hr2 : β * (√β)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hβ.le]; exact mul_inv_cancel₀ hβ.ne'
  obtain ⟨r, er⟩ : ∃ r, r = (√β)⁻¹ := ⟨_, rfl⟩
  rw [← er] at hr hr2 ⊢
  have q0 : 0 < |(r ^ Module.finrank ℝ E)⁻¹|⁻¹ := by positivity
  have md : Measurable (dil m r) := measurable_dil m r
  have mβ : Measurable fun x => β * L x := hL.const_mul β
  refine ⟨ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹|⁻¹ * ENNReal.ofReal (exp ((1 - β) * L m)),
    mul_ne_zero (ENNReal.ofReal_pos.mpr q0).ne' (ENNReal.ofReal_pos.mpr (exp_pos _)).ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ?_⟩
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  have m1 : Measurable fun z : Phase E => ENNReal.ofReal (exp (-(β * L z.1))) * f z := by fun_prop
  have m2 : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1)) * f (dil m r z) :=
    (by fun_prop : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1))).mul (mf.comp md)
  have e0 : ∫⁻ z, f (dil m r z) ∂rho L =
      ∫⁻ z : Phase E, ENNReal.ofReal (exp (-L z.1)) * f (dil m r z) ∂((volume : Measure E).prod (unif E)) :=
    lintegral_rho hL (mf.comp md)
  rw [lintegral_smul_measure, lintegral_map mf md, lintegral_rho mβ mf, e0, smul_eq_mul, lint_dil m hr m1, mul_assoc,
    ← lintegral_const_mul _ m2]
  congr 1
  refine lintegral_congr fun z => ?_
  have e : ENNReal.ofReal (exp (-(β * L (dil m r z).1))) =
      ENNReal.ofReal (exp ((1 - β) * L m)) * ENNReal.ofReal (exp (-L z.1)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← weight_dil h hr2 z.1]; rfl
  rw [e, mul_assoc]

/-- `prop:collapse`(iii): for a Gaussian density `e^{-L}` with mean `m`, the probability law with the density
`e^{-β L}` is the law `e^{-L}` dilated about `m` by `β^{-1/2}`. -/
theorem prob_dil {L : E → ℝ} (hL : Measurable L) {m : E} (h : Quadr L m) {β : ℝ} (hβ : 0 < β) :
    prob (fun x => β * L x) = (prob L).map (dil m (√β)⁻¹) := by
  obtain ⟨C, C0, C1, e⟩ := rho_dil hL h hβ
  have md : Measurable (dil m (√β)⁻¹) := measurable_dil m _
  rw [prob, prob, e, Measure.map_smul _ md.aemeasurable, smul_smul]
  congr 1
  rw [_root_.smul_apply, Measure.map_apply md MeasurableSet.univ, Set.preimage_univ, smul_eq_mul,
    ENNReal.mul_inv (Or.inl C0) (Or.inl C1), mul_right_comm, ENNReal.inv_mul_cancel C0 C1, one_mul]

/-- `prop:collapse`(iii): every linear function of the position has under `e^{-β L}` the variance that it has
under `e^{-L}`, times `1 / β`. For `β = (k - 1) / (D - 1)` the factor is `(D - 1) / (k - 1)`. -/
theorem variance_dil {L : E → ℝ} (hL : Measurable L) {m : E} (h : Quadr L m) {β : ℝ} (hβ : 0 < β)
    [IsProbabilityMeasure (prob L)] (a : E) :
    Var[fun z : Phase E => ⟪a, z.1⟫; prob fun x => β * L x] = β⁻¹ * Var[fun z : Phase E => ⟪a, z.1⟫; prob L] := by
  have md : Measurable (dil m (√β)⁻¹) := measurable_dil m _
  have mf : Measurable fun z : Phase E => ⟪a, z.1⟫ := by fun_prop
  rw [prob_dil hL h hβ, variance_map mf.aemeasurable md.aemeasurable]
  have e : (fun z : Phase E => ⟪a, z.1⟫) ∘ dil m (√β)⁻¹ = fun z => (⟪a, m⟫ - (√β)⁻¹ * ⟪a, m⟫) + (√β)⁻¹ * ⟪a, z.1⟫ := by
    funext z
    simp only [Function.comp_apply, dil, inner_add_right, real_inner_smul_right, inner_sub_right]
    ring
  rw [e, variance_const_add (mf.const_mul _).aestronglyMeasurable, variance_const_mul, inv_pow, Real.sq_sqrt hβ.le]

end gaussian

end RTS.AnisoIso
