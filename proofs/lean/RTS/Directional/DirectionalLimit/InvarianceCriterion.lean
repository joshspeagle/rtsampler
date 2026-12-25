import RTS.Directional.DirectionalLimit.StationaryWeakLimits
import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Directional.DirectionalLimit.DirectionalThermostat
import RTS.Directional.MiniBatchBias.TargetIntegrationByParts

/-!
# The adjoint of the noise and the invariance criterion (paper: `thm:aniso`)

With `C = K Kᵀ`, the generator `𝓛` of the limit satisfies
`∫ 𝓛 f dρ = γ' (D - 2 λ) ∫ (D uᵀ C(x) u - tr C(x)) f dρ` for `ρ = e^{-β L} dx ⊗ Unif` and `β = c (D - 1)`.
So `ρ` is annihilated by `𝓛` exactly when `C(x)` is a multiple of the identity at every `x`, unless
`D = 2 λ`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoInvariance

open Sampler AnisoKick AnisoGenerator AnisoStationary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Derivatives -/

theorem inner_proj_self {u : E} (hu : ‖u‖ = 1) (a : E) : ⟪proj u a, a⟫ = ‖proj u a‖ ^ 2 := by
  rw [norm_proj_sq hu, proj, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring

/-- The square of a tangent derivative on the unit sphere. -/
theorem tang_tang {g : E → ℝ} (hg : ContDiff ℝ 2 g) (a : E) {u : E} (hu : ‖u‖ = 1) :
    tang a (tang a g) u = fderiv ℝ (fderiv ℝ g) u (proj u a) (proj u a) - ‖proj u a‖ ^ 2 * fderiv ℝ g u u -
      ⟪u, a⟫ * fderiv ℝ g u (proj u a) := by
  have h1 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) u) u :=
    (((c1_of_c2 hg).differentiable one_ne_zero) u).hasFDerivAt
  have h2 : HasFDerivAt (fun v : E => ⟪v, a⟫) (innerSL ℝ a) u := by
    have := (innerSL ℝ a).hasFDerivAt (x := u)
    simpa [real_inner_comm] using this
  have h3 : HasFDerivAt (fun v : E => a - ⟪v, a⟫ • v)
      (-(⟪u, a⟫ • ContinuousLinearMap.id ℝ E + (innerSL ℝ a).smulRight u)) u :=
    (h2.smul (hasFDerivAt_id u)).const_sub a
  have h4 := h1.clm_apply h3
  have e : tang a (tang a g) u = fderiv ℝ g u (-(⟪u, a⟫ • proj u a + ⟪a, proj u a⟫ • u)) +
      fderiv ℝ (fderiv ℝ g) u (proj u a) (proj u a) := by
    have h5 : fderiv ℝ (tang a g) u = _ := h4.fderiv
    change fderiv ℝ (tang a g) u (proj u a) = _
    rw [h5]; rfl
  rw [e, real_inner_comm (proj u a) a, inner_proj_self hu, map_neg, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem slice_fderiv {f : E × E → ℝ} (hf : ContDiff ℝ 1 f) (x u v : E) :
    fderiv ℝ (fun v => f (x, v)) u v = fderiv ℝ f (x, u) (0, v) := by
  have h := ((hf.differentiable one_ne_zero) (x, u)).hasFDerivAt.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) x u)
  have e : fderiv ℝ (fun v => f (x, v)) u = _ := h.fderiv
  rw [e]; rfl

theorem slice_second {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) (x u v w : E) :
    fderiv ℝ (fderiv ℝ fun v => f (x, v)) u v w = fderiv ℝ (fderiv ℝ f) (x, u) (0, v) (0, w) := by
  have c1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have cg : ContDiff ℝ 2 fun v => f (x, v) := hf.comp (contDiff_const.prodMk contDiff_id)
  have h1 : HasFDerivAt (fun v' => fderiv ℝ f (x, v') (0, w))
      ((fderiv ℝ (fderiv ℝ f) (x, u)).flip (0, w) ∘L ContinuousLinearMap.inr ℝ E E) u := by
    have a := ((c1_of_c2 hf).differentiable one_ne_zero (x, u)).hasFDerivAt.clm_apply
      (hasFDerivAt_const ((0 : E), w) (x, u))
    have b := a.comp u (hasFDerivAt_prodMk_right (𝕜 := ℝ) x u)
    refine b.congr_fderiv ?_
    ext t; simp
  have h2 : HasFDerivAt (fun v' => fderiv ℝ (fun v => f (x, v)) v' w)
      ((fderiv ℝ (fderiv ℝ fun v => f (x, v)) u).flip w) u := by
    have a := ((c1_of_c2 cg).differentiable one_ne_zero u).hasFDerivAt.clm_apply (hasFDerivAt_const w u)
    refine a.congr_fderiv ?_
    ext t; simp
  have e : (fun v' => fderiv ℝ (fun v => f (x, v)) v' w) = fun v' => fderiv ℝ f (x, v') (0, w) :=
    funext fun v' => slice_fderiv c1 x v' w
  rw [e] at h2
  have := congrArg (fun L : E →L[ℝ] ℝ => L v) (h2.unique h1)
  simpa using this

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-! ### Integration by parts on the sphere -/

theorem int_unif {g : E → ℝ} (hg : Continuous g) : Integrable (fun u : Dir E => g u) (unif E) :=
  SphereMoments.integrable_dir (hg.comp continuous_subtype_val)

/-- `∫ V_a g = (D - 1) ∫ (u·a) g` under the uniform law. -/
theorem ibp (a : E) {g : E → ℝ} (hg : ContDiff ℝ 1 g) : ∫ u : Dir E, tang a g u ∂unif E =
    ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ∫ u : Dir E, ⟪(u : E), a⟫ * g u ∂unif E := by
  have h := integral_tang (volume : Measure E) a hg
  have c1 : Continuous (tang a g) := (contDiff_tang (n := 0) a (by simpa using hg)).continuous
  have c2 : Continuous fun u : E => ⟪u, a⟫ * g u := by
    have := hg.continuous
    fun_prop
  have h' : ∫ u : Dir E, (tang a g u - ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (⟪(u : E), a⟫ * g u)) ∂unif E = 0 := by
    rw [unif, integral_smul_measure]
    simp only [← mul_assoc]
    rw [h, smul_zero]
  rw [integral_sub (int_unif c1) ((int_unif c2).const_mul _), integral_const_mul] at h'
  linarith

/-- The first-order moment of a tangent derivative: `∫ (u·a) V_a g = ∫ (D (u·a)² - |a|²) g`. -/
theorem ibp_one (a : E) {g : E → ℝ} (hg : ContDiff ℝ 1 g) : ∫ u : Dir E, ⟪(u : E), a⟫ * tang a g u ∂unif E =
    ∫ u : Dir E, (Module.finrank ℝ E * ⟪(u : E), a⟫ ^ 2 - ‖a‖ ^ 2) * g u ∂unif E := by
  have cg := hg.continuous
  have ct : Continuous (tang a g) := (contDiff_tang (n := 0) a (by simpa using hg)).continuous
  have hG : ContDiff ℝ 1 fun u : E => ⟪u, a⟫ * g u := (contDiff_id.inner ℝ contDiff_const).mul hg
  have h := ibp a hG
  have e : ∀ u : Dir E, tang a (fun u : E => ⟪u, a⟫ * g u) u =
      (‖a‖ ^ 2 - ⟪(u : E), a⟫ ^ 2) * g u + ⟪(u : E), a⟫ * tang a g u := fun u => by
    have h2 : HasFDerivAt (fun v : E => ⟪v, a⟫) (innerSL ℝ a) (u : E) := by
      have := (innerSL ℝ a).hasFDerivAt (x := (u : E))
      simpa [real_inner_comm] using this
    have h3 := h2.mul ((hg.differentiable one_ne_zero) (u : E)).hasFDerivAt
    have h4 : fderiv ℝ (fun u : E => ⟪u, a⟫ * g u) (u : E) = _ := h3.fderiv
    change fderiv ℝ (fun u : E => ⟪u, a⟫ * g u) (u : E) (proj (u : E) a) = _
    rw [h4]
    change ⟪(u : E), a⟫ * fderiv ℝ g (u : E) (proj (u : E) a) + g u * ⟪a, proj (u : E) a⟫ = _
    rw [real_inner_comm (proj (u : E) a) a, inner_proj_self (norm_dir u), norm_proj_sq (norm_dir u)]
    have : tang a g (u : E) = fderiv ℝ g (u : E) (proj (u : E) a) := rfl
    rw [this]; ring
  simp only [e] at h
  have i1 : Integrable (fun u : Dir E => (‖a‖ ^ 2 - ⟪(u : E), a⟫ ^ 2) * g u) (unif E) :=
    int_unif (g := fun u => (‖a‖ ^ 2 - ⟪u, a⟫ ^ 2) * g u) (by fun_prop)
  have i2 : Integrable (fun u : Dir E => ⟪(u : E), a⟫ * tang a g u) (unif E) :=
    int_unif (g := fun u => ⟪u, a⟫ * tang a g u) (by fun_prop)
  have i3 : Integrable (fun u : Dir E => ⟪(u : E), a⟫ * (⟪(u : E), a⟫ * g u)) (unif E) :=
    int_unif (g := fun u => ⟪u, a⟫ * (⟪u, a⟫ * g u)) (by fun_prop)
  rw [integral_add i1 i2] at h
  have hD : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = Module.finrank ℝ E - 1 := by
    rw [Nat.cast_sub Module.finrank_pos]; norm_num
  have : ∫ u : Dir E, ⟪(u : E), a⟫ * tang a g u ∂unif E =
      (Module.finrank ℝ E - 1 : ℝ) * ∫ u : Dir E, ⟪(u : E), a⟫ * (⟪(u : E), a⟫ * g u) ∂unif E -
        ∫ u : Dir E, (‖a‖ ^ 2 - ⟪(u : E), a⟫ ^ 2) * g u ∂unif E := by rw [← hD]; linarith
  rw [this, ← integral_const_mul, ← integral_sub (i3.const_mul _) i1]
  exact integral_congr_ae (.of_forall fun u => by ring)

/-- The noise along one direction `a`, integrated over the sphere. -/
theorem noise_dir (lam : ℝ) (a : E) {g : E → ℝ} (hg : ContDiff ℝ 2 g) :
    ∫ u : Dir E, (2 * fderiv ℝ g (u : E) (quad lam (u : E) a) +
      fderiv ℝ (fderiv ℝ g) (u : E) (proj (u : E) a) (proj (u : E) a)) ∂unif E =
      (Module.finrank ℝ E - 2 * lam) *
        ∫ u : Dir E, (Module.finrank ℝ E * ⟪(u : E), a⟫ ^ 2 - ‖a‖ ^ 2) * g u ∂unif E := by
  have h1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have t1 : ContDiff ℝ 1 (tang a g) := contDiff_tang (n := 1) a (by rw [one_add_one_eq_two]; exact hg)
  have ct := t1.continuous
  have c2 : Continuous (tang a (tang a g)) := (contDiff_tang (n := 0) a (by simpa using t1)).continuous
  have e : ∀ u : Dir E, 2 * fderiv ℝ g (u : E) (quad lam (u : E) a) +
      fderiv ℝ (fderiv ℝ g) (u : E) (proj (u : E) a) (proj (u : E) a) =
      tang a (tang a g) u + (1 - 2 * lam) * (⟪(u : E), a⟫ * tang a g u) := fun u => by
    rw [tang_tang hg a (norm_dir u), quad, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have : tang a g (u : E) = fderiv ℝ g (u : E) (proj (u : E) a) := rfl
    rw [this]; ring
  simp only [e]
  have i1 : Integrable (fun u : Dir E => tang a (tang a g) u) (unif E) := int_unif c2
  have i2 : Integrable (fun u : Dir E => ⟪(u : E), a⟫ * tang a g u) (unif E) :=
    int_unif (g := fun u => ⟪u, a⟫ * tang a g u) (by fun_prop)
  rw [integral_add i1 (i2.const_mul _), integral_const_mul, ibp a t1, ibp_one a h1]
  have hD : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = Module.finrank ℝ E - 1 := by
    rw [Nat.cast_sub Module.finrank_pos]; norm_num
  rw [hD]; ring

/-! ### The covariance -/

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- `C = K Kᵀ`. -/
noncomputable def cov (K : E →L[ℝ] E) : E →L[ℝ] E := K ∘L ContinuousLinearMap.adjoint K

/-- `D uᵀ C u - tr C`. -/
noncomputable def defect (C : E →L[ℝ] E) (u : E) : ℝ :=
  Module.finrank ℝ E * ⟪u, C u⟫ - LinearMap.trace ℝ E (C : E →ₗ[ℝ] E)

theorem sum_inner_sq (K : E →L[ℝ] E) (u : E) : ∑ j, ⟪u, K (stdOrthonormalBasis ℝ E j)⟫ ^ 2 = ⟪u, cov K u⟫ := by
  have h := (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_right (ContinuousLinearMap.adjoint K u)
  have e : ⟪u, cov K u⟫ = ‖ContinuousLinearMap.adjoint K u‖ ^ 2 := by
    rw [cov, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rw [e, ← h]
  refine sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, Real.norm_eq_abs, sq_abs, real_inner_comm]

theorem sum_norm_sq (K : E →L[ℝ] E) :
    ∑ j, ‖K (stdOrthonormalBasis ℝ E j)‖ ^ 2 = LinearMap.trace ℝ E (cov K : E →ₗ[ℝ] E) := by
  have h1 : (cov K : E →ₗ[ℝ] E) = (K : E →ₗ[ℝ] E) * (ContinuousLinearMap.adjoint K : E →ₗ[ℝ] E) := rfl
  rw [h1, LinearMap.trace_mul_comm, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  refine sum_congr rfl fun j _ => ?_
  change _ = ⟪stdOrthonormalBasis ℝ E j, ContinuousLinearMap.adjoint K (K (stdOrthonormalBasis ℝ E j))⟫
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem defect_cov (K : E →L[ℝ] E) (u : E) : defect (cov K) u =
    ∑ j, (Module.finrank ℝ E * ⟪u, K (stdOrthonormalBasis ℝ E j)⟫ ^ 2 - ‖K (stdOrthonormalBasis ℝ E j)‖ ^ 2) := by
  rw [sum_sub_distrib, ← mul_sum, sum_inner_sq, sum_norm_sq]; rfl

/-! ### The three parts of the generator -/

/-- The noise part of `genF`. -/
noncomputable def noise (lam c τ : ℝ) (K : E →L[ℝ] E) (f : E × E → ℝ) (z : E × E) : ℝ :=
  (c * τ) ^ 2 / 2 * ∑ j, (2 * fderiv ℝ f z (0, quad lam z.2 (K (stdOrthonormalBasis ℝ E j))) +
    fderiv ℝ (fderiv ℝ f) z (0, proj z.2 (K (stdOrthonormalBasis ℝ E j)))
      (0, proj z.2 (K (stdOrthonormalBasis ℝ E j))))

theorem genF_split (lam c τ : ℝ) (S : E) (K : E →L[ℝ] E) (f : E × E → ℝ) (z : E × E) :
    genF lam c τ S K f z = fderiv ℝ f z (z.2, 0) + c * fderiv ℝ f z (0, proj z.2 S) + noise lam c τ K f z := by
  have e : ((z.2, c • proj z.2 S + (c * τ) ^ 2 • ∑ j, quad lam z.2 (K (stdOrthonormalBasis ℝ E j))) : E × E) =
      (z.2, 0) + c • ((0 : E), proj z.2 S) +
        (c * τ) ^ 2 • ∑ j, ((0 : E), quad lam z.2 (K (stdOrthonormalBasis ℝ E j))) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum]
  rw [genF, e, map_add, map_add, map_smul, map_smul, _root_.map_sum, smul_eq_mul, smul_eq_mul, noise,
    sum_add_distrib, ← mul_sum]
  ring

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- The noise part, integrated over the sphere at a fixed position. -/
theorem integral_noise (lam c τ : ℝ) (K : E →L[ℝ] E) {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) (x : E) :
    ∫ u : Dir E, noise lam c τ K f (x, (u : E)) ∂unif E = (c * τ) ^ 2 / 2 * (Module.finrank ℝ E - 2 * lam) *
      ∫ u : Dir E, defect (cov K) (u : E) * f (x, (u : E)) ∂unif E := by
  have cg : ContDiff ℝ 2 fun v => f (x, v) := hf.comp (contDiff_const.prodMk contDiff_id)
  have c1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have k1 : Continuous (fderiv ℝ f) := (c1_of_c2 hf).continuous
  have k2 : Continuous (fderiv ℝ (fderiv ℝ f)) := (c1_of_c2 hf).continuous_fderiv one_ne_zero
  have cx : Continuous fun u : E => (x, u) := by fun_prop
  have p : ∀ a : E, Continuous fun u : E => proj u a := fun a => by unfold proj; fun_prop
  have q : ∀ a : E, Continuous fun u : E => quad lam u a := fun a => by
    have := p a
    unfold quad; fun_prop
  have i1 : ∀ a : E, Integrable (fun u : Dir E => 2 * fderiv ℝ f (x, (u : E)) (0, quad lam (u : E) a) +
      fderiv ℝ (fderiv ℝ f) (x, (u : E)) (0, proj (u : E) a) (0, proj (u : E) a)) (unif E) := fun a => by
    have a1 : Continuous fun u : E => fderiv ℝ f (x, u) (0, quad lam u a) :=
      (k1.comp cx).clm_apply (continuous_const.prodMk (q a))
    have a2 : Continuous fun u : E => fderiv ℝ (fderiv ℝ f) (x, u) (0, proj u a) (0, proj u a) :=
      ((k2.comp cx).clm_apply (continuous_const.prodMk (p a))).clm_apply (continuous_const.prodMk (p a))
    exact int_unif ((continuous_const.mul a1).add a2)
  have i2 : ∀ a : E, Integrable (fun u : Dir E =>
      (Module.finrank ℝ E * ⟪(u : E), a⟫ ^ 2 - ‖a‖ ^ 2) * f (x, (u : E))) (unif E) := fun a => by
    have := cg.continuous
    exact int_unif (g := fun u => (Module.finrank ℝ E * ⟪u, a⟫ ^ 2 - ‖a‖ ^ 2) * f (x, u)) (by fun_prop)
  simp only [noise, defect_cov, sum_mul]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => i1 _, integral_finsetSum _ fun j _ => i2 _, mul_assoc]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have h := noise_dir lam (K (stdOrthonormalBasis ℝ E j)) cg
  rw [← h]
  refine integral_congr_ae (.of_forall fun u => ?_)
  beta_reduce
  rw [slice_fderiv c1, slice_second hf]

/-- The turning part, integrated over the sphere at a fixed position. -/
theorem integral_turn (S : E) {f : E × E → ℝ} (hf : ContDiff ℝ 1 f) (x : E) :
    ∫ u : Dir E, fderiv ℝ f (x, (u : E)) (0, proj (u : E) S) ∂unif E =
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ∫ u : Dir E, ⟪(u : E), S⟫ * f (x, (u : E)) ∂unif E := by
  have cg : ContDiff ℝ 1 fun v => f (x, v) := hf.comp (contDiff_const.prodMk contDiff_id)
  rw [← ibp S cg]
  refine integral_congr_ae (.of_forall fun u => ?_)
  exact (slice_fderiv hf x u _).symm

/-! ### Integrals against `e^{-L} dx ⊗ Unif` -/

omit [Nontrivial E] in
theorem integral_rho {L : E → ℝ} (hL : Measurable L) (F : Phase E → ℝ) :
    ∫ z, F z ∂rho L = ∫ z, exp (-L z.1) * F z ∂((volume : Measure E).prod (unif E)) := by
  have h : Measurable fun x => ENNReal.ofReal (exp (-L x)) := by fun_prop
  have h' : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1)) := h.comp measurable_fst
  rw [rho, prod_withDensity_left h, integral_withDensity_eq_integral_toReal_smul h'
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem closed_up : IsClosedEmbedding (up : Phase E → E × E) :=
  IsClosedEmbedding.id.prodMap Metric.isClosed_sphere.isClosedEmbedding_subtypeVal

/-- A continuous function that vanishes outside the support of a compactly supported `g` is integrable. -/
theorem integrable_cpt {F : Phase E → ℝ} (cF : Continuous F) {g : E × E → ℝ} (cg : HasCompactSupport g)
    (hF : ∀ z, up z ∉ tsupport g → F z = 0) : Integrable F ((volume : Measure E).prod (unif E)) :=
  cF.integrable_of_hasCompactSupport (HasCompactSupport.intro (closed_up.isCompact_preimage cg.isCompact)
    fun z hz => hF z hz)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem continuous_score {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E} (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) :
    Continuous s := by
  have e : s = fun x => ∑ j, (-(fderiv ℝ L x (stdOrthonormalBasis ℝ E j))) • stdOrthonormalBasis ℝ E j := by
    funext x
    conv_lhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' (s x)]
    refine sum_congr rfl fun j _ => ?_
    rw [gr, neg_neg, real_inner_comm]
  rw [e]
  have := hL.continuous_fderiv one_ne_zero
  fun_prop

/-- The transport part preserves `e^{-β L} dx ⊗ Unif` when `β = c (D - 1)`. -/
theorem integral_transport (c : ℝ) {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E}
    (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {f : E × E → ℝ} (hf : ContDiff ℝ 1 f) (cf : HasCompactSupport f)
    {β : ℝ} (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) :
    Integrable (fun z : Phase E => exp (-(β * L z.1)) * (fderiv ℝ f (up z) ((z.2 : E), 0) +
      c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)))) ((volume : Measure E).prod (unif E)) ∧
    ∫ z : Phase E, exp (-(β * L z.1)) * (fderiv ℝ f (up z) ((z.2 : E), 0) +
      c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1))) ∂((volume : Measure E).prod (unif E)) = 0 := by
  have hs := continuous_score hL gr
  have cL := hL.continuous
  have c0 := hf.continuous
  have k1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv one_ne_zero
  have cu : Continuous (up : Phase E → E × E) := continuous_up
  have cw : Continuous fun z : Phase E => exp (-(β * L z.1)) := by fun_prop
  have ci : Continuous fun z : Phase E => ⟪s z.1, (z.2 : E)⟫ := by fun_prop
  have cp : Continuous fun z : Phase E => proj (z.2 : E) (s z.1) := by unfold proj; fun_prop
  have d1 : Continuous fun z : Phase E => fderiv ℝ f (up z) ((z.2 : E), 0) :=
    (k1.comp cu).clm_apply (by fun_prop)
  have d2 : Continuous fun z : Phase E => fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) :=
    (k1.comp cu).clm_apply (continuous_const.prodMk cp)
  have cfu : Continuous fun z : Phase E => f (up z) := c0.comp cu
  have z0 : ∀ z : Phase E, up z ∉ tsupport f → f (up z) = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have z1 : ∀ z : Phase E, up z ∉ tsupport f → fderiv ℝ f (up z) = 0 := fun z hz => fderiv_of_notMem_tsupport ℝ hz
  -- the two parts
  have i1 : Integrable (fun z : Phase E => exp (-(β * L z.1)) * (fderiv ℝ f (up z) ((z.2 : E), 0) +
      β * ⟪s z.1, (z.2 : E)⟫ * f (up z))) ((volume : Measure E).prod (unif E)) :=
    integrable_cpt (cw.mul (d1.add ((continuous_const.mul ci).mul cfu))) cf fun z hz => by
      rw [z0 z hz, z1 z hz]; simp
  have i2 : Integrable (fun z : Phase E => exp (-(β * L z.1)) * (c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) -
      β * ⟪s z.1, (z.2 : E)⟫ * f (up z))) ((volume : Measure E).prod (unif E)) :=
    integrable_cpt (cw.mul ((continuous_const.mul d2).sub ((continuous_const.mul ci).mul cfu))) cf fun z hz => by
      rw [z0 z hz, z1 z hz]; simp
  have j1 : ∫ z : Phase E, exp (-(β * L z.1)) * (fderiv ℝ f (up z) ((z.2 : E), 0) +
      β * ⟪s z.1, (z.2 : E)⟫ * f (up z)) ∂((volume : Measure E).prod (unif E)) = 0 := by
    rw [integral_prod_symm _ i1]
    refine integral_eq_zero_of_ae (.of_forall fun u => ?_)
    -- the derivative of `e^{-β L} f(·, u)` along `u`
    have hg : ContDiff ℝ 1 fun x : E => exp (-(β * L x)) * f (x, (u : E)) :=
      ((contDiff_const.mul hL).neg.exp).mul (hf.comp (contDiff_id.prodMk contDiff_const))
    have cg : HasCompactSupport fun x : E => exp (-(β * L x)) * f (x, (u : E)) := by
      refine HasCompactSupport.intro (cf.isCompact.image continuous_fst) fun x hx => ?_
      have : (x, (u : E)) ∉ tsupport f := fun h => hx ⟨_, h, rfl⟩
      beta_reduce
      rw [image_eq_zero_of_notMem_tsupport this, mul_zero]
    have e : ∀ x : E, fderiv ℝ (fun x : E => exp (-(β * L x)) * f (x, (u : E))) x u =
        exp (-(β * L x)) * (fderiv ℝ f (up (x, u)) ((u : E), 0) + β * ⟪s x, (u : E)⟫ * f (up (x, u))) := fun x => by
      have a1 : HasFDerivAt (fun x : E => exp (-(β * L x))) (exp (-(β * L x)) • -(β • fderiv ℝ L x)) x :=
        (((hL.differentiable one_ne_zero) x).hasFDerivAt.const_mul β).neg.exp
      have a2 := ((hf.differentiable one_ne_zero) (x, (u : E))).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (u : E))
      have a3 := a1.mul a2
      have a4 : fderiv ℝ (fun x : E => exp (-(β * L x)) * f (x, (u : E))) x = _ := a3.fderiv
      rw [a4]
      change exp (-(β * L x)) * fderiv ℝ f (x, (u : E)) ((u : E), 0) +
        f (x, (u : E)) * (exp (-(β * L x)) * -(β * fderiv ℝ L x u)) = _
      rw [gr, up]; ring
    have h0 := TargetLaw.base_space.ibp _ hg (by simp) (u : E) (hg.continuous.integrable_of_hasCompactSupport cg)
      ((hg.continuous_fderiv one_ne_zero |>.clm_apply continuous_const).integrable_of_hasCompactSupport
        (cg.fderiv_apply ℝ (u : E)))
    simp only [e] at h0
    exact h0
  have j2 : ∫ z : Phase E, exp (-(β * L z.1)) * (c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) -
      β * ⟪s z.1, (z.2 : E)⟫ * f (up z)) ∂((volume : Measure E).prod (unif E)) = 0 := by
    rw [integral_prod _ i2]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    dsimp only [Pi.zero_apply]
    rw [integral_const_mul]
    have h := integral_turn (s x) hf x
    have b1 : Integrable (fun u : Dir E => fderiv ℝ f (x, (u : E)) (0, proj (u : E) (s x))) (unif E) := by
      have : Continuous fun u : E => proj u (s x) := by unfold proj; fun_prop
      exact int_unif (g := fun u => fderiv ℝ f (x, u) (0, proj u (s x)))
        ((k1.comp (by fun_prop)).clm_apply (continuous_const.prodMk this))
    have b2 : Integrable (fun u : Dir E => ⟪(u : E), s x⟫ * f (x, (u : E))) (unif E) :=
      int_unif (g := fun u => ⟪u, s x⟫ * f (x, u)) (by fun_prop)
    have e : ∀ u : Dir E, c * fderiv ℝ f (up (x, u)) (0, proj (u : E) (s x)) - β * ⟪s x, (u : E)⟫ * f (up (x, u)) =
        c * fderiv ℝ f (x, (u : E)) (0, proj (u : E) (s x)) - β * (⟪(u : E), s x⟫ * f (x, (u : E))) := fun u => by
      rw [real_inner_comm (u : E) (s x), up]; ring
    simp only [e]
    rw [integral_sub (b1.const_mul c) (b2.const_mul β), integral_const_mul, integral_const_mul, h, hβ]
    ring
  have e : (fun z : Phase E => exp (-(β * L z.1)) * (fderiv ℝ f (up z) ((z.2 : E), 0) +
      c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)))) = fun z : Phase E =>
      exp (-(β * L z.1)) * (fderiv ℝ f (up z) ((z.2 : E), 0) + β * ⟪s z.1, (z.2 : E)⟫ * f (up z)) +
      exp (-(β * L z.1)) * (c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) -
        β * ⟪s z.1, (z.2 : E)⟫ * f (up z)) := by funext z; ring
  rw [e]
  exact ⟨i1.add i2, by rw [integral_add i1 i2, j1, j2, add_zero]⟩

/-! ### The adjoint formula and the criterion -/

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem continuous_defect {K : E → E →L[ℝ] E} (hK : Continuous K) :
    Continuous fun z : E × E => defect (cov (K z.1)) z.2 := by
  have k : ∀ j, Continuous fun z : E × E => K z.1 (stdOrthonormalBasis ℝ E j) := fun j =>
    (hK.comp continuous_fst).clm_apply continuous_const
  simp only [defect_cov]
  exact continuous_finsetSum _ fun j _ => by
    have := k j
    fun_prop

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem noise_eq (lam c τ : ℝ) (s : E → E) (K : E → E →L[ℝ] E) (f : E × E → ℝ) (z : E × E) :
    noise lam c τ (K z.1) f z =
      gen lam c τ s K f z - (fderiv ℝ f z (z.2, 0) + c * fderiv ℝ f z (0, proj z.2 (s z.1))) := by
  rw [gen, genF_split]; ring

/-- `thm:aniso`, the adjoint formula `𝓛* 1 = γ' (D - 2 λ) (D uᵀ C u - tr C)` in weak form. Here
`γ' = c² τ² / 2`, `C = K Kᵀ`, and the law is `e^{-β L} dx ⊗ Unif` with `β = c (D - 1)`. -/
theorem adjoint_formula (lam c τ : ℝ) {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E}
    (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {K : E → E →L[ℝ] E} (hK : Continuous K) {β : ℝ}
    (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {f : E × E → ℝ} (hf : ContDiff ℝ 2 f)
    (cf : HasCompactSupport f) :
    ∫ z, gen lam c τ s K f (up z) ∂rho (fun x => β * L x) =
      (c * τ) ^ 2 / 2 * (Module.finrank ℝ E - 2 * lam) *
        ∫ z, defect (cov (K z.1)) (z.2 : E) * f (up z) ∂rho (fun x => β * L x) := by
  have hs := continuous_score hL gr
  have cL := hL.continuous
  have mL : Measurable fun x => β * L x := (continuous_const.mul cL).measurable
  have c1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have k1 : Continuous (fderiv ℝ f) := (c1_of_c2 hf).continuous
  have cu : Continuous (up : Phase E → E × E) := continuous_up
  have cw : Continuous fun z : Phase E => exp (-(β * L z.1)) := by fun_prop
  have cg := (continuous_gen lam c τ hs hK hf).comp cu
  have cfu : Continuous fun z : Phase E => f (up z) := hf.continuous.comp cu
  have cd : Continuous fun z : Phase E => defect (cov (K z.1)) (z.2 : E) := (continuous_defect hK).comp cu
  obtain ⟨t1, t2⟩ := integral_transport c hL gr c1 cf hβ
  have i1 : Integrable (fun z : Phase E => exp (-(β * L z.1)) * gen lam c τ s K f (up z))
      ((volume : Measure E).prod (unif E)) :=
    integrable_cpt (cw.mul cg) cf fun z hz => by rw [gen_zero lam c τ s K hz, mul_zero]
  have i2 : Integrable (fun z : Phase E => exp (-(β * L z.1)) * (defect (cov (K z.1)) (z.2 : E) * f (up z)))
      ((volume : Measure E).prod (unif E)) :=
    integrable_cpt (cw.mul (cd.mul cfu)) cf fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
  have i3 : Integrable (fun z : Phase E => exp (-(β * L z.1)) * noise lam c τ (K z.1) f (up z))
      ((volume : Measure E).prod (unif E)) := by
    refine (i1.sub t1).congr (.of_forall fun z => ?_)
    have := noise_eq lam c τ s K f (up z)
    change _ = exp (-(β * L z.1)) * noise lam c τ (K (up z).1) f (up z)
    rw [this, mul_sub]; rfl
  rw [integral_rho mL, integral_rho mL]
  have e : ∀ z : Phase E, exp (-(β * L z.1)) * gen lam c τ s K f (up z) =
      exp (-(β * L z.1)) * (fderiv ℝ f (up z) ((z.2 : E), 0) +
        c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1))) +
      exp (-(β * L z.1)) * noise lam c τ (K z.1) f (up z) := fun z => by
    have := noise_eq lam c τ s K f (up z)
    change noise lam c τ (K z.1) f (up z) = _ at this
    rw [this, ← mul_add]; congr 1; simp only [up]; ring
  simp only [e]
  rw [integral_add t1 i3, t2, zero_add, integral_prod _ i3, integral_prod _ i2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [integral_const_mul, integral_const_mul]
  have := integral_noise lam c τ (K x) hf x
  simp only [up]
  rw [this]; ring

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem cov_symm (K : E →L[ℝ] E) : (cov K : E →ₗ[ℝ] E).IsSymmetric := fun v w => by
  change ⟪K (ContinuousLinearMap.adjoint K v), w⟫ = ⟪v, K (ContinuousLinearMap.adjoint K w)⟫
  exact (ContinuousLinearMap.adjoint_inner_right K _ _).symm.trans (ContinuousLinearMap.adjoint_inner_left K _ _)

omit [MeasurableSpace E] [BorelSpace E] in
/-- `D uᵀ C u = tr C` for every unit vector `u` exactly when `C` is a multiple of the identity. -/
theorem defect_zero_iff (K : E →L[ℝ] E) :
    (∀ u : Dir E, defect (cov K) (u : E) = 0) ↔ ∃ a : ℝ, cov K = a • ContinuousLinearMap.id ℝ E := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  constructor
  · intro h
    obtain ⟨a, ha⟩ : ∃ a, a = LinearMap.trace ℝ E (cov K : E →ₗ[ℝ] E) / Module.finrank ℝ E := ⟨_, rfl⟩
    refine ⟨a, ?_⟩
    have hT : ((cov K - a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := fun v w => by
      change ⟪cov K v - a • v, w⟫ = ⟪v, cov K w - a • w⟫
      have := cov_symm K v w
      change ⟪cov K v, w⟫ = ⟪v, cov K w⟫ at this
      rw [inner_sub_left, inner_sub_right, this, real_inner_smul_left, real_inner_smul_right]
    have h0 : ∀ v, ⟪(cov K - a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) v, v⟫ = 0 := fun v => by
      rcases eq_or_ne v 0 with rfl | hv
      · simp
      obtain ⟨n1, n2⟩ := polar hv
      have h1 := h ⟨‖v‖⁻¹ • v, by simpa using n1⟩
      rw [defect, sub_eq_zero] at h1
      have h2 : ⟪v, cov K v⟫ = ‖v‖ ^ 2 * ⟪‖v‖⁻¹ • v, cov K (‖v‖⁻¹ • v)⟫ := by
        conv_lhs => rw [← n2]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
      change ⟪cov K v - a • v, v⟫ = 0
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, real_inner_comm, h2, ha]
      have h3 : ⟪‖v‖⁻¹ • v, cov K (‖v‖⁻¹ • v)⟫ =
          LinearMap.trace ℝ E (cov K : E →ₗ[ℝ] E) / Module.finrank ℝ E := by
        rw [eq_div_iff D0.ne', mul_comm]; exact h1
      rw [h3]; ring
    have h1 := hT.inner_map_self_eq_zero.mp h0
    have h2 : (cov K - a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) = 0 := by
      ext v; exact congrArg (fun T : E →ₗ[ℝ] E => T v) h1
    exact sub_eq_zero.mp h2
  · rintro ⟨a, ha⟩ u
    have t : LinearMap.trace ℝ E ((a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) =
        a * Module.finrank ℝ E := by
      have : ((a • ContinuousLinearMap.id ℝ E : E →L[ℝ] E) : E →ₗ[ℝ] E) = a • LinearMap.id := rfl
      rw [this, map_smul, LinearMap.trace_id, smul_eq_mul]
    rw [defect, ha, t]
    change Module.finrank ℝ E * ⟪(u : E), a • (u : E)⟫ - _ = 0
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_dir]; ring

theorem two_le_infty : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)

omit [Nontrivial E] in
instance : IsOpenPosMeasure (unif E) := by
  unfold unif
  exact isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

/-- `thm:aniso`, the criterion: for `D ≠ 2 λ` and nonzero noise, `∫ 𝓛 f dρ = 0` for all smooth `f` with compact
support if and only if the noise covariance is a multiple of the identity at every position. -/
theorem invariant_iff {lam c τ : ℝ} (hc : c * τ ≠ 0) (hlam : (Module.finrank ℝ E : ℝ) ≠ 2 * lam)
    {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E} (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫)
    {K : E → E →L[ℝ] E} (hK : Continuous K) {β : ℝ} (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) :
    (∀ f : E × E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, gen lam c τ s K f (up z) ∂rho (fun x => β * L x) = 0) ↔
      ∀ x, ∃ a : ℝ, cov (K x) = a • ContinuousLinearMap.id ℝ E := by
  have cL := hL.continuous
  have mL : Measurable fun x => β * L x := (continuous_const.mul cL).measurable
  constructor
  · intro H x
    rw [← defect_zero_iff]
    intro u
    by_contra hne
    obtain ⟨H₀, hH₀⟩ : ∃ H₀, H₀ = defect (cov (K x)) (u : E) := ⟨_, rfl⟩
    rw [← hH₀] at hne
    have cd := continuous_defect hK
    have U : {w : E × E | 0 < H₀ * defect (cov (K w.1)) w.2} ∈ 𝓝 (x, (u : E)) := by
      refine (isOpen_lt continuous_const (continuous_const.mul cd)).mem_nhds ?_
      change 0 < H₀ * defect (cov (K x)) (u : E)
      rw [← hH₀]; exact mul_self_pos.mpr hne
    obtain ⟨φ, p1, p2, p3, p4, p5⟩ := exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) U
    have h1 := H φ p3 p2
    rw [adjoint_formula lam c τ hL gr hK hβ (p3.of_le two_le_infty) p2, integral_rho mL] at h1
    have k0 : (c * τ) ^ 2 / 2 * (Module.finrank ℝ E - 2 * lam) ≠ 0 :=
      mul_ne_zero (div_ne_zero (pow_ne_zero 2 hc) two_ne_zero) (sub_ne_zero.mpr hlam)
    have h2 := (mul_eq_zero.mp h1).resolve_left k0
    have cF : Continuous fun z : Phase E => exp (-(β * L z.1)) * (H₀ * defect (cov (K z.1)) (z.2 : E) * φ (up z)) := by
      have a1 : Continuous fun z : Phase E => defect (cov (K z.1)) (z.2 : E) := cd.comp continuous_up
      have a2 : Continuous fun z : Phase E => φ (up z) := p3.continuous.comp continuous_up
      have a3 : Continuous fun z : Phase E => exp (-(β * L z.1)) := by fun_prop
      exact a3.mul ((continuous_const.mul a1).mul a2)
    have pos := cF.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := (volume : Measure E).prod (unif E))
      (x := (x, u)) (HasCompactSupport.intro (closed_up.isCompact_preimage p2.isCompact) fun z hz => by
        have : up z ∉ tsupport φ := hz
        beta_reduce
        rw [image_eq_zero_of_notMem_tsupport this, mul_zero, mul_zero])
      (fun z => by
        change 0 ≤ exp (-(β * L z.1)) * (H₀ * defect (cov (K z.1)) (z.2 : E) * φ (up z))
        by_cases hz : up z ∈ tsupport φ
        · have a1 : 0 < H₀ * defect (cov (K z.1)) (z.2 : E) := p1 hz
          have a2 : 0 ≤ φ (up z) := (p4 (Set.mem_range_self (up z))).1
          positivity
        · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero])
      (by
        change exp (-(β * L x)) * (H₀ * defect (cov (K x)) (u : E) * φ (x, (u : E))) ≠ 0
        rw [p5, ← hH₀, mul_one]
        exact mul_ne_zero (exp_pos _).ne' (mul_self_ne_zero.mpr hne))
    have e : ∫ z : Phase E, exp (-(β * L z.1)) * (H₀ * defect (cov (K z.1)) (z.2 : E) * φ (up z))
        ∂(volume : Measure E).prod (unif E) = H₀ * ∫ z : Phase E, exp (-(β * L z.1)) *
          (defect (cov (K z.1)) (z.2 : E) * φ (up z)) ∂(volume : Measure E).prod (unif E) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun z => by ring)
    rw [e, h2, mul_zero] at pos
    exact lt_irrefl _ pos
  · intro H f hf cf
    rw [adjoint_formula lam c τ hL gr hK hβ (hf.of_le two_le_infty) cf]
    have : ∀ z : Phase E, defect (cov (K z.1)) (z.2 : E) * f (up z) = 0 := fun z => by
      rw [(defect_zero_iff (K z.1)).mpr (H z.1) z.2, zero_mul]
    simp only [this, integral_zero, mul_zero]

/-- In the excluded case `D = 2 λ`, that is `D = 2` with Euclidean normalization, every noise is allowed. -/
theorem invariant_excluded {lam c τ : ℝ} (hlam : (Module.finrank ℝ E : ℝ) = 2 * lam)
    {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E} (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫)
    {K : E → E →L[ℝ] E} (hK : Continuous K) {β : ℝ} (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
    {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) (cf : HasCompactSupport f) :
    ∫ z, gen lam c τ s K f (up z) ∂rho (fun x => β * L x) = 0 := by
  rw [adjoint_formula lam c τ hL gr hK hβ hf cf, hlam, sub_self, mul_zero, zero_mul]

end RTS.AnisoInvariance
