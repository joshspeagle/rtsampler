import RTS.Collapse.IsotropicNoise.AnnihilatedDensityConstant

/-!
# Uniqueness for the dynamics on `𝓜` (paper: `prop:collapse`(iii))

`law_unique_leb`: the version of `AnisoOnly.law_unique` for a `C²` density with respect to `dx ⊗ Unif`.
`law_iff`: a probability law with such a density is annihilated by the generator if and only if it is `ρ / ρ(1)`.
`restricted_unique`: the same on the manifold `𝓜`, tested with functions on the full space.
`gauss_law`: the Gaussian target satisfies every hypothesis.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.AnisoRestrict

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoUnique
  AnisoDirectional AnisoDensity AnisoLaw AnisoOnly

section general
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace of an orthogonal projection is the dimension of its range. -/
theorem trace_proj (V : Submodule ℝ E) (r : ℝ) :
    LinearMap.trace ℝ E ((r • V.starProjection : E →L[ℝ] E) : E →ₗ[ℝ] E) = r * Module.finrank ℝ V := by
  have h : LinearMap.IsProj V ((V.starProjection : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    ⟨fun x => (V.orthogonalProjectionOnto x).2, fun x hx => V.starProjection_eq_self_iff.mpr hx⟩
  have e : ((r • V.starProjection : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      r • ((V.starProjection : E →L[ℝ] E) : E →ₗ[ℝ] E) := rfl
  rw [e, map_smul, h.trace, smul_eq_mul]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- `prop:collapse`(iii): a probability law with a `C²` density with respect to `dx ⊗ Unif` that the generator with
isotropic noise annihilates is `ρ / ρ(1)`, `ρ = e^{-β L} dx ⊗ Unif`. -/
theorem law_unique_leb {lam c τ : ℝ} (hc : c * τ ≠ 0) (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ}
    (hL : ContDiff ℝ 2 L) {s : E → E} (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {K : E → E →L[ℝ] E}
    (hK : Continuous K) {a : E → ℝ} (iso : ∀ x, cov (K x) = a x • ContinuousLinearMap.id ℝ E) (pa : ∀ x, 0 < a x)
    {β : ℝ} (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {p : E × E → ℝ} (hp : ContDiff ℝ 2 p)
    (p0 : ∀ z : Phase E, 0 ≤ p (up z)) {μ : Measure (Phase E)} [IsProbabilityMeasure μ]
    (hμ : μ = ((volume : Measure E).prod (unif E)).withDensity fun z => ENNReal.ofReal (p (up z)))
    (h : ∀ f : E × E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ z, gen lam c τ s K f (up z) ∂μ = 0) :
    μ = prob fun x => β * L x := by
  have hg : ContDiff ℝ 2 fun z : E × E => exp (β * L z.1) * p z :=
    (contDiff_exp.comp (contDiff_const.mul (hL.comp contDiff_fst))).mul hp
  have c0 : Continuous L := hL.continuous
  have m1 : Measurable fun x => ENNReal.ofReal (exp (-(β * L x))) := by fun_prop
  have m2 : Measurable fun z : Phase E => ENNReal.ofReal (exp (-(β * L z.1))) := m1.comp measurable_fst
  have m3 : Measurable fun z : Phase E => ENNReal.ofReal (exp (β * L (up z).1) * p (up z)) :=
    ENNReal.measurable_ofReal.comp (hg.continuous.comp continuous_up).measurable
  refine law_unique hc hD (hL.of_le one_le_two) gr hK iso pa hβ hg (fun z => mul_nonneg (exp_pos _).le (p0 z)) ?_ h
  rw [hμ, rho, prod_withDensity_left m1, ← withDensity_mul _ m2 m3]
  congr 1
  funext z
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc, ← exp_add]
  simp [up]

theorem rho_ne_zero {L : E → ℝ} (cL : Continuous L) : rho L Set.univ ≠ 0 := by
  have mL : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1)) := by fun_prop
  have h := lintegral_rho cL.measurable (E := E) (f := fun _ => 1) measurable_const
  rw [lintegral_one] at h
  rw [h]
  simp only [mul_one]
  have e : (Function.support fun z : Phase E => ENNReal.ofReal (exp (-L z.1))) = Set.univ :=
    Set.eq_univ_of_forall fun z => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  refine ((lintegral_pos_iff_support mL).mpr ?_).ne'
  rw [e]
  have : Nonempty (Dir E) := nonempty_of_isProbabilityMeasure (unif E)
  exact isOpen_univ.measure_pos _ Set.univ_nonempty

/-- `prop:collapse`(iii): among probability laws with a `C²` density, the ones that the generator with isotropic
noise annihilates are exactly `ρ / ρ(1)`. -/
theorem law_iff {lam c τ : ℝ} (hc : c * τ ≠ 0) (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ}
    (hL : ContDiff ℝ 2 L) {s : E → E} (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {K : E → E →L[ℝ] E}
    (hK : Continuous K) {a : E → ℝ} (iso : ∀ x, cov (K x) = a x • ContinuousLinearMap.id ℝ E) (pa : ∀ x, 0 < a x)
    {β : ℝ} (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) (fin : rho (fun x => β * L x) Set.univ ≠ ⊤)
    (μ : Measure (Phase E)) :
    (IsProbabilityMeasure μ ∧ (∃ p : E × E → ℝ, ContDiff ℝ 2 p ∧ (∀ z : Phase E, 0 ≤ p (up z)) ∧
      μ = ((volume : Measure E).prod (unif E)).withDensity fun z => ENNReal.ofReal (p (up z))) ∧
      ∀ f : E × E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∫ z, gen lam c τ s K f (up z) ∂μ = 0) ↔
      μ = prob fun x => β * L x := by
  have c0 : Continuous L := hL.continuous
  have cL : Continuous fun x => β * L x := continuous_const.mul c0
  constructor
  · rintro ⟨_, ⟨p, hp, p0, hμ⟩, h⟩
    exact law_unique_leb hc hD hL gr hK iso pa hβ hp p0 hμ h
  · rintro rfl
    have z0 := rho_ne_zero cL
    refine ⟨⟨?_⟩, ⟨fun z => ((rho (fun x => β * L x) Set.univ)⁻¹).toReal * exp (-(β * L z.1)), ?_, ?_, ?_⟩, ?_⟩
    · rw [prob, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel z0 fin]
    · exact contDiff_const.mul (contDiff_exp.comp (contDiff_const.mul (hL.comp contDiff_fst)).neg)
    · exact fun z => mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le
    · have m1 : Measurable fun x => ENNReal.ofReal (exp (-(β * L x))) := by fun_prop
      have m2 : Measurable fun z : Phase E => ENNReal.ofReal (exp (-(β * L z.1))) := m1.comp measurable_fst
      rw [prob]
      obtain ⟨C, hC⟩ : ∃ C, C = (rho (fun x => β * L x) (Set.univ : Set (Phase E)))⁻¹ := ⟨_, rfl⟩
      have C1 : C ≠ ⊤ := by rw [hC]; exact ENNReal.inv_ne_top.mpr z0
      rw [← hC, rho, prod_withDensity_left m1, ← withDensity_smul _ m2]
      congr 1
      funext z
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal C1]
      rfl
    · intro f hf kf
      rw [prob, integral_smul_measure, adjoint_formula lam c τ (hL.of_le one_le_two) gr hK hβ
        (hf.of_le two_le_infty) kf]
      have : ∀ z : Phase E, defect (cov (K z.1)) (z.2 : E) = 0 := fun z =>
        (defect_zero_iff _).mpr ⟨a z.1, iso z.1⟩ z.2
      simp only [this, zero_mul, integral_zero, mul_zero, smul_zero]

/-- For `L = |x|² / 2` the law `ρ` is finite. -/
theorem gauss_fin {β : ℝ} (hβ : 0 < β) : rho (fun x : E => β * (‖x‖ ^ 2 / 2)) Set.univ ≠ ⊤ := by
  have hb : 0 < β / 2 := by positivity
  have i : Integrable (fun x : E => exp (-(β / 2) * ‖x‖ ^ 2)) volume := by
    refine Integrable.of_integral_ne_zero ?_
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    positivity
  have mL : Measurable fun x : E => β * (‖x‖ ^ 2 / 2) := by fun_prop
  have h := lintegral_rho mL (E := E) (f := fun _ => 1) measurable_const
  rw [lintegral_one] at h
  have m : Measurable fun x : E => ENNReal.ofReal (exp (-(β * (‖x‖ ^ 2 / 2)))) := by fun_prop
  have h2 := lintegral_prod_mul (μ := (volume : Measure E)) (ν := unif E) m.aemeasurable
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  rw [h, h2, lintegral_one, measure_univ, mul_one]
  have e : ∀ x : E, exp (-(β * (‖x‖ ^ 2 / 2))) = exp (-(β / 2) * ‖x‖ ^ 2) := fun x => by congr 1; ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => (exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

/-- The hypotheses hold for the standard Gaussian target with noise covariance `r² I`. -/
theorem gauss_law {lam c τ r : ℝ} (hc : 0 < c) (hτ : τ ≠ 0) (hr : r ≠ 0) (hD : 2 ≤ Module.finrank ℝ E)
    (μ : Measure (Phase E)) :
    (IsProbabilityMeasure μ ∧ (∃ p : E × E → ℝ, ContDiff ℝ 2 p ∧ (∀ z : Phase E, 0 ≤ p (up z)) ∧
      μ = ((volume : Measure E).prod (unif E)).withDensity fun z => ENNReal.ofReal (p (up z))) ∧
      ∀ f : E × E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        ∫ z, gen lam c τ (fun x => -x) (fun _ => r • ContinuousLinearMap.id ℝ E) f (up z) ∂μ = 0) ↔
      μ = prob fun x => c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (‖x‖ ^ 2 / 2) := by
  have hβ : 0 < c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E - 1)
    positivity
  have hL : ContDiff ℝ 2 fun x : E => ‖x‖ ^ 2 / 2 := (contDiff_norm_sq ℝ).div_const 2
  have gr : ∀ x w : E, fderiv ℝ (fun x : E => ‖x‖ ^ 2 / 2) x w = -⟪-x, w⟫ := fun x w => by
    have h : HasFDerivAt (fun x : E => ‖x‖ ^ 2 / 2) ((2 : ℝ)⁻¹ • (2 • (innerSL ℝ x))) x := by
      have := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (2 : ℝ)⁻¹
      refine this.congr_of_eventuallyEq (.of_forall fun y => ?_)
      change ‖y‖ ^ 2 / 2 = (2 : ℝ)⁻¹ * ‖y‖ ^ 2
      ring
    rw [h.fderiv, inner_neg_left, neg_neg]
    change (2 : ℝ)⁻¹ * (2 • ⟪x, w⟫) = ⟪x, w⟫
    rw [nsmul_eq_mul]; push_cast; ring
  exact law_iff (mul_ne_zero hc.ne' hτ) hD hL gr continuous_const (a := fun _ => r ^ 2) (fun _ => cov_smul_id r)
    (fun _ => by positivity) rfl (gauss_fin hβ) μ

end general

section collapse
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Submodule ℝ E}

/-- Every smooth function with compact support on `V × V` is the restriction of one on `E × E`. -/
theorem extend_test (x₀ : Vᗮ) {φ : V × V → ℝ} (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ) :
    ∃ f : E × E → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f ∘ embE V (x₀ : E) = φ := by
  let b : ContDiffBump (0 : Vᗮ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hb : ContDiff ℝ ∞ (b : Vᗮ → ℝ) := b.contDiff
  have b1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have b2 : ∀ x, 2 < ‖x‖ → b x = 0 := fun x hx => b.zero_of_le_dist (by rw [dist_zero_right]; exact hx.le)
  obtain ⟨R, hR⟩ := kφ.isCompact.isBounded.subset_closedBall (0 : V × V)
  have φ0 : ∀ w : V × V, R < ‖w‖ → φ w = 0 := fun w hw => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have := hR h
    rw [mem_closedBall_zero_iff] at this
    linarith
  let P := V.orthogonalProjectionOnto
  let Q := Vᗮ.orthogonalProjectionOnto
  refine ⟨fun z => φ (P z.1, P z.2) * (b (Q z.1 - x₀) * b (Q z.2)), ?_, ?_, ?_⟩
  · have p1 : ContDiff ℝ ∞ fun z : E × E => (P z.1, P z.2) :=
      (P.contDiff.comp contDiff_fst).prodMk (P.contDiff.comp contDiff_snd)
    have q1 : ContDiff ℝ ∞ fun z : E × E => Q z.1 - x₀ := (Q.contDiff.comp contDiff_fst).sub contDiff_const
    have q2 : ContDiff ℝ ∞ fun z : E × E => Q z.2 := Q.contDiff.comp contDiff_snd
    exact (hφ.comp p1).mul ((hb.comp q1).mul (hb.comp q2))
  · refine HasCompactSupport.intro ((isCompact_closedBall (0 : E) (R + (2 + ‖x₀‖))).prod
      (isCompact_closedBall (0 : E) (R + 2))) fun z hz => ?_
    beta_reduce
    by_contra hne
    have n1 : φ (P z.1, P z.2) ≠ 0 := fun h => hne (by rw [h, zero_mul])
    have n2 : b (Q z.1 - x₀) ≠ 0 := fun h => hne (by rw [h, zero_mul, mul_zero])
    have n3 : b (Q z.2) ≠ 0 := fun h => hne (by rw [h, mul_zero, mul_zero])
    have m1 : ‖(P z.1, P z.2)‖ ≤ R := not_lt.mp fun h => n1 (φ0 _ h)
    have m4 : ‖P z.1‖ ≤ R := (norm_fst_le (P z.1, P z.2)).trans m1
    have m5 : ‖P z.2‖ ≤ R := (norm_snd_le (P z.1, P z.2)).trans m1
    have m2 : ‖Q z.1 - x₀‖ ≤ 2 := not_lt.mp fun h => n2 (b2 _ h)
    have m3 : ‖Q z.2‖ ≤ 2 := not_lt.mp fun h => n3 (b2 _ h)
    have dec : ∀ x : E, ‖x‖ ≤ ‖P x‖ + ‖Q x‖ := fun x => by
      have h := Submodule.starProjection_add_starProjection_orthogonal (K := V) x
      calc ‖x‖ = ‖V.starProjection x + Vᗮ.starProjection x‖ := by rw [h]
        _ ≤ _ := norm_add_le _ _
    apply hz
    rw [Set.mem_prod, mem_closedBall_zero_iff, mem_closedBall_zero_iff]
    refine ⟨(dec z.1).trans (add_le_add m4 ?_), (dec z.2).trans (add_le_add m5 m3)⟩
    calc ‖Q z.1‖ = ‖(Q z.1 - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add m2 le_rfl)
  · funext w
    change φ (P ((x₀ : E) + (w.1 : E)), P (w.2 : E)) * (b (Q ((x₀ : E) + (w.1 : E)) - x₀) * b (Q (w.2 : E))) = φ w
    have e1 : P ((x₀ : E) + (w.1 : E)) = w.1 := proj_data x₀ w.1
    have e2 : Q ((x₀ : E) + (w.1 : E)) = x₀ := proj_null x₀ w.1
    have e3 : P (w.2 : E) = w.2 := Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _
    have e4 : Q (w.2 : E) = 0 := Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
      (Submodule.le_orthogonal_orthogonal V w.2.2)
    rw [e1, e2, e3, e4, sub_self, b1]
    simp

variable [MeasurableSpace E] [BorelSpace E]

/-- `prop:collapse`(iii): the invariant law on `𝓜`. Let `μ` be a probability law on the phase space of `V` with a
`C²` density with respect to `dx ⊗ Unif`, carried to `𝓜` at a null position `x₀` of vanishing null score. If the
generator of the full space annihilates it, then `μ` is proportional to `e^{-β L_data} dx ⊗ Unif` with
`β = c (k - 1)`. -/
theorem restricted_unique [Nontrivial V] (hk : 2 ≤ Module.finrank ℝ V) {Ld : V → ℝ} (hL : ContDiff ℝ 2 Ld)
    {sd : V → V} (gd : ∀ x w, fderiv ℝ Ld x w = -⟪sd x, w⟫) {sn : Vᗮ → Vᗮ} (hn : Continuous sn) {x₀ : Vᗮ}
    (h0 : sn x₀ = 0) {r c τ : ℝ} (hc : c * τ ≠ 0) (hr : r ≠ 0) {β : ℝ}
    (hβ : β = c * ((Module.finrank ℝ V - 1 : ℕ) : ℝ)) {p : V × V → ℝ} (hp : ContDiff ℝ 2 p)
    (p0 : ∀ z : Phase V, 0 ≤ p (up z)) {μ : Measure (Phase V)} [IsProbabilityMeasure μ]
    (hμ : μ = ((volume : Measure V).prod (unif V)).withDensity fun z => ENNReal.ofReal (p (up z)))
    (h : ∀ f : E × E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∫ z, gen (1 / 2) c τ (score V sd sn) (fun _ => r • V.starProjection) f (up z) ∂μ.map (emb V (x₀ : E)) = 0) :
    μ = prob fun x => β * Ld x := by
  have hs := continuous_score (hL.of_le one_le_two) gd
  have cs : Continuous (score V sd sn) := by unfold score; fun_prop
  refine law_unique_leb (lam := 1 / 2) hc hk hL gd (continuous_const (y := r • ContinuousLinearMap.id ℝ V))
    (a := fun _ => r ^ 2) (fun _ => cov_smul_id r) (fun _ => by positivity) hβ hp p0 hμ fun φ hφ kφ => ?_
  obtain ⟨f, f1, f2, f3⟩ := extend_test x₀ hφ kφ
  have f1' : ContDiff ℝ 3 f := f1.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
  have ce : Continuous (emb V (x₀ : E)) := by
    refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk (by fun_prop) _)
  have cg : Continuous fun z : Phase E => gen (1 / 2) c τ (score V sd sn) (fun _ => r • V.starProjection) f (up z) :=
    (continuous_gen (1 / 2) c τ cs continuous_const (f1.of_le two_le_infty)).comp continuous_up
  rw [← h f f1 f2, integral_map ce.aemeasurable cg.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun z => ?_)
  beta_reduce
  rw [gen_emb hs hn h0 r c τ f1' f2 z, f3]

end collapse

end RTS.AnisoRestrict
