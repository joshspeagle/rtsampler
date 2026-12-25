import RTS.Collapse.LowRankNoise.StationaryOnManifold

/-!
# The law on `𝓜`, and an example (paper: `prop:collapse`, `res:collapse`)

`collapse_law`: if the null score vanishes only at `x₀`, an annihilated probability law is the image of a probability
law on the phase space of `V`. `collapse_example`: a target with a Student-t density on `V` and a Gaussian density on
the complement satisfies every hypothesis when `k ≥ 4`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoCollapsed

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse AnisoCarried AnisoRestrict

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}
  [MeasurableSpace E] [BorelSpace E]

theorem closed_emb (x₀ : Vᗮ) : IsClosedEmbedding (emb V (x₀ : E)) := by
  have h1 : IsClosedEmbedding (up ∘ emb V (x₀ : E)) := (closed_embE x₀).comp closed_up
  exact (closed_up.of_comp_iff).mp h1

/-- A law carried by `𝓜` is the image of a law on the phase space of `V` when the null score vanishes only at `x₀`. -/
theorem law_on {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ} (h0 : ∀ x, sn x = 0 → x = x₀) {μ : Measure (Phase E)} [IsProbabilityMeasure μ]
    (h : ∀ᵐ z ∂μ, z ∈ man V sn) : ∃ μ' : Measure (Phase V), IsProbabilityMeasure μ' ∧ μ = μ'.map (emb V (x₀ : E)) := by
  have me : MeasurableEmbedding (emb V (x₀ : E)) := (closed_emb x₀).measurableEmbedding
  have r : ∀ᵐ z ∂μ, z ∈ Set.range (emb V (x₀ : E)) := by
    filter_upwards [h] with z hz
    obtain ⟨x, hx, w, rfl⟩ := mem_man.mp hz
    exact ⟨w, by rw [h0 x hx]⟩
  have e : (μ.comap (emb V (x₀ : E))).map (emb V (x₀ : E)) = μ := by
    rw [me.map_comap, Measure.restrict_eq_self_of_ae_mem r]
  refine ⟨μ.comap (emb V (x₀ : E)), ⟨?_⟩, e.symm⟩
  have h1 : ((μ.comap (emb V (x₀ : E))).map (emb V (x₀ : E))) Set.univ = 1 := by rw [e, measure_univ]
  rwa [Measure.map_apply me.measurable MeasurableSet.univ, Set.preimage_univ] at h1

/-- `prop:collapse`(iii) and `res:collapse` together: under strong noise, with one critical point `x₀` of the null
potential, an annihilated probability law is the image under `(x, u) ↦ (x₀ + x, u)` of a law `μ'` on the phase space
of `V`, and `μ'` is proportional to `e^{-c (k-1) L_data} dx ⊗ Unif` as soon as it has a `C²` density. -/
theorem collapse_law {c τ r : ℝ} (hc : 0 < c) (hτ : τ ≠ 0) (hr : r ≠ 0) [Nontrivial V] (h2 : 2 ≤ Module.finrank ℝ V)
    {Ld : V → ℝ} (hL : ContDiff ℝ 2 Ld) {sd : V → V} (gd : ∀ x w, fderiv ℝ Ld x w = -⟪sd x, w⟫)
    {Ln : Vᗮ → ℝ} (hn : ContDiff ℝ 3 Ln) {sn : Vᗮ → Vᗮ} (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) {x₀ : Vᗮ}
    (z0 : sn x₀ = 0) (h0 : ∀ x, sn x = 0 → x = x₀) {m b : ℝ} (hm : ∀ x, m ≤ Ln x) (hb : ∀ x, c * ‖sd x‖ ≤ b)
    (hk : b < rate c τ r * (Module.finrank ℝ V - 3)) {μ : Measure (Phase E)} [IsProbabilityMeasure μ]
    (h : ∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f →
      ∫ z, gen (1 / 2) c τ (score V sd sn) (fun _ => r • V.starProjection) f (up z) ∂μ = 0) :
    ∃ μ' : Measure (Phase V), IsProbabilityMeasure μ' ∧ μ = μ'.map (emb V (x₀ : E)) ∧
      ((∃ p : V × V → ℝ, ContDiff ℝ 2 p ∧ (∀ z : Phase V, 0 ≤ p (up z)) ∧
        μ' = ((volume : Measure V).prod (unif V)).withDensity fun z => ENNReal.ofReal (p (up z))) →
        μ' = prob fun x => c * ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * Ld x) := by
  have hs := continuous_score (hL.of_le one_le_two) gd
  have cn : Continuous sn := continuous_score (hn.of_le (by norm_num)) gn
  have h3 := collapse (lam := 1 / 2) hc (by norm_num) hs hn gn hm hb (by norm_num at hk ⊢; exact hk) h
  obtain ⟨μ', p1, p2⟩ := law_on h0 h3
  refine ⟨μ', p1, p2, ?_⟩
  rintro ⟨p, hp, p0, hμ⟩
  refine restricted_unique h2 hL gd cn z0 (mul_ne_zero hc.ne' hτ) hr rfl hp p0 hμ fun f hf kf => ?_
  rw [← p2]
  exact h f (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))) kf

/-! ### An example that satisfies the hypotheses -/

section example_
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem student_grad (A : ℝ) (x w : F) :
    fderiv ℝ (fun x : F => A * log (1 + ‖x‖ ^ 2)) x w = -⟪(-(2 * A / (1 + ‖x‖ ^ 2))) • x, w⟫ := by
  have p : (1 + ‖x‖ ^ 2) ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun x : F => 1 + ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_add 1
  rw [((h1.log p).const_mul A).fderiv, real_inner_smul_left]
  change A * ((1 + ‖x‖ ^ 2)⁻¹ * (2 • ⟪x, w⟫)) = _
  rw [nsmul_eq_mul]; push_cast; field_simp

theorem student_bound {A : ℝ} (hA : 0 ≤ A) (x : F) : ‖(-(2 * A / (1 + ‖x‖ ^ 2))) • x‖ ≤ A := by
  have p : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ p]
  nlinarith [mul_nonneg hA (sq_nonneg (‖x‖ - 1))]

theorem student_diff {n : WithTop ℕ∞} (A : ℝ) : ContDiff ℝ n fun x : F => A * log (1 + ‖x‖ ^ 2) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_norm_sq ℝ)).log fun x => by positivity)

theorem gauss_grad (x w : F) : fderiv ℝ (fun x : F => ‖x‖ ^ 2 / 2) x w = -⟪-x, w⟫ := by
  have h : HasFDerivAt (fun x : F => ‖x‖ ^ 2 / 2) ((2 : ℝ)⁻¹ • (2 • (innerSL ℝ x))) x := by
    have := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_smul (2 : ℝ)⁻¹
    refine this.congr_of_eventuallyEq (.of_forall fun y => ?_)
    change ‖y‖ ^ 2 / 2 = (2 : ℝ)⁻¹ * ‖y‖ ^ 2
    ring
  rw [h.fderiv, inner_neg_left, neg_neg]
  change (2 : ℝ)⁻¹ * (2 • ⟪x, w⟫) = ⟪x, w⟫
  rw [nsmul_eq_mul]; push_cast; ring

end example_

/-- `e^{-L} dx ⊗ Unif` is finite when `e^{-L}` is integrable. -/
theorem rho_fin [Nontrivial E] {L : E → ℝ} (cL : Continuous L) (i : Integrable (fun x => exp (-L x)) volume) :
    rho L Set.univ ≠ ⊤ := by
  have h := lintegral_rho cL.measurable (E := E) (f := fun _ => 1) measurable_const
  rw [lintegral_one] at h
  have m : Measurable fun x : E => ENNReal.ofReal (exp (-L x)) := by fun_prop
  have h2 := lintegral_prod_mul (μ := (volume : Measure E)) (ν := unif E) m.aemeasurable
    (measurable_const (a := (1 : ENNReal))).aemeasurable
  rw [h, h2, lintegral_one, measure_univ, mul_one,
    ← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => (exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

theorem prob_prob [Nontrivial E] {L : E → ℝ} (cL : Continuous L) (fin : rho L Set.univ ≠ ⊤) : IsProbabilityMeasure (prob L) :=
  ⟨by rw [prob, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel (rho_ne_zero cL) fin]⟩

theorem student_int {b : ℝ} (hb : (Module.finrank ℝ E : ℝ) < 2 * b) :
    Integrable (fun x : E => exp (-(b * log (1 + ‖x‖ ^ 2)))) volume := by
  refine (integrable_rpow_neg_one_add_norm_sq hb).congr (.of_forall fun x => ?_)
  have p : 0 < 1 + ‖x‖ ^ 2 := by positivity
  beta_reduce
  rw [Real.rpow_def_of_pos p]
  congr 1; ring

/-- The score of the Student-t factor on `V` and of the standard Gaussian factor on the complement. -/
noncomputable def student (A : ℝ) (x : V) : V := (-(2 * A / (1 + ‖x‖ ^ 2))) • x

/-- The hypotheses of `collapse` can hold. The data factor is proportional to `(1 + |x|²)^{-A}` on `V`, the null
factor is standard Gaussian, `k ≥ 4`, and the noise is large. An annihilated probability law exists, and every one is
carried by `{x_null = 0, u_null = 0}`. -/
theorem collapse_example {c τ A : ℝ} (hc : 0 < c) (h4 : 4 ≤ Module.finrank ℝ V)
    (hA : (Module.finrank ℝ V : ℝ) < 2 * (c * ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * A))
    (hk : c * A < rate c τ 1 * (Module.finrank ℝ V - 3)) :
    (∃ μ : Measure (Phase E), IsProbabilityMeasure μ ∧ ∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f →
      ∫ z, gen (1 / 2) c τ (score V (student A) fun x => -x) (fun _ => (1 : ℝ) • V.starProjection) f (up z) ∂μ = 0) ∧
    ∀ μ : Measure (Phase E), IsProbabilityMeasure μ → (∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f →
      ∫ z, gen (1 / 2) c τ (score V (student A) fun x => -x) (fun _ => (1 : ℝ) • V.starProjection) f (up z) ∂μ = 0) →
      ∀ᵐ z ∂μ, (z.2 : E) ∈ V ∧ Vᗮ.orthogonalProjectionOnto z.1 = 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have k1 : (0 : ℝ) < ((Module.finrank ℝ V - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Module.finrank ℝ V - 1)
  have A0 : 0 < A := by
    have h1 : 0 < c * ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * A := by
      have : (0 : ℝ) ≤ Module.finrank ℝ V := Nat.cast_nonneg _
      linarith
    exact (mul_pos_iff_of_pos_left (mul_pos hc k1)).mp h1
  have hL : ∀ n : WithTop ℕ∞, ContDiff ℝ n fun x : V => A * log (1 + ‖x‖ ^ 2) := fun n => student_diff A
  have gd : ∀ x w : V, fderiv ℝ (fun x : V => A * log (1 + ‖x‖ ^ 2)) x w = -⟪student A x, w⟫ := student_grad A
  have hs : Continuous (student (V := V) A) := continuous_score (hL 1) gd
  constructor
  · obtain ⟨β, hβ⟩ : ∃ β, β = c * ((Module.finrank ℝ V - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    have cL : Continuous fun x : V => β * (A * log (1 + ‖x‖ ^ 2)) := continuous_const.mul (hL 0).continuous
    have i : Integrable (fun x : V => exp (-(β * (A * log (1 + ‖x‖ ^ 2))))) volume := by
      have := student_int (E := V) (b := β * A) (by rw [hβ]; exact hA)
      simpa only [mul_assoc] using this
    have := prob_prob cL (rho_fin cL i)
    have me := (closed_emb (V := V) (0 : Vᗮ)).measurableEmbedding
    refine ⟨(prob fun x : V => β * (A * log (1 + ‖x‖ ^ 2))).map (emb V ((0 : Vᗮ) : E)),
      (Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).mpr this, fun f hf kf => ?_⟩
    rw [me.integral_map, prob, integral_smul_measure,
      restricted_invariant (hL 1) gd continuous_neg neg_zero 1 c τ hβ hf kf, smul_zero]
  · intro μ _ h
    have h3 := collapse (lam := 1 / 2) (m := 0) (b := c * A) hc (by norm_num) hs
      ((contDiff_norm_sq ℝ).div_const 2) (sn := fun x : Vᗮ => -x) gauss_grad (fun x => by positivity)
      (fun x => mul_le_mul_of_nonneg_left (student_bound A0.le x) hc.le) (by norm_num at hk ⊢; exact hk) h
    filter_upwards [h3] with z hz
    exact ⟨hz.1, neg_eq_zero.mp hz.2⟩

/-- For every `k ≥ 4` and `c > 0` there are `A` and `τ` that satisfy the conditions of `collapse_example`. -/
theorem example_params {c : ℝ} (hc : 0 < c) {k : ℕ} (h4 : 4 ≤ k) :
    ∃ A τ : ℝ, (k : ℝ) < 2 * (c * ((k - 1 : ℕ) : ℝ) * A) ∧ c * A < rate c τ 1 * (k - 3) := by
  have k1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have k3 : (0 : ℝ) < (k : ℝ) - 3 := by
    have : (4 : ℝ) ≤ k := by exact_mod_cast h4
    linarith
  have k0 : (0 : ℝ) < k := by linarith
  obtain ⟨A, hA⟩ : ∃ A, A = (k : ℝ) / (c * ((k - 1 : ℕ) : ℝ)) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  refine ⟨A, sqrt (4 * A / (c * (k - 3))), ?_, ?_⟩
  · have : c * ((k - 1 : ℕ) : ℝ) * A = k := by rw [hA]; field_simp
    rw [this]; linarith
  · have : rate c (sqrt (4 * A / (c * (k - 3)))) 1 * (k - 3) = 2 * (c * A) := by
      rw [rate, mul_pow, sq_sqrt (by positivity)]
      field_simp; ring
    rw [this]
    have := mul_pos hc A0
    linarith

end RTS.AnisoCollapsed
