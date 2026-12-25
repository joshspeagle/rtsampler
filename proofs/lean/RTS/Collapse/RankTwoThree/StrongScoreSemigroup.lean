import RTS.Collapse.RankTwoThree.StrongScoreCollapse
import RTS.Collapse.IsotropicNoise.ManifoldUniqueness

/-!
# Collapse for noise of rank `k ≥ 3` and an unbounded data score, limit semigroup (paper: `res:collapse-three`)

`carried`: under the hypotheses of `RankStrongGen.Model` every finite invariant law of `(P_t)` is carried by the manifold.
`laws_iff`: the invariant probability laws are the images of those of the limit in `V`. `instance_gauss`: for standard Gaussian factors the
hypotheses hold for every rank `k ≥ 3` when the noise is strong, and there is an invariant probability law.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

namespace RTS.RankStrongSemigroup

open Sampler FlowMap FlowInvariance AnisoKick AnisoGenerator AnisoCompare AnisoScheme AnisoChains AnisoSemigroup AnisoKernel AnisoPlain
  AnisoInvariance AnisoProcess AnisoCollapse AnisoLimitLaw AnisoCollapsed AnisoLimitCollapse RankStrongGen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Nontrivial E] {V : Submodule ℝ E}

section laws
variable {Ld : V → ℝ} {sd : V → V} {xd : V} {Ln : Vᗮ → ℝ} {sn : Vᗮ → Vᗮ} {x₀ : Vᗮ} {c τ r m M : ℝ}

/-- **`res:collapse-three` for `k ≥ 3`, strong noise and an unbounded data score, limit semigroup.** -/
theorem carried (H : Model V Ld sd xd Ln sn x₀ c τ r m M) (hd : Score Ld sd) (hn : LocallyLipschitz sn) (μ : Measure (Phase E))
    [IsFiniteMeasure μ] (inv : ∀ t, (PE hd.lip hn r c τ t).Invariant μ) : ∀ᵐ z ∂μ, z ∈ man V sn :=
  RankStrongCollapse.collapse H fun f hf cf =>
    annihilated measurable_KK shear_KK c τ ((ll_score hd.lip hn).comp lfst)
      ((LocallyLipschitz.const (r • V.starProjection)).comp lfst) μ inv hf cf

/-- Under the same hypotheses the invariant probability laws of `(P_t)` are exactly the images of the invariant probability laws of
`(Q_t)`. -/
theorem laws_iff [Nontrivial V] (H : Model V Ld sd xd Ln sn x₀ c τ r m M) (hd : Score Ld sd) (hn : LocallyLipschitz sn)
    (μ : Measure (Phase E)) : (IsProbabilityMeasure μ ∧ ∀ t, (PE hd.lip hn r c τ t).Invariant μ) ↔
      ∃ μ' : Measure (Phase V), IsProbabilityMeasure μ' ∧ (∀ t, (QV hd.lip r c τ t).Invariant μ') ∧ μ = μ'.map (emb V x₀) := by
  have me := (closed_emb (V := V) x₀).measurableEmbedding
  have z := RankSemigroup.zero_iff hn.continuous H.m0 H.mn
  have z0 : sn x₀ = 0 := (z x₀).mpr rfl
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨μ', h3, h4⟩ := law_on (fun x hx => (z x).mp hx) (carried H hd hn μ h2)
    refine ⟨μ', h3, fun t => ?_, h4⟩
    have h5 := h2 t
    rw [h4] at h5
    exact (lift_iff hd.lip hn r c τ z0 t μ').mp h5
  · rintro ⟨μ', h3, h4, rfl⟩
    exact ⟨(Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).mpr h3, fun t => (lift_iff hd.lip hn r c τ z0 t μ').mpr (h4 t)⟩

end laws

/-! ### The hypotheses can hold -/

/-- Standard Gaussian factors satisfy the hypotheses when `γ_𝓜 ≥ 10⁵ k² √c`. -/
theorem model_gauss {c τ r : ℝ} (hc : 0 < c) (hk : 3 ≤ Module.finrank ℝ V)
    (hγ : 10 ^ 5 * (Module.finrank ℝ V : ℝ) ^ 2 * √c ≤ AnisoTransverse.rate c τ r) :
    Model V (fun x => ‖x‖ ^ 2 / 2) (fun x => -x) 0 (fun x => ‖x‖ ^ 2 / 2) (fun x => -x) 0 c τ r 1 1 := by
  have k0 : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast (by omega : 0 < Module.finrank ℝ V)
  have q : ∀ {F : Type _} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : F), 1 * ‖x - 0‖ ^ 2 ≤ -⟪x - 0, -x⟫ := fun x => by
    rw [sub_zero, inner_neg_right, real_inner_self_eq_norm_sq]; linarith
  have d : ∀ {F : Type _} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (x : F), ‖fderiv ℝ (fun x : F => -x) x‖ ≤ 1 := fun {F} _ _ x => by
    have h : HasFDerivAt (fun x : F => -x) (-ContinuousLinearMap.id ℝ F) x := (hasFDerivAt_id x).neg
    rw [h.fderiv, norm_neg]; exact ContinuousLinearMap.norm_id_le
  exact
    { c0 := hc
      γ0 := lt_of_lt_of_le (by have := Real.sqrt_pos.mpr hc; positivity) hγ
      hk := hk
      Ld3 := (contDiff_norm_sq ℝ).div_const 2
      sd3 := contDiff_id.neg
      gd := gauss_grad
      Ln3 := (contDiff_norm_sq ℝ).div_const 2
      sn3 := contDiff_id.neg
      gn := gauss_grad
      m0 := one_pos
      mM := le_rfl
      md := q
      mn := q
      Md := d
      Mn := d
      strong := by rw [div_one, one_pow, mul_one, mul_one]; exact hγ }

/-- **The standard Gaussian target.** For every rank `k ≥ 3` and every `c > 0` there is a noise level `τ₀` such that for all `τ ≥ τ₀` the limit
semigroup has an invariant probability law, and every one is carried by `{x_null = 0, u_null = 0}`. -/
theorem instance_gauss {c : ℝ} (hc : 0 < c) (hk : 3 ≤ Module.finrank ℝ V) (hd : LocallyLipschitz fun x : V => -x)
    (hn : LocallyLipschitz fun x : Vᗮ => -x) : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ, τ₀ ≤ τ →
      (∃ μ : Measure (Phase E), IsProbabilityMeasure μ ∧ ∀ t, (PE hd hn 1 c τ t).Invariant μ) ∧
      ∀ μ : Measure (Phase E), IsProbabilityMeasure μ → (∀ t, (PE hd hn 1 c τ t).Invariant μ) →
        ∀ᵐ z ∂μ, (z.2 : E) ∈ V ∧ Vᗮ.orthogonalProjectionOnto z.1 = 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have k0 : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast (by omega : 0 < Module.finrank ℝ V)
  obtain ⟨G, hG⟩ : ∃ G, G = 10 ^ 5 * (Module.finrank ℝ V : ℝ) ^ 2 * √c := ⟨_, rfl⟩
  have G0 : 0 < G := by have := Real.sqrt_pos.mpr hc; rw [hG]; positivity
  refine ⟨√(2 * G) / c, by positivity, fun τ hτ => ?_⟩
  have hγ : G ≤ AnisoTransverse.rate c τ 1 := by
    have h1 : √(2 * G) ≤ c * τ := by rw [div_le_iff₀ hc] at hτ; linarith
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rw [Real.sq_sqrt (by positivity)] at h2
    rw [AnisoTransverse.rate]; linarith
  have H := model_gauss (V := V) (τ := τ) (r := 1) hc hk (hG ▸ hγ)
  have hs : Score (fun x : V => ‖x‖ ^ 2 / 2) fun x => -x := score_of ((contDiff_norm_sq ℝ).div_const 2) gauss_grad
  have cL : Continuous fun x : V => c * cod V * (‖x‖ ^ 2 / 2) := by fun_prop
  have k1 : (0 : ℝ) < cod V := by rw [cod]; exact_mod_cast (by omega : 0 < Module.finrank ℝ V - 1)
  have fin := AnisoRestrict.gauss_fin (E := V) (mul_pos hc k1)
  have fm : IsFiniteMeasure (rho fun x : V => c * cod V * (‖x‖ ^ 2 / 2)) := ⟨lt_top_iff_ne_top.mpr fin⟩
  have pr := prob_prob cL fin
  refine ⟨⟨_, (laws_iff H hs hn _).mpr ⟨_, pr, fun t => data_prob hs 1 c τ t, rfl⟩⟩, fun μ h1 h2 => ?_⟩
  filter_upwards [carried H hs hn μ h2] with z hz
  exact ⟨hz.1, neg_eq_zero.mp hz.2⟩

end RTS.RankStrongSemigroup
