import RTS.Collapse.RankTwoThree.CollapseRankThree

/-!
# Collapse for noise of rank `k ≥ 3` and a small data score, limit semigroup (paper: `res:collapse-three`)
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

namespace RTS.RankSemigroup

open Sampler FlowMap FlowInvariance AnisoKick AnisoGenerator AnisoCompare AnisoScheme AnisoChains AnisoSemigroup AnisoKernel AnisoPlain
  AnisoInvariance AnisoProcess AnisoCollapse AnisoLimitLaw AnisoCollapsed AnisoLimitCollapse RankReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Nontrivial E] {V : Submodule ℝ E}

section laws
variable {Ld : V → ℝ} {sd : V → V} (hd : Score Ld sd) {sn : Vᗮ → Vᗮ} (hn : LocallyLipschitz sn) (r c τ : ℝ) {x₀ : Vᗮ}

/-- **`res:collapse-three` for `k ≥ 3` and the limit semigroup.** If `c sup |s_data| ≤ κ`, every finite invariant law of `(P_t)` is
carried by the manifold. -/
theorem carried (hc : 0 < c) (hγ : 0 < AnisoTransverse.rate c τ r) (hk : 3 ≤ Module.finrank ℝ V) {Ln : Vᗮ → ℝ}
    (hLn : ContDiff ℝ 3 Ln) (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) {m M : ℝ} (hm0 : 0 < m) (hmM : m ≤ M)
    (hm : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, sn x⟫) (hM : ∀ x, -⟪x - x₀, sn x⟫ ≤ M * ‖x - x₀‖ ^ 2)
    (hb : ∀ x, c * ‖sd x‖ ≤ kap (AnisoTransverse.rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V))
    (μ : Measure (Phase E)) [IsFiniteMeasure μ] (inv : ∀ t, (PE hd.lip hn r c τ t).Invariant μ) : ∀ᵐ z ∂μ, z ∈ man V sn :=
  RankCollapse.collapse hc hγ hk hd.lip.continuous hLn gn hm0 hmM hm hM hb fun f hf cf =>
    annihilated measurable_KK shear_KK c τ ((ll_score hd.lip hn).comp lfst)
      ((LocallyLipschitz.const (r • V.starProjection)).comp lfst) μ inv hf cf

/-- The null score vanishes at `x₀` only. -/
theorem zero_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {s : H → H} (cs : Continuous s) {x₀ : H} {m : ℝ}
    (hm0 : 0 < m) (hm : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, s x⟫) (x : H) : s x = 0 ↔ x = x₀ := by
  constructor
  · intro h
    have h1 := hm x
    rw [h, inner_zero_right, neg_zero] at h1
    have h2 : ‖x - x₀‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖x - x₀‖]) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2))
  · rintro rfl
    -- along the ray `x + t s(x)` the bound gives `m t |s(x)|² ≤ -s(x)·s(x + t s(x))`, and `t → 0`
    have h1 : ∀ t : ℝ, 0 < t → 0 ≤ -⟪s x, s (x + t • s x)⟫ := fun t ht => by
      have h := hm (x + t • s x)
      rw [add_sub_cancel_left, real_inner_smul_left] at h
      have h2 : 0 ≤ m * ‖t • s x‖ ^ 2 := by positivity
      by_contra h3
      rw [not_le] at h3
      nlinarith
    have h2 : Tendsto (fun t : ℝ => -⟪s x, s (x + t • s x)⟫) (𝓝[>] 0) (𝓝 (-⟪s x, s (x + (0 : ℝ) • s x)⟫)) := by
      have : Continuous fun t : ℝ => -⟪s x, s (x + t • s x)⟫ := by fun_prop
      exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have h3 : 0 ≤ -⟪s x, s (x + (0 : ℝ) • s x)⟫ :=
      ge_of_tendsto h2 (by filter_upwards [self_mem_nhdsWithin] with t ht using h1 t ht)
    rw [zero_smul, add_zero, real_inner_self_eq_norm_sq] at h3
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

/-- Under the same condition the invariant probability laws of `(P_t)` are exactly the images of the invariant probability laws of
`(Q_t)`. -/
theorem laws_iff [Nontrivial V] (hc : 0 < c) (hγ : 0 < AnisoTransverse.rate c τ r) (hk : 3 ≤ Module.finrank ℝ V) {Ln : Vᗮ → ℝ}
    (hLn : ContDiff ℝ 3 Ln) (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) {m M : ℝ} (hm0 : 0 < m) (hmM : m ≤ M)
    (hm : ∀ x, m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, sn x⟫) (hM : ∀ x, -⟪x - x₀, sn x⟫ ≤ M * ‖x - x₀‖ ^ 2)
    (hb : ∀ x, c * ‖sd x‖ ≤ kap (AnisoTransverse.rate c τ r) √(c * m) (M / m) (Module.finrank ℝ V))
    (μ : Measure (Phase E)) : (IsProbabilityMeasure μ ∧ ∀ t, (PE hd.lip hn r c τ t).Invariant μ) ↔
      ∃ μ' : Measure (Phase V), IsProbabilityMeasure μ' ∧ (∀ t, (QV hd.lip r c τ t).Invariant μ') ∧ μ = μ'.map (emb V x₀) := by
  have me := (closed_emb (V := V) x₀).measurableEmbedding
  have z0 : sn x₀ = 0 := (zero_iff hn.continuous hm0 hm x₀).mpr rfl
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨μ', h3, h4⟩ := law_on (fun x hx => (zero_iff hn.continuous hm0 hm x).mp hx)
      (carried hd hn r c τ hc hγ hk hLn gn hm0 hmM hm hM hb μ h2)
    refine ⟨μ', h3, fun t => ?_, h4⟩
    have h5 := h2 t
    rw [h4] at h5
    exact (lift_iff hd.lip hn r c τ z0 t μ').mp h5
  · rintro ⟨μ', h3, h4, rfl⟩
    exact ⟨(Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).mpr h3, fun t => (lift_iff hd.lip hn r c τ z0 t μ').mpr (h4 t)⟩

end laws

end RTS.RankSemigroup
