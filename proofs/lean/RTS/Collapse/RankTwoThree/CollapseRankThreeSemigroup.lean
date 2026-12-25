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

/-! ### The hypotheses can hold -/

/-- `κ` is homogeneous of degree one in the two rates. -/
theorem kap_smul {t γ w Λ k : ℝ} (ht : 0 < t) (hw : 0 < w) : kap (t * γ) (t * w) Λ k = t * kap γ w Λ k := by
  have h : aa (t * γ) (t * w) k = aa γ w k := by
    rw [aa, aa]
    congr 1
    · congr 1; field_simp
    · field_simp
  rw [kap, kap, h]; ring

/-- For every rank `k ≥ 3` there are `c`, `τ`, `A` for which the data factor proportional to `(1 + |x|²)^{-A}` and the standard Gaussian
null factor satisfy the hypotheses: the limit semigroup has an invariant probability law, and every one is carried by
`{x_null = 0, u_null = 0}`. -/
theorem instance_three (hk : 3 ≤ Module.finrank ℝ V) : ∃ c τ A : ℝ, 0 < c ∧ 0 < τ ∧ 0 < A ∧
    ∃ (hd : LocallyLipschitz (student (V := V) A)) (hn : LocallyLipschitz fun x : Vᗮ => -x),
      (∃ μ : Measure (Phase E), IsProbabilityMeasure μ ∧ ∀ t, (PE hd hn 1 c τ t).Invariant μ) ∧
      ∀ μ : Measure (Phase E), IsProbabilityMeasure μ → (∀ t, (PE hd hn 1 c τ t).Invariant μ) →
        ∀ᵐ z ∂μ, (z.2 : E) ∈ V ∧ Vᗮ.orthogonalProjectionOnto z.1 = 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨K, hK⟩ : ∃ K, K = kap 1 1 1 (Module.finrank ℝ V) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; exact kap_pos one_pos one_pos one_pos (Nat.cast_nonneg _)
  obtain ⟨c, hc'⟩ : ∃ c, c = (1 / K) ^ 2 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc']; positivity
  have sc : √c = 1 / K := by rw [hc', Real.sqrt_sq (by positivity)]
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = √(2 * (1 / K)) / c := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have hr : AnisoTransverse.rate c τ 1 = 1 / K := by
    have h1 : c * τ = √(2 * (1 / K)) := by rw [hτ]; field_simp
    rw [AnisoTransverse.rate, h1, Real.sq_sqrt (by positivity)]; ring
  obtain ⟨A, hA'⟩ : ∃ A, A = 1 / c := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA']; positivity
  have cA : c * A = 1 := by rw [hA']; field_simp
  have hκ : kap (AnisoTransverse.rate c τ 1) √(c * 1) (1 / 1) (Module.finrank ℝ V) = 1 := by
    have h1 := kap_smul (t := 1 / K) (γ := 1) (w := 1) (Λ := 1) (k := Module.finrank ℝ V) (by positivity) one_pos
    rw [mul_one, ← hK] at h1
    rw [hr, mul_one, sc, div_one, h1]; field_simp
  have hs : Score (fun x : V => A * log (1 + ‖x‖ ^ 2)) (student (V := V) A) := score_of (student_diff A) (student_grad A)
  have hn : LocallyLipschitz fun x : Vᗮ => -x := LipschitzWith.id.neg.locallyLipschitz
  have cL : Continuous fun x : V => c * cod V * (A * log (1 + ‖x‖ ^ 2)) :=
    continuous_const.mul (student_diff (n := 0) A).continuous
  have hA : (Module.finrank ℝ V : ℝ) < 2 * (c * cod V * A) := by
    have h1 : c * cod V * A = cod V := by rw [mul_right_comm, cA, one_mul]
    have h2 : (cod V : ℝ) = Module.finrank ℝ V - 1 := by rw [cod, Nat.cast_sub (by omega), Nat.cast_one]
    have h3 : (3 : ℝ) ≤ Module.finrank ℝ V := by exact_mod_cast hk
    rw [h1, h2]; linarith
  have i : Integrable (fun x : V => exp (-(c * cod V * (A * log (1 + ‖x‖ ^ 2))))) volume := by
    have := student_int (E := V) (b := c * cod V * A) hA
    simpa only [mul_assoc] using this
  have fin : IsFiniteMeasure (rho fun x : V => c * cod V * (A * log (1 + ‖x‖ ^ 2))) := ⟨lt_top_iff_ne_top.mpr (rho_fin cL i)⟩
  have pr := prob_prob cL (rho_fin cL i)
  have hb : ∀ x : V, c * ‖student (V := V) A x‖ ≤ kap (AnisoTransverse.rate c τ 1) √(c * 1) (1 / 1) (Module.finrank ℝ V) := fun x => by
    rw [hκ, ← cA]; exact mul_le_mul_of_nonneg_left (student_bound A0.le x) hc.le
  have g0 : 0 < AnisoTransverse.rate c τ 1 := by rw [hr]; positivity
  have hm : ∀ x : Vᗮ, 1 * ‖x - 0‖ ^ 2 ≤ -⟪x - 0, -x⟫ := fun x => by
    rw [sub_zero, inner_neg_right, real_inner_self_eq_norm_sq]; linarith
  have hM : ∀ x : Vᗮ, -⟪x - 0, -x⟫ ≤ 1 * ‖x - 0‖ ^ 2 := fun x => by
    rw [sub_zero, inner_neg_right, real_inner_self_eq_norm_sq]; linarith
  refine ⟨c, τ, A, hc, τ0, A0, hs.lip, hn, ⟨_, (laws_iff hs hn 1 c τ (x₀ := 0) hc g0 hk ((contDiff_norm_sq ℝ).div_const 2) gauss_grad
    one_pos le_rfl hm hM hb _).mpr ⟨_, pr, fun t => data_prob hs 1 c τ t, rfl⟩⟩, fun μ h1 h2 => ?_⟩
  filter_upwards [carried hs hn 1 c τ (x₀ := 0) hc g0 hk ((contDiff_norm_sq ℝ).div_const 2) gauss_grad one_pos le_rfl hm hM hb μ h2]
    with z hz
  exact ⟨hz.1, neg_eq_zero.mp hz.2⟩

end RTS.RankSemigroup
