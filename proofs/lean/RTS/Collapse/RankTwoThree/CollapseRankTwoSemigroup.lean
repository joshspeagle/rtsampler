import RTS.Collapse.RankTwoThree.CollapseRankTwo
import RTS.Collapse.RankTwoThree.CollapseRankThreeSemigroup

/-!
# Collapse for noise of rank two, limit semigroup, and examples at fixed `c` and `τ` (paper: `res:collapse-two`, `res:collapse-three`)

`carried` and `laws_iff` are the statements for the limit semigroup. `flat_data`: for every bound `κ > 0` there is a data factor
with `c sup |s_data| ≤ κ` for which the limit in `V` has an invariant probability law. `instance_two` and `instance_flat` apply it to the theorems for
`k = 2` and `k ≥ 3`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

namespace RTS.RankTwoSemigroup

open Sampler FlowMap FlowInvariance AnisoKick AnisoGenerator AnisoCompare AnisoScheme AnisoChains AnisoSemigroup AnisoKernel AnisoPlain
  AnisoInvariance AnisoProcess AnisoCollapse AnisoLimitLaw AnisoCollapsed AnisoLimitCollapse RankReal RankTwoTest RankSemigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] [Nontrivial E] {V : Submodule ℝ E}

theorem lip_gsc (m : ℝ) (x₀ : Vᗮ) : LocallyLipschitz (gsc m x₀) := by
  have : ContDiff ℝ 1 fun x : Vᗮ => -(m • (x - x₀)) := ((contDiff_id.sub contDiff_const).const_smul m).neg
  exact this.locallyLipschitz

section laws
variable {Ld : V → ℝ} {sd : V → V} (hd : Score Ld sd) (r c τ : ℝ) {m : ℝ} (x₀ : Vᗮ)

/-- **`res:collapse-two` for the limit semigroup.** Every finite invariant law of `(P_t)` is carried by the manifold. -/
theorem carried (hc : 0 < c) (hγ : 0 < AnisoTransverse.rate c τ r) (hk : Module.finrank ℝ V = 2) (m0 : 0 < m)
    (hω : AnisoTransverse.rate c τ r ≤ √(c * m) / 10) (hb : ∀ x, c * ‖sd x‖ ≤ AnisoTransverse.rate c τ r / 25)
    (μ : Measure (Phase E)) [IsFiniteMeasure μ] (inv : ∀ t, (PE hd.lip (lip_gsc m x₀) r c τ t).Invariant μ) :
    ∀ᵐ z ∂μ, z ∈ man V (gsc m x₀) :=
  RankTwoCollapse.collapse hc hγ hk hd.lip.continuous m0 hω hb fun f hf cf =>
    annihilated measurable_KK shear_KK c τ ((ll_score hd.lip (lip_gsc m x₀)).comp lfst)
      ((LocallyLipschitz.const (r • V.starProjection)).comp lfst) μ inv hf cf

theorem gsc_low (x : Vᗮ) : m * ‖x - x₀‖ ^ 2 ≤ -⟪x - x₀, gsc m x₀ x⟫ := by
  rw [gsc, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, neg_neg]

/-- Under the same condition the invariant probability laws of `(P_t)` are exactly the images of the invariant probability laws of
`(Q_t)`. -/
theorem laws_iff [Nontrivial V] (hc : 0 < c) (hγ : 0 < AnisoTransverse.rate c τ r) (hk : Module.finrank ℝ V = 2) (m0 : 0 < m)
    (hω : AnisoTransverse.rate c τ r ≤ √(c * m) / 10) (hb : ∀ x, c * ‖sd x‖ ≤ AnisoTransverse.rate c τ r / 25)
    (μ : Measure (Phase E)) : (IsProbabilityMeasure μ ∧ ∀ t, (PE hd.lip (lip_gsc m x₀) r c τ t).Invariant μ) ↔
      ∃ μ' : Measure (Phase V), IsProbabilityMeasure μ' ∧ (∀ t, (QV hd.lip r c τ t).Invariant μ') ∧ μ = μ'.map (emb V x₀) := by
  have me := (closed_emb (V := V) x₀).measurableEmbedding
  have hn := lip_gsc m x₀
  have z0 : gsc m x₀ x₀ = 0 := (zero_iff hn.continuous m0 (gsc_low x₀) x₀).mpr rfl
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨μ', h3, h4⟩ := law_on (fun x hx => (zero_iff hn.continuous m0 (gsc_low x₀) x).mp hx)
      (carried hd r c τ x₀ hc hγ hk m0 hω hb μ h2)
    refine ⟨μ', h3, fun t => ?_, h4⟩
    have h5 := h2 t
    rw [h4] at h5
    exact (lift_iff hd.lip hn r c τ z0 t μ').mp h5
  · rintro ⟨μ', h3, h4, rfl⟩
    exact ⟨(Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).mpr h3, fun t => (lift_iff hd.lip hn r c τ z0 t μ').mpr (h4 t)⟩

end laws

/-! ### The hypotheses can hold -/

/-- For every `κ > 0` there is a data factor with `c sup |s_data| ≤ κ`, proportional to `(1 + t² |x|²)^{-A}`, for which the limit in `V` has an
invariant probability law. -/
theorem flat_data (hk : 2 ≤ Module.finrank ℝ V) {c : ℝ} (hc : 0 < c) (r τ : ℝ) {κ : ℝ} (κ0 : 0 < κ) :
    ∃ (Ld : V → ℝ) (sd : V → V) (hd : Score Ld sd), (∀ x, c * ‖sd x‖ ≤ κ) ∧
      ∃ μ' : Measure (Phase V), IsProbabilityMeasure μ' ∧ ∀ t, (QV hd.lip r c τ t).Invariant μ' := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have cd : (0 : ℝ) < cod V := by rw [cod]; exact_mod_cast (by omega : 0 < Module.finrank ℝ V - 1)
  have k0 : (0 : ℝ) < Module.finrank ℝ V := by exact_mod_cast (by omega : 0 < Module.finrank ℝ V)
  obtain ⟨A, hA⟩ : ∃ A, A = Module.finrank ℝ V / (c * cod V) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨t, ht⟩ : ∃ t, t = κ / (c * A) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  obtain ⟨L, hL⟩ : ∃ L : V → ℝ, L = fun x => A * log (1 + ‖t • x‖ ^ 2) := ⟨_, rfl⟩
  have L2 : ContDiff ℝ 2 L := by rw [hL]; exact (student_diff A).comp (contDiff_id.const_smul t)
  have gr : ∀ x w, fderiv ℝ L x w = -⟪t • student (V := V) A (t • x), w⟫ := fun x w => by
    have h1 : HasFDerivAt (fun x : V => A * log (1 + ‖x‖ ^ 2)) (fderiv ℝ (fun x : V => A * log (1 + ‖x‖ ^ 2)) (t • x)) (t • x) :=
      (((student_diff (n := 1) A).differentiable one_ne_zero) (t • x)).hasFDerivAt
    have h2 : HasFDerivAt L ((fderiv ℝ (fun x : V => A * log (1 + ‖x‖ ^ 2)) (t • x)).comp (t • ContinuousLinearMap.id ℝ V)) x := by
      rw [hL]; exact h1.comp x ((hasFDerivAt_id x).const_smul t)
    rw [h2.fderiv, real_inner_smul_left, student]
    change fderiv ℝ (fun x : V => A * log (1 + ‖x‖ ^ 2)) (t • x) (t • w) = _
    rw [student_grad, real_inner_smul_right]
  have hd : Score L (fun x : V => t • student (V := V) A (t • x)) := score_of L2 gr
  have cL : Continuous fun x : V => c * cod V * L x := continuous_const.mul L2.continuous
  have i : Integrable (fun x : V => exp (-(c * cod V * L x))) volume := by
    have h1 : (Module.finrank ℝ V : ℝ) < 2 * (c * cod V * A) := by
      have : c * cod V * A = Module.finrank ℝ V := by rw [hA]; field_simp
      rw [this]; linarith
    have h2 := (student_int (E := V) (b := c * cod V * A) h1).comp_smul t0.ne'
    rw [hL]; simpa only [mul_assoc] using h2
  have fin : IsFiniteMeasure (rho fun x : V => c * cod V * L x) := ⟨lt_top_iff_ne_top.mpr (rho_fin cL i)⟩
  refine ⟨L, _, hd, fun x => ?_, _, prob_prob cL (rho_fin cL i), fun s => data_prob hd r c τ s⟩
  rw [norm_smul, Real.norm_of_nonneg t0.le]
  have h1 := mul_le_mul_of_nonneg_left (student_bound A0.le (t • x)) (by positivity : 0 ≤ c * t)
  have h2 : c * t * A = κ := by rw [ht]; field_simp
  calc c * (t * ‖student (V := V) A (t • x)‖) = c * t * ‖student (V := V) A (t • x)‖ := by ring
    _ ≤ c * t * A := h1
    _ = κ := h2

/-- **The hypotheses for `k = 2` can hold** for all `c > 0` and `γ_𝓜 > 0`: there are a precision `m` of the null factor and a data factor that satisfy
them, an invariant probability law exists, and every one is carried by the manifold. -/
theorem instance_two (hk : Module.finrank ℝ V = 2) {c τ r : ℝ} (hc : 0 < c) (hγ : 0 < AnisoTransverse.rate c τ r) (x₀ : Vᗮ) :
    ∃ m : ℝ, 0 < m ∧ AnisoTransverse.rate c τ r ≤ √(c * m) / 10 ∧ ∃ (Ld : V → ℝ) (sd : V → V) (hd : Score Ld sd),
      (∀ x, c * ‖sd x‖ ≤ AnisoTransverse.rate c τ r / 25) ∧
      (∃ μ : Measure (Phase E), IsProbabilityMeasure μ ∧ ∀ t, (PE hd.lip (lip_gsc m x₀) r c τ t).Invariant μ) ∧
      ∀ μ : Measure (Phase E), IsProbabilityMeasure μ → (∀ t, (PE hd.lip (lip_gsc m x₀) r c τ t).Invariant μ) →
        ∀ᵐ z ∂μ, (z.2 : E) ∈ V ∧ Vᗮ.orthogonalProjectionOnto z.1 = x₀ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨γ, hγ'⟩ : ∃ γ, γ = AnisoTransverse.rate c τ r := ⟨_, rfl⟩
  rw [← hγ'] at hγ ⊢
  obtain ⟨m, hm⟩ : ∃ m, m = (10 * γ) ^ 2 / c := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have h1 : √(c * m) = 10 * γ := by
    have : c * m = (10 * γ) ^ 2 := by rw [hm]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  have hω : γ ≤ √(c * m) / 10 := by rw [h1]; linarith
  obtain ⟨Ld, sd, hd, hb, μ', p1, p2⟩ := flat_data (V := V) (by omega) hc r τ (κ := γ / 25) (by positivity)
  refine ⟨m, m0, hω, Ld, sd, hd, hb, ⟨_, (laws_iff hd r c τ x₀ hc (hγ' ▸ hγ) hk m0 (hγ' ▸ hω) (hγ' ▸ hb) _).mpr ⟨μ', p1, p2, rfl⟩⟩, fun μ _ h2 => ?_⟩
  filter_upwards [carried hd r c τ x₀ hc (hγ' ▸ hγ) hk m0 (hγ' ▸ hω) (hγ' ▸ hb) μ h2] with z hz
  exact ⟨hz.1, (zero_iff (lip_gsc m x₀).continuous m0 (gsc_low x₀) _).mp hz.2⟩

/-- **The hypotheses for `k ≥ 3` and a small data score can hold** for all `c > 0`, `γ_𝓜 > 0` and every Gaussian null factor. -/
theorem instance_flat (hk : 3 ≤ Module.finrank ℝ V) {c τ r m : ℝ} (hc : 0 < c) (hγ : 0 < AnisoTransverse.rate c τ r) (m0 : 0 < m) (x₀ : Vᗮ) :
    ∃ (Ld : V → ℝ) (sd : V → V) (hd : Score Ld sd), (∀ x, c * ‖sd x‖ ≤ kap (AnisoTransverse.rate c τ r) √(c * m) (m / m) (Module.finrank ℝ V)) ∧
      (∃ μ : Measure (Phase E), IsProbabilityMeasure μ ∧ ∀ t, (PE hd.lip (lip_gsc m x₀) r c τ t).Invariant μ) ∧
      ∀ μ : Measure (Phase E), IsProbabilityMeasure μ → (∀ t, (PE hd.lip (lip_gsc m x₀) r c τ t).Invariant μ) →
        ∀ᵐ z ∂μ, (z.2 : E) ∈ V ∧ Vᗮ.orthogonalProjectionOnto z.1 = x₀ := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have κ0 : 0 < kap (AnisoTransverse.rate c τ r) √(c * m) (m / m) (Module.finrank ℝ V) :=
    kap_pos hγ (Real.sqrt_pos.mpr (by positivity)) (by positivity) (Nat.cast_nonneg _)
  obtain ⟨Ld, sd, hd, hb, μ', p1, p2⟩ := flat_data (V := V) (by omega) hc r τ κ0
  have hM : ∀ x : Vᗮ, -⟪x - x₀, gsc m x₀ x⟫ ≤ m * ‖x - x₀‖ ^ 2 := fun x => by
    rw [gsc, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, neg_neg]
  refine ⟨Ld, sd, hd, hb, ⟨_, (RankSemigroup.laws_iff hd (lip_gsc m x₀) r c τ hc hγ hk (contDiff_gpot m x₀) (gpot_grad m x₀)
    m0 le_rfl (gsc_low x₀) hM hb _).mpr ⟨μ', p1, p2, rfl⟩⟩, fun μ _ h2 => ?_⟩
  filter_upwards [RankSemigroup.carried hd (lip_gsc m x₀) r c τ hc hγ hk (contDiff_gpot m x₀) (gpot_grad m x₀) m0 le_rfl (gsc_low x₀) hM hb
    μ h2] with z hz
  exact ⟨hz.1, (zero_iff (lip_gsc m x₀).continuous m0 (gsc_low x₀) _).mp hz.2⟩

end RTS.RankTwoSemigroup
