import RTS.Collapse.LowRankNoise.CollapseLimitSemigroup

/-!
# Small additions to `AnisoLimitCollapse` for the paper text (paper: `res:collapse`(i))

`P_t` (`AnisoLimitCollapse.PE`) is the limit semigroup with noise matrix `r P_V`, that is `C = r² P_V`. The paper has `r² = D / k`.

* `limit_of_stationary`: weak limits of stationary laws of the chain are invariant laws of `(P_t)`.
* `student_collapse`: with the data factor `(1 + |x|²)^{-A}` and a standard Gaussian null factor, `(P_t)` has an invariant probability
  law, and every one is carried by `{x_null = 0, u_null = 0}`, for every noise matrix `r P_V` of sufficient strength.
* `student_params`, `example_limit`: for every `c > 0`, `r ≠ 0` and `k ≥ 4` there are values of `A` and `τ` that satisfy the conditions.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

set_option linter.unusedSectionVars false

namespace RTS.ExAnisoLimit

open Sampler FlowMap FlowInvariance AnisoKick AnisoGenerator AnisoCompare AnisoScheme AnisoChains AnisoSemigroup AnisoKernel AnisoPlain
  AnisoInvariance AnisoProcess AnisoCollapse AnisoLimitLaw AnisoLimitCollapse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {V : Submodule ℝ E}

/-- Weak limits of stationary laws of the chain are invariant under the limit semigroup, hence carried by the manifold. -/
theorem limit_of_stationary {sd : V → V} (hd : LocallyLipschitz sd) {sn : Vᗮ → Vᗮ} (hn : LocallyLipschitz sn) (r c τ : ℝ)
    {ι : Type*} {l : Filter ι} [l.NeBot] {h : ι → ℝ} (h0 : ∀ i, 0 < h i) (h1 : ∀ i, h i ≤ 1) (hh : Tendsto h l (𝓝 0))
    {μs : ι → ProbabilityMeasure (Phase E)}
    (st : ∀ i, Stationary (stdGaussian E) (step KK (score V sd sn) (fun _ => r • V.starProjection) c τ (h i)) (μs i : Measure (Phase E)))
    {μ : ProbabilityMeasure (Phase E)} (hμ : Tendsto μs l (𝓝 μ)) (t : ℝ≥0) : (PE hd hn r c τ t).Invariant (μ : Measure (Phase E)) := by
  have R := plain_reg measurable_KK shear_KK c τ ((ll_score hd hn).comp lfst) ((LocallyLipschitz.const (r • V.starProjection)).comp lfst)
  exact stationary_limit R R h0 h1 hh st hμ t

/-! ### An instance -/

theorem score_student (A : ℝ) : Score (fun x : V => A * log (1 + ‖x‖ ^ 2)) (AnisoCollapsed.student A) := by
  have g := AnisoCollapsed.student_grad (F := V) A
  have e : AnisoCollapsed.student (V := V) A = fun x => -(gradient (fun x : V => A * log (1 + ‖x‖ ^ 2)) x) := by
    funext x
    refine ext_inner_right ℝ fun w => ?_
    have h1 := g x w
    have h2 : ⟪gradient (fun x : V => A * log (1 + ‖x‖ ^ 2)) x, w⟫ = fderiv ℝ (fun x : V => A * log (1 + ‖x‖ ^ 2)) x w := by
      rw [gradient, InnerProductSpace.toDual_symm_apply]
    rw [inner_neg_left, h2, h1, neg_neg]
    rfl
  rw [e]
  exact Score.of_contDiff (AnisoCollapsed.student_diff A)

/-- The data factor is proportional to `(1 + |x|²)^{-A}` on `V` and the null factor is standard Gaussian. Under strong noise the limit
semigroup has an invariant probability law, and every one is carried by `{x_null = 0, u_null = 0}`. -/
theorem student_collapse {r c τ A : ℝ} (hc : 0 < c) (h4 : 4 ≤ Module.finrank ℝ V)
    (hA : (Module.finrank ℝ V : ℝ) < 2 * (c * cod V * A)) (hk : c * A < AnisoTransverse.rate c τ r * (Module.finrank ℝ V - 3)) :
    (∃ μ : Measure (Phase E), IsProbabilityMeasure μ ∧
      ∀ t, (PE (score_student (V := V) A).lip LipschitzWith.id.neg.locallyLipschitz r c τ t).Invariant μ) ∧
    ∀ μ : Measure (Phase E), IsProbabilityMeasure μ →
      (∀ t, (PE (score_student (V := V) A).lip LipschitzWith.id.neg.locallyLipschitz r c τ t).Invariant μ) →
      ∀ᵐ z ∂μ, (z.2 : E) ∈ V ∧ Vᗮ.orthogonalProjectionOnto z.1 = 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have k1 : (0 : ℝ) < cod V := by unfold cod; exact_mod_cast (by omega : 0 < Module.finrank ℝ V - 1)
  have A0 : 0 < A := by
    have h1 : 0 < c * cod V * A := by
      have : (0 : ℝ) ≤ Module.finrank ℝ V := Nat.cast_nonneg _
      linarith
    exact (mul_pos_iff_of_pos_left (mul_pos hc k1)).mp h1
  have cL : Continuous fun x : V => c * cod V * (A * log (1 + ‖x‖ ^ 2)) :=
    continuous_const.mul (AnisoCollapsed.student_diff (F := V) (n := 0) A).continuous
  have i : Integrable (fun x : V => exp (-(c * cod V * (A * log (1 + ‖x‖ ^ 2))))) volume := by
    have := AnisoCollapsed.student_int (E := V) (b := c * cod V * A) hA
    simpa only [mul_assoc] using this
  have fin : IsFiniteMeasure (rho fun x : V => c * cod V * (A * log (1 + ‖x‖ ^ 2))) :=
    ⟨lt_top_iff_ne_top.mpr (AnisoCollapsed.rho_fin cL i)⟩
  constructor
  · have p := AnisoCollapsed.prob_prob cL (AnisoCollapsed.rho_fin cL i)
    have me := (AnisoCollapsed.closed_emb (V := V) (0 : Vᗮ)).measurableEmbedding
    refine ⟨(AnisoIso.prob fun x : V => c * cod V * (A * log (1 + ‖x‖ ^ 2))).map (emb V ((0 : Vᗮ) : E)),
      (Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).mpr p, fun t => ?_⟩
    refine (lift_iff _ _ r c τ (by simp) t _).mpr ?_
    have h4 := data_law (score_student (V := V) A) r c τ t
    unfold Kernel.Invariant at h4 ⊢
    rw [AnisoIso.prob, Measure.bind_smul, h4]
    exact Kernel.aemeasurable _
  · intro μ _ inv
    have h3 := carried (score_student (V := V) A) LipschitzWith.id.neg.locallyLipschitz r c τ hc (m := 0) (b := c * A)
      ((contDiff_norm_sq ℝ).div_const 2) AnisoCollapsed.gauss_grad (fun x => by positivity)
      (fun x => mul_le_mul_of_nonneg_left (AnisoCollapsed.student_bound A0.le x) hc.le) hk μ inv
    filter_upwards [h3] with z hz
    exact ⟨hz.1, neg_eq_zero.mp hz.2⟩

/-- For every `k ≥ 4`, `c > 0` and `r ≠ 0` there are `A` and `τ` that satisfy the conditions of `student_collapse`. -/
theorem student_params {c r : ℝ} (hc : 0 < c) (hr : r ≠ 0) {k : ℕ} (h4 : 4 ≤ k) :
    ∃ A τ : ℝ, (k : ℝ) < 2 * (c * ((k - 1 : ℕ) : ℝ) * A) ∧ c * A < AnisoTransverse.rate c τ r * (k - 3) := by
  obtain ⟨A, τ, h1, h2⟩ := AnisoCollapsed.example_params hc h4
  refine ⟨A, τ / r, h1, ?_⟩
  have e : AnisoTransverse.rate c (τ / r) r = AnisoTransverse.rate c τ 1 := by
    unfold AnisoTransverse.rate
    field_simp
  rwa [e]

/-- The hypotheses of `res:collapse`(i) and `prop:collapse`(iii) can hold together, for every `c > 0`, `r ≠ 0` and `k ≥ 4`. -/
theorem example_limit {c r : ℝ} (hc : 0 < c) (hr : r ≠ 0) (h4 : 4 ≤ Module.finrank ℝ V) :
    ∃ A τ : ℝ, (∃ μ : Measure (Phase E), IsProbabilityMeasure μ ∧
      ∀ t, (PE (score_student (V := V) A).lip LipschitzWith.id.neg.locallyLipschitz r c τ t).Invariant μ) ∧
    ∀ μ : Measure (Phase E), IsProbabilityMeasure μ →
      (∀ t, (PE (score_student (V := V) A).lip LipschitzWith.id.neg.locallyLipschitz r c τ t).Invariant μ) →
      ∀ᵐ z ∂μ, (z.2 : E) ∈ V ∧ Vᗮ.orthogonalProjectionOnto z.1 = 0 := by
  obtain ⟨A, τ, h1, h2⟩ := student_params hc hr h4
  exact ⟨A, τ, student_collapse hc h4 h1 h2⟩

end RTS.ExAnisoLimit
