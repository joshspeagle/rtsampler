import RTS.Collapse.LimitProcess.LimitInvariantLaws
import RTS.Collapse.LowRankNoise.CollapsedLaw

/-!
# The low-rank manifold under the limit semigroup (paper: `prop:collapse`, `res:collapse`)

`P_t` is the limit semigroup on `Phase E` of the chain with noise matrix `r P_V`, `Q_t` the limit semigroup on `Phase V` of the
chain with noise matrix `r I` and the score of the data factor.

* `restrict`: `P_t(ι z, ·)` is the image of `Q_t(z, ·)` under the inclusion `ι`, so `P_t` leaves the manifold invariant.
* `lift_iff`: a law on `Phase V` is invariant under `Q_t` if and only if its image is invariant under `P_t`.
* `data_law`: `π_data^{c (k-1)} ⊗ Unif` is invariant under every `Q_t`, and `data_unique`: it is the only invariant probability law
  with a `C²` density.
* `carried`: under the noise condition of `AnisoCarried.collapse` every finite invariant law of `P_t` is carried by the manifold.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal ContDiff

set_option linter.unusedSectionVars false

namespace RTS.AnisoLimitCollapse

open Sampler FlowMap FlowInvariance AnisoKick AnisoGenerator AnisoCompare AnisoScheme AnisoChains AnisoSemigroup AnisoKernel AnisoPlain
  AnisoInvariance AnisoProcess AnisoCollapse AnisoLimitLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {V : Submodule ℝ E}

theorem emb_lip (x₀ : E) (z z' : Phase V) : ‖em (emb V x₀ z) - em (emb V x₀ z')‖ = ‖em z - em z'‖ := by
  have e1 : em (emb V x₀ z) - em (emb V x₀ z') = J (up (emb V x₀ z) - up (emb V x₀ z')) := (map_sub J _ _).symm
  have e2 : em z - em z' = J (up z - up z') := (map_sub J _ _).symm
  have h : ‖em (emb V x₀ z) - em (emb V x₀ z')‖ ^ 2 = ‖em z - em z'‖ ^ 2 := by
    rw [e1, e2, nJ, nJ]
    have a1 : (up (emb V x₀ z) - up (emb V x₀ z')).1 = ((z.1 - z'.1 : V) : E) := by
      change (x₀ + (z.1 : E)) - (x₀ + (z'.1 : E)) = _
      rw [add_sub_add_left_eq_sub]; rfl
    have a2 : (up (emb V x₀ z) - up (emb V x₀ z')).2 = (((z.2 : V) - (z'.2 : V) : V) : E) := rfl
    rw [a1, a2, Submodule.coe_norm, Submodule.coe_norm]
    rfl
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem cls_emb (x₀ : E) {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Cls φ B₀) : Cls (fun z : Phase V => φ (emb V x₀ z)) B₀ := by
  refine ⟨fun z => hφ.bd _, fun R => ?_⟩
  obtain ⟨L, L0, hL⟩ := hφ.lip (‖x₀‖ + R)
  have n : ∀ z : Phase V, ‖z.1‖ ≤ R → ‖(emb V x₀ z).1‖ ≤ ‖x₀‖ + R := fun z hz => (norm_add_le _ _).trans (by gcongr; exact hz)
  refine ⟨L, L0, fun z z' hz hz' => ?_⟩
  have h1 := hL (emb V x₀ z) (emb V x₀ z') (n z hz) (n z' hz')
  rwa [emb_lip] at h1

section semigroup

variable {sd : V → V} {sn : Vᗮ → Vᗮ} (hd : LocallyLipschitz sd) (hn : LocallyLipschitz sn) (r c τ : ℝ) {x₀ : Vᗮ}

theorem ll_score (hd : LocallyLipschitz sd) (hn : LocallyLipschitz sn) : LocallyLipschitz (score V sd sn) := by
  have a1 : LocallyLipschitz fun x : E => sd (V.orthogonalProjectionOnto x) := hd.comp V.orthogonalProjectionOnto.lipschitz.locallyLipschitz
  have a2 : LocallyLipschitz fun x : E => sn (Vᗮ.orthogonalProjectionOnto x) :=
    hn.comp Vᗮ.orthogonalProjectionOnto.lipschitz.locallyLipschitz
  have h1 : ContDiff ℝ 1 fun q : V × Vᗮ => (q.1 : E) + (q.2 : E) :=
    (V.subtypeL.contDiff.comp contDiff_fst).add (Vᗮ.subtypeL.contDiff.comp contDiff_snd)
  exact h1.locallyLipschitz.comp (a1.prodMk a2)

/-- The limit semigroup on `Phase E` of the chain with noise matrix `r P_V`. -/
noncomputable def PE (t : ℝ≥0) : Kernel (Phase E) (Phase E) :=
  P measurable_KK shear_KK c τ ((ll_score hd hn).comp lfst) ((LocallyLipschitz.const (r • V.starProjection)).comp lfst) t

/-- The limit semigroup on `Phase V` of the chain with the data score and noise matrix `r I`. -/
noncomputable def QV (t : ℝ≥0) : Kernel (Phase V) (Phase V) :=
  P measurable_KK shear_KK c τ (hd.comp lfst) ((LocallyLipschitz.const (r • ContinuousLinearMap.id ℝ V)).comp lfst) t

instance (t : ℝ≥0) : IsMarkovKernel (PE hd hn r c τ t) := by unfold PE; infer_instance

instance (t : ℝ≥0) : IsMarkovKernel (QV hd r c τ t) := by unfold QV; infer_instance

theorem op_emb (hd : LocallyLipschitz sd) (h0 : sn x₀ = 0) (h : ℝ) {φ : Phase E → ℝ} (hφ : Measurable φ) (z : Phase V) :
    Op (stdGaussian E) (stepG KK (fun p => score V sd sn p.1) (fun _ => r • V.starProjection) c τ h) φ (emb V x₀ z) =
      Op (stdGaussian V) (stepG KK (fun p => sd p.1) (fun _ => r • ContinuousLinearMap.id ℝ V) c τ h) (fun z => φ (emb V x₀ z)) z := by
  have e : ∀ ζ : E, stepG KK (fun p => score V sd sn p.1) (fun _ => r • V.starProjection) c τ h (emb V x₀ z) ζ =
      emb V x₀ (stepG KK (fun p => sd p.1) (fun _ => r • ContinuousLinearMap.id ℝ V) c τ h z (V.orthogonalProjectionOnto ζ)) :=
    fun ζ => step_emb h0 r c τ h z ζ
  unfold Op
  simp only [e]
  have m1 : Measurable fun ζ : V => stepG KK (fun p => sd p.1) (fun _ => r • ContinuousLinearMap.id ℝ V) c τ h z ζ :=
    (AnisoStationary.measurable_stepG measurable_KK (hd.continuous.comp continuous_fst) continuous_const c τ h).comp measurable_prodMk_left
  have m : Measurable fun ζ : V => φ (emb V x₀ (stepG KK (fun p => sd p.1) (fun _ => r • ContinuousLinearMap.id ℝ V) c τ h z ζ)) :=
    hφ.comp ((AnisoCollapsed.closed_emb x₀).continuous.measurable.comp m1)
  rw [← gauss_proj (V := V), integral_map V.orthogonalProjectionOnto.continuous.measurable.aemeasurable m.aestronglyMeasurable]

theorem iter_emb (hd : LocallyLipschitz sd) (hn : LocallyLipschitz sn) (h0 : sn x₀ = 0) (h : ℝ) (n : ℕ) :
    ∀ {φ : Phase E → ℝ} {B₀ : ℝ}, Bd φ B₀ → ∀ z : Phase V,
      (Op (stdGaussian E) (stepG KK (fun p => score V sd sn p.1) (fun _ => r • V.starProjection) c τ h))^[n] φ (emb V x₀ z) =
        (Op (stdGaussian V) (stepG KK (fun p => sd p.1) (fun _ => r • ContinuousLinearMap.id ℝ V) c τ h))^[n] (fun z => φ (emb V x₀ z)) z := by
  have ms := AnisoStationary.measurable_stepG (E := E) measurable_KK ((ll_score hd hn).continuous.comp continuous_fst)
    (continuous_const (y := r • V.starProjection)) c τ h
  induction n with
  | zero => intro φ B₀ _ z; rfl
  | succ n ih =>
    intro φ B₀ hφ z
    have h2 : Bd (Op (stdGaussian E) (stepG KK (fun p => score V sd sn p.1) (fun _ => r • V.starProjection) c τ h) φ) B₀ := hφ.op ms
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih h2]
    exact congrFun (congrArg _ (funext fun z => op_emb r c τ hd h0 h hφ.meas z)) z

/-- **`prop:collapse`(i) for the limit semigroup.** From a point of the manifold `P_t` is the image of `Q_t`. -/
theorem restrict (h0 : sn x₀ = 0) (t : ℝ≥0) (z : Phase V) :
    PE hd hn r c τ t (emb V x₀ z) = (QV hd r c τ t z).map (emb V x₀) := by
  have me := (AnisoCollapsed.closed_emb (V := V) x₀).measurableEmbedding
  have : IsProbabilityMeasure ((QV hd r c τ t z).map (emb V x₀)) :=
    (Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).mpr inferInstance
  refine ext_cls fun φ B₀ hφ => ?_
  rw [me.integral_map]
  have h1 := ((plain_reg measurable_KK shear_KK c τ ((ll_score hd hn).comp lfst)
    ((LocallyLipschitz.const (r • V.starProjection)).comp lfst)).spec t.coe_nonneg (emb V x₀ z)).2 φ B₀ hφ
  have h2 := ((plain_reg measurable_KK shear_KK c τ (hd.comp lfst)
    ((LocallyLipschitz.const (r • ContinuousLinearMap.id ℝ V)).comp lfst)).spec t.coe_nonneg z).2 _ B₀ (cls_emb (x₀ : E) hφ)
  exact tendsto_nhds_unique h1 (h2.congr fun k => (iter_emb r c τ hd hn h0 (hk k) (nk t k) hφ.toBd z).symm)

/-- Invariant laws on the manifold are the images of the invariant laws of `Q_t`. -/
theorem lift_iff (h0 : sn x₀ = 0) (t : ℝ≥0) (μ : Measure (Phase V)) :
    (PE hd hn r c τ t).Invariant (μ.map (emb V x₀)) ↔ (QV hd r c τ t).Invariant μ := by
  have me := (AnisoCollapsed.closed_emb (V := V) x₀).measurableEmbedding
  have e : (μ.map (emb V x₀)).bind (PE hd hn r c τ t) = (μ.bind (QV hd r c τ t)).map (emb V x₀) := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.bind_apply hA (Kernel.aemeasurable _), me.lintegral_map, Measure.map_apply me.measurable hA,
      Measure.bind_apply (me.measurable hA) (Kernel.aemeasurable _)]
    refine lintegral_congr fun z => ?_
    rw [restrict hd hn r c τ h0, Measure.map_apply me.measurable hA]
  unfold Kernel.Invariant
  rw [e]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h2 := congrArg (Measure.comap (emb V (x₀ : E))) h
  rwa [me.comap_map, me.comap_map] at h2

end semigroup

/-! ### Invariant laws -/

section laws

variable [Nontrivial V] {Ld : V → ℝ} {sd : V → V} (hd : Score Ld sd) {sn : Vᗮ → Vᗮ} (hn : LocallyLipschitz sn) (r c τ : ℝ) {x₀ : Vᗮ}

/-- **`prop:collapse`(ii).** `π_data^{c (k-1)} ⊗ Unif` is invariant under every `Q_t`. -/
theorem data_law [IsFiniteMeasure (rho fun x => c * cod V * Ld x)] (t : ℝ≥0) :
    (QV hd.lip r c τ t).Invariant (rho fun x => c * cod V * Ld x) :=
  keeps measurable_KK shear_KK c τ hd (LocallyLipschitz.const (r • ContinuousLinearMap.id ℝ V))
    (.inr fun _ => ⟨r ^ 2, AnisoIso.cov_smul_id r⟩) t

theorem data_prob [IsFiniteMeasure (rho fun x => c * cod V * Ld x)] (t : ℝ≥0) :
    (QV hd.lip r c τ t).Invariant (AnisoIso.prob fun x => c * cod V * Ld x) := by
  have h4 := data_law hd r c τ t
  unfold Kernel.Invariant at h4 ⊢
  rw [AnisoIso.prob, Measure.bind_smul, h4]
  exact Kernel.aemeasurable _

/-- **`prop:collapse`(iii).** Among the probability laws with a `C²` density the normalized `π_data^{c (k-1)} ⊗ Unif` is the only
invariant law of `(Q_t)`. -/
theorem data_unique (hk : 2 ≤ Module.finrank ℝ V) (hL : ContDiff ℝ 2 Ld) (hc : c * τ ≠ 0) (hr : r ≠ 0)
    [fin : IsFiniteMeasure (rho fun x => c * cod V * Ld x)] (μ : Measure (Phase V)) :
    (IsProbabilityMeasure μ ∧ (∃ p : V × V → ℝ, ContDiff ℝ 2 p ∧ (∀ z : Phase V, 0 ≤ p (up z)) ∧
      μ = ((volume : Measure V).prod (unif V)).withDensity fun z => ENNReal.ofReal (p (up z))) ∧
      ∀ t, (QV hd.lip r c τ t).Invariant μ) ↔ μ = AnisoIso.prob fun x => c * cod V * Ld x := by
  have key := AnisoRestrict.law_iff (lam := 1 / 2) (β := c * cod V) hc hk hL (score_fderiv hd) (K := fun _ => r • ContinuousLinearMap.id ℝ V)
    continuous_const (a := fun _ => r ^ 2) (fun _ => AnisoIso.cov_smul_id r) (fun _ => by positivity) rfl (measure_ne_top _ _) μ
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine key.mp ⟨h1, h2, fun f hf cf => ?_⟩
    exact annihilated measurable_KK shear_KK c τ (hd.lip.comp lfst)
      ((LocallyLipschitz.const (r • ContinuousLinearMap.id ℝ V)).comp lfst) μ h3
      (hf.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))) cf
  · intro h
    obtain ⟨h1, h2, -⟩ := key.mpr h
    exact ⟨h1, h2, fun t => h ▸ data_prob hd r c τ t⟩

/-- **`res:collapse`(i) for the limit semigroup.** Under strong noise every finite invariant law of `(P_t)` is carried by the
manifold. -/
theorem carried (hc : 0 < c) {Ln : Vᗮ → ℝ} (hLn : ContDiff ℝ 3 Ln) (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) {m b : ℝ}
    (hm : ∀ x, m ≤ Ln x) (hb : ∀ x, c * ‖sd x‖ ≤ b) (hk : b < AnisoTransverse.rate c τ r * (Module.finrank ℝ V - 3))
    (μ : Measure (Phase E)) [IsFiniteMeasure μ] (inv : ∀ t, (PE hd.lip hn r c τ t).Invariant μ) : ∀ᵐ z ∂μ, z ∈ man V sn := by
  refine AnisoCarried.collapse (lam := 1 / 2) hc (by norm_num) hd.lip.continuous hLn gn hm hb (by norm_num at hk ⊢; exact hk) fun f hf cf => ?_
  exact annihilated measurable_KK shear_KK c τ ((ll_score hd.lip hn).comp lfst)
    ((LocallyLipschitz.const (r • V.starProjection)).comp lfst) μ inv hf cf

/-- If the null potential has one critical point `x₀`, then under strong noise the invariant probability laws of `(P_t)` are exactly the
images of the invariant probability laws of `(Q_t)`. -/
theorem laws_iff (hc : 0 < c) {Ln : Vᗮ → ℝ} (hLn : ContDiff ℝ 3 Ln) (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) {m b : ℝ}
    (hm : ∀ x, m ≤ Ln x) (hb : ∀ x, c * ‖sd x‖ ≤ b) (hk : b < AnisoTransverse.rate c τ r * (Module.finrank ℝ V - 3))
    (z0 : sn x₀ = 0) (h0 : ∀ x, sn x = 0 → x = x₀) (μ : Measure (Phase E)) :
    (IsProbabilityMeasure μ ∧ ∀ t, (PE hd.lip hn r c τ t).Invariant μ) ↔
      ∃ μ' : Measure (Phase V), IsProbabilityMeasure μ' ∧ (∀ t, (QV hd.lip r c τ t).Invariant μ') ∧ μ = μ'.map (emb V x₀) := by
  have me := (AnisoCollapsed.closed_emb (V := V) x₀).measurableEmbedding
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨μ', h3, h4⟩ := AnisoCollapsed.law_on h0 (carried hd hn r c τ hc hLn gn hm hb hk μ h2)
    refine ⟨μ', h3, fun t => ?_, h4⟩
    have h5 := h2 t
    rw [h4] at h5
    exact (lift_iff hd.lip hn r c τ z0 t μ').mp h5
  · rintro ⟨μ', h3, h4, rfl⟩
    exact ⟨(Measure.isProbabilityMeasure_map_iff me.measurable.aemeasurable).mpr h3, fun t => (lift_iff hd.lip hn r c τ z0 t μ').mpr (h4 t)⟩

end laws

/-! ### The hypotheses can hold -/

theorem score_of {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : F → ℝ} {s : F → F}
    (hL : ContDiff ℝ 2 L) (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) : Score L s := by
  have e : (fun x => -(gradient L x)) = s := by
    funext x
    refine ext_inner_right ℝ fun w => ?_
    rw [inner_neg_left, gradient, InnerProductSpace.toDual_symm_apply, gr, neg_neg]
  exact e ▸ Score.of_contDiff hL

/-- Data factor proportional to `(1 + |x|²)^{-A}` on `V`, standard Gaussian null factor, `k ≥ 4` and large noise
(`AnisoCollapsed.example_params` gives values of `A` and `τ`): the limit semigroup has an invariant probability law, and every one is carried by
`{x_null = 0, u_null = 0}`. -/
theorem collapse_instance {c τ A : ℝ} (hc : 0 < c) (h4 : 4 ≤ Module.finrank ℝ V)
    (hA : (Module.finrank ℝ V : ℝ) < 2 * (c * ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * A))
    (hk : c * A < AnisoTransverse.rate c τ 1 * (Module.finrank ℝ V - 3)) :
    ∃ (hd : LocallyLipschitz (AnisoCollapsed.student (V := V) A)) (hn : LocallyLipschitz fun x : Vᗮ => -x),
      (∃ μ : Measure (Phase E), IsProbabilityMeasure μ ∧ ∀ t, (PE hd hn 1 c τ t).Invariant μ) ∧
      ∀ μ : Measure (Phase E), IsProbabilityMeasure μ → (∀ t, (PE hd hn 1 c τ t).Invariant μ) →
        ∀ᵐ z ∂μ, (z.2 : E) ∈ V ∧ Vᗮ.orthogonalProjectionOnto z.1 = 0 := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have k1 : (0 : ℝ) < ((Module.finrank ℝ V - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < Module.finrank ℝ V - 1)
  have A0 : 0 < A := by
    have h1 : 0 < c * ((Module.finrank ℝ V - 1 : ℕ) : ℝ) * A := by
      have : (0 : ℝ) ≤ Module.finrank ℝ V := Nat.cast_nonneg _
      linarith
    exact (mul_pos_iff_of_pos_left (mul_pos hc k1)).mp h1
  have hs : Score (fun x : V => A * log (1 + ‖x‖ ^ 2)) (AnisoCollapsed.student (V := V) A) :=
    score_of (AnisoCollapsed.student_diff A) (AnisoCollapsed.student_grad A)
  have hn : LocallyLipschitz fun x : Vᗮ => -x := LipschitzWith.id.neg.locallyLipschitz
  have cL : Continuous fun x : V => c * cod V * (A * log (1 + ‖x‖ ^ 2)) :=
    continuous_const.mul (AnisoCollapsed.student_diff (n := 0) A).continuous
  have i : Integrable (fun x : V => exp (-(c * cod V * (A * log (1 + ‖x‖ ^ 2))))) volume := by
    have := AnisoCollapsed.student_int (E := V) (b := c * cod V * A) hA
    simpa only [mul_assoc] using this
  have fin : IsFiniteMeasure (rho fun x : V => c * cod V * (A * log (1 + ‖x‖ ^ 2))) := ⟨lt_top_iff_ne_top.mpr (AnisoCollapsed.rho_fin cL i)⟩
  have pr := AnisoCollapsed.prob_prob cL (AnisoCollapsed.rho_fin cL i)
  have key := laws_iff hs hn 1 c τ (x₀ := 0) hc ((contDiff_norm_sq ℝ).div_const 2) AnisoCollapsed.gauss_grad (m := 0) (fun x => by positivity)
    (fun x => mul_le_mul_of_nonneg_left (AnisoCollapsed.student_bound A0.le x) hc.le) hk neg_zero fun x hx => neg_eq_zero.mp hx
  refine ⟨hs.lip, hn, ⟨_, (key _).mpr ⟨_, pr, fun t => data_prob hs 1 c τ t, rfl⟩⟩, fun μ h1 h2 => ?_⟩
  filter_upwards [carried hs hn 1 c τ hc ((contDiff_norm_sq ℝ).div_const 2) AnisoCollapsed.gauss_grad (m := 0) (fun x => by positivity)
    (fun x => mul_le_mul_of_nonneg_left (AnisoCollapsed.student_bound A0.le x) hc.le) hk μ h2] with z hz
  exact ⟨hz.1, neg_eq_zero.mp hz.2⟩

end RTS.AnisoLimitCollapse
