import RTS.Collapse.LowRankNoise.TransverseCollapse

/-!
# Every stationary law of the limit is carried by `𝓜` (paper: `res:collapse`)
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoCarried

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso AnisoModes
  AnisoTransverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

theorem bump : ∃ θ : E → ℝ, ContDiff ℝ 3 θ ∧ (∀ x, 0 ≤ θ x) ∧ (∀ x, θ x ≤ 1) ∧ (∀ x, ‖x‖ ≤ 1 → θ x = 1) ∧
    (∀ x, 2 ≤ ‖x‖ → θ x = 0) ∧ ∃ C, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ θ x‖ ≤ C := by
  let b : ContDiffBump (0 : E) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 : ContDiff ℝ 3 (b : E → ℝ) := b.contDiff
  obtain ⟨C, hC⟩ := (h1.continuous_fderiv three_ne_zero).bounded_above_of_compact_support (b.hasCompactSupport.fderiv ℝ)
  refine ⟨b, h1, fun x => b.nonneg, fun x => b.le_one, fun x hx => ?_, fun x hx => ?_, C,
    (norm_nonneg _).trans (hC 0), hC⟩
  · exact b.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hx)
  · exact b.zero_of_le_dist (by rw [dist_zero_right]; exact hx)

/-- A cutoff of a function of the direction that does not change it near the unit sphere. -/
noncomputable def dcut (θ G : E → ℝ) (u : E) : ℝ := G u * θ ((1 / 2 : ℝ) • u)

theorem contDiff_dcut {θ G : E → ℝ} (h : ContDiff ℝ 3 θ) (hG : ContDiff ℝ 3 G) : ContDiff ℝ 3 (dcut θ G) :=
  hG.mul (h.comp (contDiff_id.const_smul _))

theorem dcut_near {θ : E → ℝ} (h : ∀ x, ‖x‖ ≤ 1 → θ x = 1) (G : E → ℝ) (u : Dir E) : dcut θ G =ᶠ[𝓝 (u : E)] G := by
  have hb : Metric.ball (0 : E) 2 ∈ 𝓝 (u : E) :=
    Metric.isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff, norm_dir]; norm_num)
  filter_upwards [hb] with v hv
  rw [mem_ball_zero_iff] at hv
  rw [dcut, h, mul_one]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith

theorem dcut_zero {θ : E → ℝ} (h : ∀ x, 2 ≤ ‖x‖ → θ x = 0) (G : E → ℝ) {u : E} (hu : 4 < ‖u‖) : dcut θ G u = 0 := by
  rw [dcut, h, mul_zero]
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith

/-- The test functions `η(x) G(u)`. -/
theorem cpt_dcut {θ η : E → ℝ} (h : ∀ x, 2 ≤ ‖x‖ → θ x = 0) (hη : HasCompactSupport η) (G : E → ℝ) :
    HasCompactSupport fun z : E × E => η z.1 * dcut θ G z.2 := by
  refine HasCompactSupport.intro (hη.isCompact.prod (isCompact_closedBall (0 : E) 4)) fun z hz => ?_
  rw [Set.mem_prod, mem_closedBall_zero_iff, not_and_or, not_le] at hz
  rcases hz with hz | hz
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  · rw [dcut_zero h G hz, mul_zero]

theorem cpt_scale {θ : E → ℝ} (h : ∀ x, 2 ≤ ‖x‖ → θ x = 0) {ρ : ℝ} (hρ : 0 < ρ) (g : E → ℝ) :
    HasCompactSupport fun x => θ (ρ • x) * g x := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : E) (2 / ρ)) fun x hx => ?_
  rw [mem_closedBall_zero_iff, not_le, div_lt_iff₀ hρ] at hx
  rw [h, zero_mul]
  rw [norm_smul, Real.norm_of_nonneg hρ.le]; linarith

variable [MeasurableSpace E] [BorelSpace E]

theorem integrable_gen {lam c τ : ℝ} {s : E → E} {K : E → E →L[ℝ] E} (hs : Continuous s) (hK : Continuous K)
    {f : E × E → ℝ} (hf : ContDiff ℝ 2 f) (cf : HasCompactSupport f) (μ : Measure (Phase E)) [IsFiniteMeasure μ] :
    Integrable (fun z => gen lam c τ s K f (up z)) μ :=
  ((continuous_gen lam c τ hs hK hf).comp continuous_up).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (closed_up.isCompact_preimage cf.isCompact) fun _ hz => gen_zero lam c τ s K hz)

/-- The pointwise lower bound for the generator on the truncated weight. -/
theorem gen_lower {lam c τ r : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ 2 + 2 * lam) (sd : V → V) {Ln : Vᗮ → ℝ}
    (hn : ContDiff ℝ 3 Ln) {sn : Vᗮ → Vᗮ} (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) {b M C ρ : ℝ}
    (hb : ∀ x, c * ‖sd x‖ ≤ b) (hM : ∀ x, wt V c Ln x ≤ M) {θ : E → ℝ} (t1 : ContDiff ℝ 3 θ) (t2 : ∀ x, 0 ≤ θ x)
    (t4 : ∀ x, ‖x‖ ≤ 1 → θ x = 1) (C0 : 0 ≤ C) (t6 : ∀ x, ‖fderiv ℝ θ x‖ ≤ C) (hρ : 0 < ρ) (z : Phase E) :
    2 * (rate c τ r * (Module.finrank ℝ V - (2 + 2 * lam)) - b) *
        (θ (ρ • z.1) * (wt V c Ln z.1 * ‖Vᗮ.starProjection (z.2 : E)‖ ^ 2)) - ρ * (C * M) ≤
      gen lam c τ (score V sd sn) (fun _ => r • V.starProjection)
        (fun z => (θ (ρ • z.1) * wt V c Ln z.1) * dcut θ (qd V) z.2) (up z) := by
  have w0 : 0 < wt V c Ln z.1 := exp_pos _
  have hη : ContDiff ℝ 2 fun x => θ (ρ • x) * wt V c Ln x :=
    ((t1.comp (contDiff_id.const_smul ρ)).mul (contDiff_wt c hn)).of_le (by norm_num)
  rw [gen_weight lam c τ r sd sn hη ((contDiff_dcut t1 contDiff_qd).of_le (by norm_num)) z (dcut_near t4 (qd V) z.2)]
  have d1 : HasFDerivAt (fun x => θ (ρ • x)) ((fderiv ℝ θ (ρ • z.1)).comp (ρ • ContinuousLinearMap.id ℝ E)) z.1 :=
    ((t1.differentiable three_ne_zero) (ρ • z.1)).hasFDerivAt.comp z.1 ((hasFDerivAt_id z.1).const_smul ρ)
  have d2 : HasFDerivAt (wt V c Ln) (fderiv ℝ (wt V c Ln) z.1) z.1 :=
    (((contDiff_wt c hn).differentiable three_ne_zero) z.1).hasFDerivAt
  have d3 : fderiv ℝ (fun x => θ (ρ • x) * wt V c Ln x) z.1 (z.2 : E) =
      θ (ρ • z.1) * (2 * c * ⟪(sn (Vᗮ.orthogonalProjectionOnto z.1) : E), (z.2 : E)⟫ * wt V c Ln z.1) +
        wt V c Ln z.1 * (ρ * fderiv ℝ θ (ρ • z.1) (z.2 : E)) := by
    have h : fderiv ℝ (fun x => θ (ρ • x) * wt V c Ln x) z.1 = _ := (d1.mul d2).fderiv
    rw [h]
    change θ (ρ • z.1) * fderiv ℝ (wt V c Ln) z.1 (z.2 : E) + wt V c Ln z.1 * fderiv ℝ θ (ρ • z.1) (ρ • (z.2 : E)) = _
    rw [fderiv_wt c (hn.of_le (by norm_num)) gn, map_smul, smul_eq_mul]
  rw [d3]
  obtain ⟨q, hq⟩ : ∃ q, q = qd V (z.2 : E) := ⟨_, rfl⟩
  have q1 : 1 - q = ‖Vᗮ.starProjection (z.2 : E)‖ ^ 2 := by rw [hq]; exact one_sub_qd (norm_dir z.2)
  have q0 : 0 ≤ q := by rw [hq]; exact qd_nonneg _
  have q2 : 0 ≤ 1 - q := by rw [q1]; positivity
  rw [← hq, ← q1]
  have r0 : 0 ≤ rate c τ r := by rw [rate]; positivity
  have a1 : -b ≤ c * ⟪(sd (V.orthogonalProjectionOnto z.1) : E), (z.2 : E)⟫ := by
    have h1 := (abs_le.mp (abs_real_inner_le_norm (sd (V.orthogonalProjectionOnto z.1) : E) (z.2 : E))).1
    rw [norm_dir, mul_one] at h1
    have h2 := hb (V.orthogonalProjectionOnto z.1)
    have h3 : ‖(sd (V.orthogonalProjectionOnto z.1) : E)‖ = ‖sd (V.orthogonalProjectionOnto z.1)‖ := rfl
    rw [h3] at h1
    nlinarith [mul_le_mul_of_nonneg_left h1 hc]
  have a2 : rate c τ r * (Module.finrank ℝ V - (2 + 2 * lam)) ≤
      rate c τ r * (Module.finrank ℝ V - (2 + 2 * lam) * q) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hlam q2]) r0
  have a3 : -(C * M) ≤ wt V c Ln z.1 * fderiv ℝ θ (ρ • z.1) (z.2 : E) * q := by
    have h1 := (fderiv ℝ θ (ρ • z.1)).le_opNorm (z.2 : E)
    rw [norm_dir, mul_one] at h1
    have h2 := (abs_le.mp (h1.trans (t6 _))).1
    have h3 : wt V c Ln z.1 * q ≤ M := by
      calc _ ≤ wt V c Ln z.1 * 1 := mul_le_mul_of_nonneg_left (by linarith) w0.le
        _ ≤ M := by rw [mul_one]; exact hM _
    have h4 : 0 ≤ wt V c Ln z.1 * q := mul_nonneg w0.le q0
    calc -(C * M) ≤ -(C * (wt V c Ln z.1 * q)) := neg_le_neg (mul_le_mul_of_nonneg_left h3 C0)
      _ = (wt V c Ln z.1 * q) * (-C) := by ring
      _ ≤ (wt V c Ln z.1 * q) * fderiv ℝ θ (ρ • z.1) (z.2 : E) := mul_le_mul_of_nonneg_left h2 h4
      _ = _ := by ring
  have a4 : 0 ≤ θ (ρ • z.1) * wt V c Ln z.1 * (1 - q) := mul_nonneg (mul_nonneg (t2 _) w0.le) q2
  have a5 := mul_le_mul_of_nonneg_left (add_le_add a1 a2) a4
  have a6 := mul_le_mul_of_nonneg_left a3 hρ.le
  nlinarith [a5, a6]

/-- `res:collapse`: if the noise dominates the data score, `c sup |s_data| < γ_𝓜 (k - 2 - 2 λ)`, then for every
finite law that the generator annihilates the direction lies in `V` almost surely. -/
theorem carried_dir {lam c τ r : ℝ} (hc : 0 ≤ c) (hlam : 0 ≤ 2 + 2 * lam) {sd : V → V} (hs : Continuous sd)
    {Ln : Vᗮ → ℝ} (hn : ContDiff ℝ 3 Ln) {sn : Vᗮ → Vᗮ} (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) {m b : ℝ}
    (hm : ∀ x, m ≤ Ln x) (hb : ∀ x, c * ‖sd x‖ ≤ b)
    (hk : b < rate c τ r * (Module.finrank ℝ V - (2 + 2 * lam))) {μ : Measure (Phase E)} [IsFiniteMeasure μ]
    (h : ∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f →
      ∫ z, gen lam c τ (score V sd sn) (fun _ => r • V.starProjection) f (up z) ∂μ = 0) :
    ∀ᵐ z ∂μ, (z.2 : E) ∈ V := by
  obtain ⟨θ, t1, t2, t3, t4, t5, C, C0, t6⟩ := bump (E := E)
  obtain ⟨M, hM'⟩ : ∃ M, M = exp (-(2 * c * m)) := ⟨_, rfl⟩
  have hM : ∀ x, wt V c Ln x ≤ M := fun x => by
    rw [hM', wt, exp_le_exp, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (hm _) (by positivity)
  have M0 : 0 ≤ M := by rw [hM']; exact (exp_pos _).le
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 2 * (rate c τ r * (Module.finrank ℝ V - (2 + 2 * lam)) - b) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; linarith
  have cn : Continuous sn := continuous_score (hn.of_le (by norm_num)) gn
  have cs : Continuous (score V sd sn) := by unfold score; fun_prop
  obtain ⟨W, hW⟩ : ∃ W : Phase E → ℝ, W = fun z => wt V c Ln z.1 * ‖Vᗮ.starProjection (z.2 : E)‖ ^ 2 := ⟨_, rfl⟩
  have cw : Continuous (wt V c Ln) := (contDiff_wt c hn).continuous
  have cW : Continuous W := by rw [hW]; fun_prop
  have W0 : ∀ z, 0 ≤ W z := fun z => by rw [hW]; exact mul_nonneg (exp_pos _).le (sq_nonneg _)
  have W1 : ∀ z, W z ≤ M := fun z => by
    have h1 : ‖Vᗮ.starProjection (z.2 : E)‖ ^ 2 ≤ 1 := by
      rw [← one_sub_qd (norm_dir z.2)]; linarith [qd_nonneg (V := V) (z.2 : E)]
    rw [hW]
    calc _ ≤ wt V c Ln z.1 * 1 := mul_le_mul_of_nonneg_left h1 (exp_pos _).le
      _ ≤ M := by rw [mul_one]; exact hM _
  have iW : Integrable W μ := Integrable.of_bound cW.aestronglyMeasurable M
    (.of_forall fun z => by rw [Real.norm_of_nonneg (W0 z)]; exact W1 z)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Phase E → ℝ, F = fun (n : ℕ) z => θ ((1 / ((n : ℝ) + 1)) • z.1) * W z :=
    ⟨_, rfl⟩
  have ct := t1.continuous
  have cF : ∀ n, Continuous (F n) := fun n => by rw [hF]; fun_prop
  have F1 : ∀ n z, ‖F n z‖ ≤ M := fun n z => by
    rw [hF]
    beta_reduce
    rw [Real.norm_of_nonneg (mul_nonneg (t2 _) (W0 z))]
    calc _ ≤ 1 * W z := mul_le_mul_of_nonneg_right (t3 _) (W0 z)
      _ ≤ M := by rw [one_mul]; exact W1 z
  have iF : ∀ n, Integrable (F n) μ := fun n =>
    Integrable.of_bound (cF n).aestronglyMeasurable M (.of_forall (F1 n))
  have b1 : ∀ n : ℕ, δ * ∫ z, F n z ∂μ ≤ (1 / ((n : ℝ) + 1)) * (C * M * μ.real Set.univ) := fun n => by
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 1 / ((n : ℝ) + 1) := ⟨_, rfl⟩
    have ρ0 : 0 < ρ := by rw [hρ]; positivity
    have hf : ContDiff ℝ 3 fun z : E × E => (θ (ρ • z.1) * wt V c Ln z.1) * dcut θ (qd V) z.2 :=
      (((t1.comp (contDiff_id.const_smul ρ)).mul (contDiff_wt c hn)).comp contDiff_fst).mul
        ((contDiff_dcut t1 contDiff_qd).comp contDiff_snd)
    have kf : HasCompactSupport fun z : E × E => (θ (ρ • z.1) * wt V c Ln z.1) * dcut θ (qd V) z.2 :=
      cpt_dcut t5 (cpt_scale t5 ρ0 _) _
    have i1 := integrable_gen (lam := lam) (c := c) (τ := τ) cs (continuous_const (y := r • V.starProjection))
      (hf.of_le (by norm_num)) kf μ
    have h1 : ∫ z, (δ * F n z - ρ * (C * M)) ∂μ ≤ ∫ z, gen lam c τ (score V sd sn) (fun _ => r • V.starProjection)
        (fun z => (θ (ρ • z.1) * wt V c Ln z.1) * dcut θ (qd V) z.2) (up z) ∂μ :=
      integral_mono (((iF n).const_mul δ).sub (integrable_const _)) i1 fun z => by
        have e1 : F n z = θ (ρ • z.1) * (wt V c Ln z.1 * ‖Vᗮ.starProjection (z.2 : E)‖ ^ 2) := by rw [hF, hW, hρ]
        rw [hδ, e1]
        exact gen_lower hc hlam sd hn gn hb hM t1 t2 t4 C0 t6 ρ0 z
    rw [h _ hf kf, integral_sub ((iF n).const_mul δ) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul] at h1
    rw [← hρ]; linarith
  have t : Tendsto (fun n => ∫ z, F n z ∂μ) atTop (𝓝 (∫ z, W z ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => (cF n).aestronglyMeasurable)
      (integrable_const M) (fun n => .of_forall (F1 n)) (.of_forall fun z => ?_)
    have h1 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) • z.1) atTop (𝓝 ((0 : ℝ) • z.1)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.smul_const _
    have h2 := (ct.tendsto ((0 : ℝ) • z.1)).comp h1
    have h3 : θ ((0 : ℝ) • z.1) = 1 := t4 _ (by rw [zero_smul, norm_zero]; exact zero_le_one)
    rw [h3] at h2
    have h4 := h2.mul_const (W z)
    rw [one_mul] at h4
    rw [hF]; exact h4
  have t' : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) * (C * M * μ.real Set.univ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (C * M * μ.real Set.univ)
  have le0 : δ * ∫ z, W z ∂μ ≤ 0 := le_of_tendsto_of_tendsto' (t.const_mul δ) t' b1
  have e0 : ∫ z, W z ∂μ = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right le0 δ0) (integral_nonneg W0)
  filter_upwards [(integral_eq_zero_iff_of_nonneg W0 iW).mp e0] with z hz
  rw [hW] at hz
  have h1 : ‖Vᗮ.starProjection (z.2 : E)‖ ^ 2 = 0 := (mul_eq_zero.mp hz).resolve_left (exp_pos _).ne'
  have h2 : Vᗮ.starProjection (z.2 : E) = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)
  have h3 := Submodule.starProjection_add_starProjection_orthogonal (K := V) (z.2 : E)
  rw [h2, add_zero] at h3
  rw [← h3]; exact (V.orthogonalProjectionOnto _).2

/-- An annihilated law that lives on directions in `V` lives on positions with vanishing null score. -/
theorem carried_null {lam c τ r : ℝ} (hc : c ≠ 0) {sd : V → V} (hs : Continuous sd) {sn : Vᗮ → Vᗮ}
    (hn : Continuous sn) {μ : Measure (Phase E)} [IsFiniteMeasure μ] (hd : ∀ᵐ z ∂μ, (z.2 : E) ∈ V)
    (h : ∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f →
      ∫ z, gen lam c τ (score V sd sn) (fun _ => r • V.starProjection) f (up z) ∂μ = 0) :
    ∀ᵐ z ∂μ, sn (Vᗮ.orthogonalProjectionOnto z.1) = 0 := by
  obtain ⟨θ, t1, t2, t3, t4, t5, -⟩ := bump (E := E)
  let b := stdOrthonormalBasis ℝ Vᗮ
  have key : ∀ i, ∀ᵐ z ∂μ, ⟪(sn (Vᗮ.orthogonalProjectionOnto z.1) : E), (b i : E)⟫ = 0 := fun i => by
    have cF : Continuous fun x : E => ⟪(sn (Vᗮ.orthogonalProjectionOnto x) : E), (b i : E)⟫ := by fun_prop
    have h1 : ∀ᵐ x ∂μ.map Prod.fst, ⟪(sn (Vᗮ.orthogonalProjectionOnto x) : E), (b i : E)⟫ = 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero cF.locallyIntegrable fun g hg kg => ?_
      have cgF : Continuous fun x : E => g x • ⟪(sn (Vᗮ.orthogonalProjectionOnto x) : E), (b i : E)⟫ :=
        hg.continuous.smul cF
      rw [integral_map measurable_fst.aemeasurable cgF.aestronglyMeasurable]
      have g3 : ContDiff ℝ 3 g := hg.of_le (WithTop.coe_le_coe.mpr (le_top : (3 : ℕ∞) ≤ ⊤))
      have l3 : ContDiff ℝ 3 fun u : E => ⟪u, (b i : E)⟫ := contDiff_id.inner ℝ contDiff_const
      have hf : ContDiff ℝ 3 fun z : E × E => g z.1 * dcut θ (fun u => ⟪u, (b i : E)⟫) z.2 :=
        (g3.comp contDiff_fst).mul ((contDiff_dcut t1 l3).comp contDiff_snd)
      have h2 := h _ hf (cpt_dcut t5 kg _)
      have e : (fun z : Phase E => gen lam c τ (score V sd sn) (fun _ => r • V.starProjection)
          (fun z : E × E => g z.1 * dcut θ (fun u => ⟪u, (b i : E)⟫) z.2) (up z)) =ᵐ[μ]
          fun z => c * (g z.1 • ⟪(sn (Vᗮ.orthogonalProjectionOnto z.1) : E), (b i : E)⟫) := by
        filter_upwards [hd] with z hz
        have n1 := dcut_near t4 (fun u : E => ⟪u, (b i : E)⟫) z.2
        have h3 : ⟪(z.2 : E), (b i : E)⟫ = 0 := Submodule.inner_right_of_mem_orthogonal hz (b i).2
        have h4 : ⟪score V sd sn z.1, (b i : E)⟫ = ⟪(sn (Vᗮ.orthogonalProjectionOnto z.1) : E), (b i : E)⟫ := by
          rw [score, inner_add_left, Submodule.inner_right_of_mem_orthogonal (sd _).2 (b i).2, zero_add]
        rw [gen_prod (V := V) _ _ _ _ _ (g3.of_le (by norm_num)) ((contDiff_dcut t1 l3).of_le (by norm_num)),
          vg_congr _ _ _ _ _ n1, n1.eq_of_nhds, vg_U _ _ _ _ _ _ (b i).2, h3, h4, smul_eq_mul]
        ring
      rw [integral_congr_ae e, integral_const_mul] at h2
      exact (mul_eq_zero.mp h2).resolve_left hc
    exact ae_of_ae_map measurable_fst.aemeasurable h1
  filter_upwards [ae_all_iff.mpr key] with z hz
  rw [← b.sum_repr' (sn (Vᗮ.orthogonalProjectionOnto z.1))]
  refine sum_eq_zero fun i _ => ?_
  have h5 : ⟪b i, sn (Vᗮ.orthogonalProjectionOnto z.1)⟫ = 0 := by
    rw [real_inner_comm]; exact hz i
  rw [h5, zero_smul]

/-- `res:collapse`: if `c sup |s_data| < γ_𝓜 (k - 2 - 2 λ)`, every finite law that the generator annihilates is
carried by `𝓜`. No linearization is involved. -/
theorem collapse {lam c τ r : ℝ} (hc : 0 < c) (hlam : 0 ≤ 2 + 2 * lam) {sd : V → V} (hs : Continuous sd)
    {Ln : Vᗮ → ℝ} (hn : ContDiff ℝ 3 Ln) {sn : Vᗮ → Vᗮ} (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) {m b : ℝ}
    (hm : ∀ x, m ≤ Ln x) (hb : ∀ x, c * ‖sd x‖ ≤ b)
    (hk : b < rate c τ r * (Module.finrank ℝ V - (2 + 2 * lam))) {μ : Measure (Phase E)} [IsFiniteMeasure μ]
    (h : ∀ f : E × E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f →
      ∫ z, gen lam c τ (score V sd sn) (fun _ => r • V.starProjection) f (up z) ∂μ = 0) :
    ∀ᵐ z ∂μ, z ∈ man V sn := by
  have h1 := carried_dir hc.le hlam hs hn gn hm hb hk h
  filter_upwards [h1, carried_null hc.ne' hs (continuous_score (hn.of_le (by norm_num)) gn) h1 h] with z h2 h3
  exact ⟨h2, h3⟩

/-- `res:collapse`: under the same condition every weak limit of stationary laws of the chain, as the step size
tends to zero, is carried by `𝓜`. The kick map is any one of shear `λ`; the exact kick has `λ = 1/2`. -/
theorem collapse_limit {lam c τ r : ℝ} (hc : 0 < c) (hlam : 0 ≤ 2 + 2 * lam) {sd : V → V} (hs : Continuous sd)
    {Ln : Vᗮ → ℝ} (hn : ContDiff ℝ 3 Ln) {sn : Vᗮ → Vᗮ} (gn : ∀ x w, fderiv ℝ Ln x w = -⟪sn x, w⟫) {m b : ℝ}
    (hm : ∀ x, m ≤ Ln x) (hb : ∀ x, c * ‖sd x‖ ≤ b)
    (hk : b < rate c τ r * (Module.finrank ℝ V - (2 + 2 * lam)))
    {κ : E → Dir E → Dir E} (mκ : Measurable fun p : E × Dir E => κ p.1 p.2) (hκ : IsShear lam κ)
    {ι : Type*} {l : Filter ι} [NeBot l] {h : ι → ℝ} (h0 : ∀ᶠ i in l, 0 < h i) (hl : Tendsto h l (𝓝 0))
    {μ : ι → ProbabilityMeasure (Phase E)} {ν : ProbabilityMeasure (Phase E)}
    (st : ∀ᶠ i in l, Stat (step κ (score V sd sn) (fun _ => r • V.starProjection) c τ (h i))
      (μ i : Measure (Phase E))) (lim : Tendsto μ l (𝓝 ν)) :
    ∀ᵐ z ∂(ν : Measure (Phase E)), z ∈ man V sn := by
  have cn : Continuous sn := continuous_score (hn.of_le (by norm_num)) gn
  have cs : Continuous (score V sd sn) := by unfold score; fun_prop
  exact collapse hc hlam hs hn gn hm hb hk fun f hf kf =>
    weak_limit mκ hκ cs continuous_const c τ h0 hl st lim hf kf

end RTS.AnisoCarried
