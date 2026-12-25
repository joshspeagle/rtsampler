import RTS.Collapse.LimitProcess.UniformPreservingKick
import RTS.Collapse.LimitProcess.GeneratorCovarianceForm
import RTS.Collapse.LimitProcess.DirectionalThermostatLimit

/-!
# A scheme that preserves `π ⊗ Unif` exactly (paper: `thm:aniso`(iii), `prop:directional`(ii))

* `bal`: the exact noise-free flow for time `h`, then an accepted kick along `c τ √h K(x) ζ`.
* `stationary_bal`: this step preserves `ρ = e^{-β L} dx ⊗ Unif`, `β = c (D-1)`, exactly for every `h`.
* `bal_reg`: it is a scheme for the drift of shear `D/2`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

set_option linter.unusedSectionVars false

namespace RTS.AnisoBalance

open Sampler FlowMap FlowInvariance AnisoKick AnisoGenerator AnisoCompare AnisoScheme AnisoChains AnisoSemigroup AnisoKernel AnisoPlain
  AnisoMetro

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

variable (E) in
/-- The law of a Gaussian vector and an independent uniform variable. -/
noncomputable def nu : Measure (E × ℝ) := (stdGaussian E).prod u01

instance : IsProbabilityMeasure (nu E) := by unfold nu; infer_instance

/-- The kick matrix at `x`. -/
noncomputable def Mk (K : E → E →L[ℝ] E) (c τ h : ℝ) (x : E) : E →L[ℝ] E := (c * τ * √h) • K x

/-- Exact flow for time `h`, then an accepted kick along `c τ √h K(x) ζ`. -/
noncomputable def bal (s : E → E) (K : E → E →L[ℝ] E) (c τ h : ℝ) (z : Phase E) (ω : E × ℝ) : Phase E :=
  ((flow (fun x => c • s x) h z).1, akick (Mk K c τ h (flow (fun x => c • s x) h z).1 ω.1) (flow (fun x => c • s x) h z).2 ω.2)

/-- The accepted kick without the flow. -/
noncomputable def kstep (K : E → E →L[ℝ] E) (c τ h : ℝ) (z : Phase E) (ω : E × ℝ) : Phase E :=
  (z.1, akick (Mk K c τ h z.1 ω.1) z.2 ω.2)

theorem measurable_kstep {K : E → E →L[ℝ] E} (hK : Continuous K) (c τ h : ℝ) :
    Measurable fun p : Phase E × (E × ℝ) => kstep K c τ h p.1 p.2 := by
  have c1 : Continuous fun p : Phase E × (E × ℝ) => Mk K c τ h p.1.1 p.2.1 := by
    have h1 : Continuous fun p : Phase E × (E × ℝ) => K p.1.1 := hK.comp (continuous_fst.comp continuous_fst)
    exact (h1.clm_apply (continuous_fst.comp continuous_snd)).const_smul (c * τ * √h)
  have m1 : Measurable fun p : Phase E × (E × ℝ) => ((Mk K c τ h p.1.1 p.2.1, p.1.2), p.2.2) :=
    (c1.measurable.prodMk (measurable_snd.comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd)
  have m2 : Measurable fun p : Phase E × (E × ℝ) => akick (Mk K c τ h p.1.1 p.2.1) p.1.2 p.2.2 := by
    have h2 := (measurable_akick (E := E)).comp m1
    simpa only [Function.comp_def] using h2
  exact (measurable_fst.comp measurable_fst).prodMk m2

theorem bal_eq (s : E → E) (K : E → E →L[ℝ] E) (c τ h : ℝ) (z : Phase E) (ω : E × ℝ) :
    bal s K c τ h z ω = kstep K c τ h (flow (fun x => c • s x) h z) ω := rfl

theorem ll_smul {s : E → E} (hs : LocallyLipschitz s) (c : ℝ) : LocallyLipschitz fun x => c • s x :=
  (contDiff_const_smul c : ContDiff ℝ 1 fun x : E => c • x).locallyLipschitz.comp hs

theorem measurable_bal {s : E → E} (hs : LocallyLipschitz s) {K : E → E →L[ℝ] E} (hK : Continuous K) (c τ h : ℝ) :
    Measurable fun p : Phase E × (E × ℝ) => bal s K c τ h p.1 p.2 := by
  have h1 := (measurable_kstep hK c τ h).comp
    (((measurable_flow_right (ll_smul hs c) h).comp measurable_fst).prodMk (measurable_snd (α := Phase E) (β := E × ℝ)))
  simp only [bal_eq]
  simpa only [Function.comp_def] using h1

/-- **Exact invariance.** -/
theorem stationary_bal [Nontrivial E] {L : E → ℝ} {s : E → E} (hs : Score L s) {K : E → E →L[ℝ] E} (hK : Continuous K) (c τ h : ℝ) :
    Stationary (nu E) (bal s K c τ h) (rho fun x => c * cod E * L x) := by
  have fl := flow_score_rho hs c h
  have mk := measurable_kstep hK c τ h
  have mb := measurable_bal hs.lip hK c τ h
  unfold Stationary
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have m1 : Measurable fun p : Phase E × (E × ℝ) => f (kstep K c τ h p.1 p.2) := hf.comp mk
  have m2 : Measurable fun z : Phase E => ∫⁻ ω, f (kstep K c τ h z ω) ∂nu E := m1.lintegral_prod_right'
  have m3 : Measurable fun p : Phase E × (E × ℝ) => f (bal s K c τ h p.1 p.2) := hf.comp mb
  rw [lintegral_map hf mb, lintegral_prod _ m3.aemeasurable]
  have e1 : ∀ z, ∫⁻ ω, f (bal s K c τ h z ω) ∂nu E = (fun z => ∫⁻ ω, f (kstep K c τ h z ω) ∂nu E) (flow (fun x => c • s x) h z) :=
    fun z => rfl
  simp only [e1]
  rw [fl.lintegral_comp m2]
  unfold rho
  rw [lintegral_prod _ m2.aemeasurable, lintegral_prod _ hf.aemeasurable]
  refine lintegral_congr fun x => ?_
  have m4 : Measurable fun u : Dir E => f (x, u) := hf.comp measurable_prodMk_left
  rw [← balance (Mk K c τ h x) m4]
  refine lintegral_congr fun u => ?_
  unfold nu
  exact lintegral_prod _ (m1.comp measurable_prodMk_left).aemeasurable

/-! ### The balanced step is a scheme -/

/-- The flow for a short time. -/
theorem flow_local {F : E → E} (hF : LocallyLipschitz F) (R : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (h : ℝ) (z : Phase E), 0 < h → h ≤ 1 → ‖z.1‖ ≤ R →
    ‖up (flow F h z) - up z - h • field F (up z)‖ ≤ C * h ^ 2 ∧ ‖up (flow F h z) - up z‖ ≤ C * h := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (E × E), Q = Metric.closedBall (0 : E) (R + 1) ×ˢ Metric.closedBall (0 : E) 1 := ⟨_, rfl⟩
  have cQ : IsCompact Q := hQ ▸ (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have lF := locallyLipschitz_field hF
  obtain ⟨A', hA'⟩ := cQ.exists_bound_of_continuousOn lF.continuous.continuousOn
  obtain ⟨A, hA⟩ : ∃ A, A = max A' 0 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := hA ▸ le_max_right _ _
  have bA : ∀ p ∈ Q, ‖field F p‖ ≤ A := fun p hp => (hA' p hp).trans (hA ▸ le_max_left _ _)
  obtain ⟨ℓ, hℓ⟩ := (lF.locallyLipschitzOn (s := Q)).exists_lipschitzOnWith_of_compact cQ
  refine ⟨A + ℓ * A, by positivity, fun h z h0 h1 hz => ?_⟩
  have q : ∀ t ∈ Set.Icc 0 h, up (flow F t z) ∈ Q := fun t ht => by
    rw [hQ]
    refine ⟨?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      have h2 := norm_flow_le hF t z
      rw [abs_of_nonneg ht.1] at h2
      exact h2.trans (by linarith [ht.2])
    · rw [mem_closedBall_zero_iff]; exact (norm_dir _).le
  have f0 : up (flow F 0 z) = up z := by rw [flow_zero hF]
  have d : ∀ t, HasDerivAt (fun t => up (flow F t z)) (field F (up (flow F t z))) t := fun t => (isRay_flow hF z).emb t
  have b1 : ∀ t ∈ Set.Icc 0 h, ‖up (flow F t z) - up z‖ ≤ A * t := fun t ht => by
    have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => up (flow F t z)) (C := A) (a := 0) (b := h)
      (fun t _ => (d t).hasDerivWithinAt) (fun t ht => bA _ (q t ⟨ht.1, ht.2.le⟩)) t ht
    simpa only [f0, sub_zero] using h2
  have d2 : ∀ t, HasDerivAt (fun t => up (flow F t z) - t • field F (up z)) (field F (up (flow F t z)) - field F (up z)) t := fun t => by
    have h2 := (hasDerivAt_id t).smul_const (field F (up z))
    rw [one_smul] at h2
    exact (d t).sub h2
  have b2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun t => up (flow F t z) - t • field F (up z)) (C := ℓ * (A * h))
    (a := 0) (b := h) (fun t _ => (d2 t).hasDerivWithinAt) (fun t ht => by
      have h3 := hℓ.dist_le_mul _ (q t ⟨ht.1, ht.2.le⟩) _ (q 0 ⟨le_rfl, h0.le⟩)
      rw [f0, dist_eq_norm, dist_eq_norm] at h3
      have h4 : A * t ≤ A * h := by gcongr; exact ht.2.le
      exact h3.trans (mul_le_mul_of_nonneg_left ((b1 t ⟨ht.1, ht.2.le⟩).trans h4) ℓ.coe_nonneg)) h ⟨h0.le, le_rfl⟩
  have b3 := b1 h ⟨h0.le, le_rfl⟩
  have t1 : 0 ≤ (ℓ : ℝ) * A := by positivity
  constructor
  · have e : up (flow F h z) - up z - h • field F (up z) =
        (fun t => up (flow F t z) - t • field F (up z)) h - (fun t => up (flow F t z) - t • field F (up z)) 0 := by
      simp only [f0, zero_smul, sub_zero]; abel
    rw [e]
    refine b2.trans ?_
    nlinarith [mul_nonneg A0 (sq_nonneg h)]
  · nlinarith [mul_nonneg t1 h0.le]

/-- The mean of the second-order part of a Gaussian kick. -/
theorem mean_quad_clm (lam : ℝ) (M : E →L[ℝ] E) {v : E} (hv : ‖v‖ = 1) :
    Integrable (fun ζ => quad lam v (M ζ)) (stdGaussian E) ∧
      ∫ ζ, quad lam v (M ζ) ∂stdGaussian E = ∑ j, quad lam v (M (stdOrthonormalBasis ℝ E j)) := by
  obtain ⟨h1, h2⟩ := mean_drB lam 1 1 (fun _ => (0 : E)) (fun _ => M) (p := ((0 : E), v)) hv
  have p0 : proj v 0 = 0 := by simp [proj]
  have h3 := (ContinuousLinearMap.snd ℝ E E).integrable_comp h1
  have h4 := (ContinuousLinearMap.snd ℝ E E).integral_comp_comm h1
  rw [h2] at h4
  simp only [ContinuousLinearMap.coe_snd', drB, mul_one, one_smul, p0, zero_add, one_pow] at h3 h4
  exact ⟨h3, h4⟩

theorem measurable_X (M : E →L[ℝ] E) (v : Dir E) : Measurable fun ω : E × ℝ => (akick (M ω.1) v ω.2 : E) - v := by
  have m1 : Measurable fun ω : E × ℝ => ((M ω.1, v), ω.2) :=
    ((M.continuous.measurable.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
  have m2 : Measurable fun ω : E × ℝ => akick (M ω.1) v ω.2 := by
    have h2 := (measurable_akick (E := E)).comp m1
    simpa only [Function.comp_def] using h2
  exact (measurable_subtype_coe.comp m2).sub_const _

theorem norm_X (w : E) (v : Dir E) (t : ℝ) : ‖(akick w v t : E) - v‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_dir, norm_dir]; norm_num

theorem int_X (M : E →L[ℝ] E) (v : Dir E) : Integrable (fun ω : E × ℝ => (akick (M ω.1) v ω.2 : E) - v) (nu E) :=
  Integrable.of_bound (measurable_X M v).aestronglyMeasurable 2 (.of_forall fun _ => norm_X _ _ _)

theorem nu_fst : (nu E).map Prod.fst = stdGaussian E := by
  unfold nu; rw [Measure.map_fst_prod, measure_univ, one_smul]

/-- The mean displacement of the direction by an accepted Gaussian kick. -/
theorem mean_akick : ∃ C, 0 ≤ C ∧ ∀ (M : E →L[ℝ] E) (v : Dir E),
    ‖∫ ω, ((akick (M ω.1) v ω.2 : E) - v) ∂nu E -
      ∑ j, quad (((cod E : ℝ) + 1) / 2) (v : E) (M (stdOrthonormalBasis ℝ E j))‖ ≤ C * ‖M‖ ^ 3 := by
  obtain ⟨C, C0, hC⟩ := acc_pair (E := E)
  have I3 : 0 ≤ ∫ ζ : E, (1 + ‖ζ‖) ^ 3 ∂stdGaussian E := integral_nonneg fun ζ => by positivity
  refine ⟨C * ∫ ζ : E, (1 + ‖ζ‖) ^ 3 ∂stdGaussian E, by positivity, fun M v => ?_⟩
  have iX := int_X M v
  unfold nu at iX ⊢
  obtain ⟨g, hg⟩ : ∃ g : E → E, g = fun ζ => AnisoMetro.acc (M ζ) v • ((KK (M ζ) v : E) - v) := ⟨_, rfl⟩
  have gt : ∀ ζ, ∫ t, ((akick (M ζ) v t : E) - v) ∂u01 = g ζ := fun ζ => by rw [hg]; exact mean_t (M ζ) v
  have e1 : ∫ ω, ((akick (M ω.1) v ω.2 : E) - v) ∂(stdGaussian E).prod u01 = ∫ ζ, g ζ ∂stdGaussian E := by
    rw [integral_prod _ iX]
    exact integral_congr_ae (.of_forall gt)
  have ig : Integrable g (stdGaussian E) := iX.integral_prod_left.congr (.of_forall gt)
  have mp : MeasurePreserving (fun ζ : E => -ζ) (stdGaussian E) (stdGaussian E) := ⟨measurable_neg, AvgGauss.map_neg⟩
  have ig' : Integrable (fun ζ => g (-ζ)) (stdGaussian E) := (mp.integrable_comp ig.aestronglyMeasurable).mpr ig
  have e2 : ∫ ζ, g (-ζ) ∂stdGaussian E = ∫ ζ, g ζ ∂stdGaussian E := by
    have h1 : AEStronglyMeasurable g ((stdGaussian E).map fun ζ : E => -ζ) := by rw [AvgGauss.map_neg]; exact ig.aestronglyMeasurable
    rw [← integral_map measurable_neg.aemeasurable h1, AvgGauss.map_neg]
  obtain ⟨iq, eq⟩ := mean_quad_clm (((cod E : ℝ) + 1) / 2) M (norm_dir v)
  rw [e1, ← eq]
  have iq2 : Integrable (fun ζ => (2 : ℝ) • quad (((cod E : ℝ) + 1) / 2) (v : E) (M ζ)) (stdGaussian E) := iq.smul 2
  have ia : Integrable (fun ζ => g ζ + g (-ζ)) (stdGaussian E) := ig.add ig'
  have e3 : (2 : ℝ) • (∫ ζ, g ζ ∂stdGaussian E - ∫ ζ, quad (((cod E : ℝ) + 1) / 2) (v : E) (M ζ) ∂stdGaussian E) =
      ∫ ζ, (g ζ + g (-ζ) - (2 : ℝ) • quad (((cod E : ℝ) + 1) / 2) (v : E) (M ζ)) ∂stdGaussian E := by
    rw [integral_sub ia iq2, integral_add ig ig', integral_smul, e2]; module
  have b : ∀ ζ, ‖g ζ + g (-ζ) - (2 : ℝ) • quad (((cod E : ℝ) + 1) / 2) (v : E) (M ζ)‖ ≤ C * ‖M‖ ^ 3 * (1 + ‖ζ‖) ^ 3 := fun ζ => by
    have h1 := hC (M ζ) v
    have h2 : M (-ζ) = -(M ζ) := M.map_neg ζ
    have h3 : ‖M ζ‖ ≤ ‖M‖ * (1 + ‖ζ‖) := (M.le_opNorm ζ).trans (by gcongr; linarith)
    rw [hg]
    simp only [h2]
    refine h1.trans ?_
    calc C * ‖M ζ‖ ^ 3 ≤ C * (‖M‖ * (1 + ‖ζ‖)) ^ 3 := by gcongr
      _ = _ := by ring
  have n := norm_integral_le_of_norm_le ((int_pow (E := E) 3).const_mul (C * ‖M‖ ^ 3)) (.of_forall b)
  rw [← e3, integral_const_mul, norm_smul, Real.norm_of_nonneg (by norm_num)] at n
  have n0 := norm_nonneg (∫ ζ, g ζ ∂stdGaussian E - ∫ ζ, quad (((cod E : ℝ) + 1) / 2) (v : E) (M ζ) ∂stdGaussian E)
  have e4 : C * (∫ ζ : E, (1 + ‖ζ‖) ^ 3 ∂stdGaussian E) * ‖M‖ ^ 3 = C * ‖M‖ ^ 3 * ∫ ζ : E, (1 + ‖ζ‖) ^ 3 ∂stdGaussian E := by ring
  rw [e4]
  linarith

theorem memLp_Y (M : E →L[ℝ] E) (v : Dir E) :
    MemLp (fun ω : E × ℝ => (akick (M ω.1) v ω.2 : E) - v - proj (v : E) (M ω.1)) 2 (nu E) := by
  have h1 : MemLp (fun ω : E × ℝ => (akick (M ω.1) v ω.2 : E) - v) 2 (nu E) :=
    MemLp.of_bound (measurable_X M v).aestronglyMeasurable 2 (.of_forall fun _ => norm_X _ _ _)
  have h2 := (gauss_clm (ν := nu E) measurable_fst nu_fst ((projL (v : E)).comp M)).1
  exact h1.sub h2

/-- The mean square of the part of an accepted Gaussian kick that is not linear in the noise. -/
theorem sq_akick : ∃ C, 0 ≤ C ∧ ∀ (M : E →L[ℝ] E) (v : Dir E),
    ∫ ω, ‖(akick (M ω.1) v ω.2 : E) - v - proj (v : E) (M ω.1)‖ ^ 2 ∂nu E ≤ C * (‖M‖ ^ 4 + ‖M‖ ^ 3) := by
  have I4 : 0 ≤ ∫ ζ : E, (1 + ‖ζ‖) ^ 4 ∂stdGaussian E := integral_nonneg fun ζ => by positivity
  have p0 : (0 : ℝ) ≤ cod E := Nat.cast_nonneg _
  refine ⟨(8 + 2 * cod E) * ∫ ζ : E, (1 + ‖ζ‖) ^ 4 ∂stdGaussian E, by positivity, fun M v => ?_⟩
  have i1 := (memLp_Y M v).integrable_norm_pow (p := 2) (by norm_num)
  unfold nu at i1 ⊢
  have e1 := integral_prod _ i1
  rw [e1]
  have b : ∀ ζ : E, ∫ t, ‖(akick (M ζ) v t : E) - v - proj (v : E) (M ζ)‖ ^ 2 ∂u01 ≤
      (8 + 2 * cod E) * (‖M‖ ^ 4 + ‖M‖ ^ 3) * (1 + ‖ζ‖) ^ 4 := fun ζ => by
    have h0 := (int_ite (acc_nn (M ζ) v) (acc_le (M ζ) v) (0 : ℝ) (‖M ζ‖ ^ 2)).1
    have h1 := integral_mono_of_nonneg (.of_forall fun _ => by positivity)
      ((integrable_const (8 * ‖M ζ‖ ^ 4)).add (h0.const_mul 2)) (.of_forall (sq_t (M ζ) v))
    have h2 := h1.trans (sq_mean (M ζ) v)
    refine h2.trans ?_
    have h3 : ‖M ζ‖ ≤ ‖M‖ * (1 + ‖ζ‖) := (M.le_opNorm ζ).trans (by gcongr; linarith)
    have q1 : 1 ≤ 1 + ‖ζ‖ := by linarith [norm_nonneg ζ]
    have h4 : ‖M ζ‖ ^ 4 ≤ ‖M‖ ^ 4 * (1 + ‖ζ‖) ^ 4 := by rw [← mul_pow]; gcongr
    have h5 : ‖M ζ‖ ^ 3 ≤ ‖M‖ ^ 3 * (1 + ‖ζ‖) ^ 4 := by
      calc ‖M ζ‖ ^ 3 ≤ (‖M‖ * (1 + ‖ζ‖)) ^ 3 := by gcongr
        _ = ‖M‖ ^ 3 * (1 + ‖ζ‖) ^ 3 := by ring
        _ ≤ _ := by gcongr <;> first | exact q1 | norm_num
    have h6 : 0 ≤ ‖M‖ ^ 3 * (1 + ‖ζ‖) ^ 4 := by positivity
    have h7 : 0 ≤ ‖M‖ ^ 4 * (1 + ‖ζ‖) ^ 4 := by positivity
    calc 8 * ‖M ζ‖ ^ 4 + 2 * cod E * ‖M ζ‖ ^ 3 ≤ 8 * (‖M‖ ^ 4 * (1 + ‖ζ‖) ^ 4) + 2 * cod E * (‖M‖ ^ 3 * (1 + ‖ζ‖) ^ 4) := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg p0 h7]
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => by positivity)
    ((int_pow (E := E) 4).const_mul _) (.of_forall b)).trans (le_of_eq ?_)
  rw [integral_const_mul]; ring

/-- The step as flow increment plus change of the direction by the accepted kick. -/
theorem bal_dec (s : E → E) (K : E → E →L[ℝ] E) (c τ h : ℝ) (z : Phase E) (ω : E × ℝ) :
    up (bal s K c τ h z ω) - up z = (up (flow (fun x => c • s x) h z) - up z) + ContinuousLinearMap.inr ℝ E E
      ((akick (Mk K c τ h (flow (fun x => c • s x) h z).1 ω.1) (flow (fun x => c • s x) h z).2 ω.2 : E) -
        (flow (fun x => c • s x) h z).2) := by
  ext <;> simp [up, bal]

theorem norm_inr (y : E) : ‖ContinuousLinearMap.inr ℝ E E y‖ = ‖y‖ := by simp [Prod.norm_def]

/-- The drift of shear `D/2` is the field of the flow plus the mean second-order part of the kick. -/
theorem drift_dec (s : E → E) (K : E → E →L[ℝ] E) (lam c τ : ℝ) {h : ℝ} (h0 : 0 ≤ h) (z : Phase E) :
    h • drB lam c τ (fun p => s p.1) (fun p => K p.1) (up z) = h • field (fun x => c • s x) (up z) +
      ContinuousLinearMap.inr ℝ E E (∑ j, quad lam (z.2 : E) (Mk K c τ h z.1 (stdOrthonormalBasis ℝ E j))) := by
  have e1 : ∀ j, quad lam (z.2 : E) (Mk K c τ h z.1 (stdOrthonormalBasis ℝ E j)) =
      (h * (c * τ) ^ 2) • quad lam (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j)) := fun j => by
    have : Mk K c τ h z.1 (stdOrthonormalBasis ℝ E j) = (c * τ * √h) • K z.1 (stdOrthonormalBasis ℝ E j) := rfl
    rw [this, quad_smul, mul_pow, Real.sq_sqrt h0, mul_comm]
  have e2 : field (fun x => c • s x) (up z) = ((z.2 : E), c • proj (z.2 : E) (s z.1)) := by
    rw [← proj_smul]; rfl
  have e3 : ∑ j, (h * (c * τ) ^ 2) • quad lam (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j)) =
      (h * (c * τ) ^ 2) • ∑ j, quad lam (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j)) := Finset.smul_sum.symm
  simp only [e1, e2]
  rw [e3]
  obtain ⟨q, hq⟩ : ∃ q, q = ∑ j, quad lam (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j)) := ⟨_, rfl⟩
  have e4 : drB lam c τ (fun p => s p.1) (fun p => K p.1) (up z) = ((z.2 : E), c • proj (z.2 : E) (s z.1) + (c * τ) ^ 2 • q) := by
    rw [hq]; rfl
  rw [e4, ← hq, ContinuousLinearMap.inr_apply, Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, add_zero, smul_add, smul_smul, smul_smul]

theorem noise_dec (K : E → E →L[ℝ] E) (c τ h : ℝ) (z : Phase E) (ζ : E) :
    √h • drG c τ (fun p => K p.1) (up z) ζ = ContinuousLinearMap.inr ℝ E E (proj (z.2 : E) (Mk K c τ h z.1 ζ)) := by
  have : Mk K c τ h z.1 ζ = √h • (c * τ) • K z.1 ζ := by
    change (c * τ * √h) • K z.1 ζ = _
    rw [smul_smul, mul_comm]
  rw [drG_apply, this, proj_smul √h, ContinuousLinearMap.inr_apply, Prod.smul_mk, smul_zero]
  rfl

/-- **The balanced step is a scheme for the drift of shear `D/2`.** -/
theorem bal_scheme {s : E → E} (hs : LocallyLipschitz s) {K : E → E →L[ℝ] E} (hK : LocallyLipschitz K) (c τ : ℝ) :
    Scheme (nu E) Prod.fst (bal s K c τ) (drG c τ fun p => K p.1)
      (drB (((cod E : ℝ) + 1) / 2) c τ (fun p => s p.1) fun p => K p.1) fun h => √|h| := by
  have ms : ∀ h, Measurable fun p : Phase E × (E × ℝ) => bal s K c τ h p.1 p.2 := fun h => measurable_bal hs hK.continuous c τ h
  have lF := ll_smul hs c
  refine mk_scheme measurable_fst nu_fst (fun h _ _ => ms h) (fun h z ω h0 _ => ?_) (fun h => Real.sqrt_nonneg _) fun R => ?_
  · have h2 := norm_flow_le lF h z
    rw [abs_of_pos h0] at h2
    exact h2
  have lfst : LocallyLipschitz fun p : E × E => p.1 := LipschitzWith.prod_fst.locallyLipschitz
  have lB : LocallyLipschitz (drB (((cod E : ℝ) + 1) / 2) c τ (fun p => s p.1) fun p => K p.1) :=
    lip_drB _ c τ (hs.comp lfst) (hK.comp lfst)
  have lG : LocallyLipschitz (drG c τ fun p : E × E => K p.1) := lip_drG c τ (hK.comp lfst)
  have lf := locallyLipschitz_field lF
  obtain ⟨Q, hQ⟩ : ∃ Q : Set (E × E), Q = Metric.closedBall (0 : E) (R + 1) ×ˢ Metric.closedBall (0 : E) 1 := ⟨_, rfl⟩
  have cQ : IsCompact Q := hQ ▸ (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨A', hA'⟩ := (isCompact_closedBall (0 : E) (R + 1)).exists_bound_of_continuousOn hK.continuous.continuousOn
  obtain ⟨A, hA⟩ : ∃ A, A = |c * τ| * max A' 0 := ⟨_, rfl⟩
  have A0 : 0 ≤ A := hA ▸ mul_nonneg (abs_nonneg _) (le_max_right _ _)
  obtain ⟨ℓ₁, hℓ₁⟩ := (lf.locallyLipschitzOn (s := Q)).exists_lipschitzOnWith_of_compact cQ
  obtain ⟨ℓ₂, hℓ₂⟩ := (lB.locallyLipschitzOn (s := Q)).exists_lipschitzOnWith_of_compact cQ
  obtain ⟨ℓ₃, hℓ₃⟩ := (lG.locallyLipschitzOn (s := Q)).exists_lipschitzOnWith_of_compact cQ
  obtain ⟨C₁, C10, hC₁⟩ := flow_local lF R
  obtain ⟨C₂, C20, hC₂⟩ := mean_akick (E := E)
  obtain ⟨C₃, C30, hC₃⟩ := sq_akick (E := E)
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫ ω : E × ℝ, (1 + ‖ω.1‖) ^ 2 ∂nu E := ⟨_, rfl⟩
  have J0 : 0 ≤ J := hJ ▸ integral_nonneg fun ω => by positivity
  have iJ : Integrable (fun ω : E × ℝ => (1 + ‖ω.1‖) ^ 2) (nu E) := by
    have h1 : Integrable (fun ζ : E => (1 + ‖ζ‖) ^ 2) ((nu E).map Prod.fst) := by rw [nu_fst]; exact int_pow 2
    exact h1.comp_measurable measurable_fst
  obtain ⟨B₀, hB₀⟩ : ∃ B₀, B₀ = drB (((cod E : ℝ) + 1) / 2) c τ (fun p => s p.1) fun p => K p.1 := ⟨_, rfl⟩
  obtain ⟨G₀, hG₀⟩ : ∃ G₀, G₀ = drG c τ fun p : E × E => K p.1 := ⟨_, rfl⟩
  rw [← hB₀] at hℓ₂ ⊢
  rw [← hG₀] at hℓ₃ ⊢
  refine ⟨(C₁ + ℓ₁ * C₁ + C₂ * A ^ 3 + ℓ₂ * C₁) + (3 * C₁ ^ 2 + 3 * C₃ * (A ^ 4 + A ^ 3) + 3 * (ℓ₃ * C₁) ^ 2 * J), by positivity,
    fun h z h0 h1 hz => ?_⟩
  obtain ⟨f1, f2⟩ := hC₁ h z h0 h1 hz
  obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = flow (fun x => c • s x) h z := ⟨_, rfl⟩
  have nz₁ : ‖z₁.1‖ ≤ R + 1 := by
    have h2 := norm_flow_le lF h z
    rw [abs_of_pos h0, ← hz₁] at h2
    linarith
  obtain ⟨M, hM⟩ : ∃ M, M = Mk K c τ h z₁.1 := ⟨_, rfl⟩
  have q1 : up z₁ ∈ Q := by
    rw [hQ]
    exact ⟨mem_closedBall_zero_iff.mpr nz₁, mem_closedBall_zero_iff.mpr (norm_dir _).le⟩
  have q0 : up z ∈ Q := by
    rw [hQ]
    exact ⟨mem_closedBall_zero_iff.mpr (hz.trans (by linarith)), mem_closedBall_zero_iff.mpr (norm_dir _).le⟩
  obtain ⟨r, hr⟩ : ∃ r, r = √h := ⟨_, rfl⟩
  have r0 : 0 < r := hr ▸ Real.sqrt_pos.mpr h0
  have r1 : r ≤ 1 := hr ▸ Real.sqrt_le_one.mpr h1
  have r2 : r ^ 2 = h := hr ▸ Real.sq_sqrt h0.le
  have nM : ‖M‖ ≤ A * r := by
    rw [hM, Mk, norm_smul, Real.norm_eq_abs, abs_mul, ← hr, abs_of_pos r0, hA]
    have h2 := (hA' z₁.1 (mem_closedBall_zero_iff.mpr nz₁)).trans (le_max_left A' 0)
    calc |c * τ| * r * ‖K z₁.1‖ ≤ |c * τ| * r * max A' 0 := by gcongr
      _ = _ := by ring
  obtain ⟨Y, hY⟩ : ∃ Y : E × ℝ → E, Y = fun ω => (akick (M ω.1) z₁.2 ω.2 : E) - z₁.2 := ⟨_, rfl⟩
  have dec : ∀ ω, up (bal s K c τ h z ω) - up z = (up z₁ - up z) + ContinuousLinearMap.inr ℝ E E (Y ω) := fun ω => by
    rw [bal_dec, ← hz₁, ← hM, hY]
  have iY : Integrable Y (nu E) := hY ▸ int_X M z₁.2
  have L1 : ‖field (fun x => c • s x) (up z) - field (fun x => c • s x) (up z₁)‖ ≤ ℓ₁ * (C₁ * h) := by
    have h2 := hℓ₁.dist_le_mul _ q0 _ q1
    rw [dist_eq_norm, dist_eq_norm, norm_sub_rev (up z)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hz₁ ▸ f2) ℓ₁.coe_nonneg)
  have L2 : ‖B₀ (up z₁) - B₀ (up z)‖ ≤ ℓ₂ * (C₁ * h) := by
    have h2 := hℓ₂.dist_le_mul _ q1 _ q0
    rw [dist_eq_norm, dist_eq_norm] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hz₁ ▸ f2) ℓ₂.coe_nonneg)
  have L3 : ‖G₀ (up z₁) - G₀ (up z)‖ ≤ ℓ₃ * (C₁ * h) := by
    have h2 := hℓ₃.dist_le_mul _ q1 _ q0
    rw [dist_eq_norm, dist_eq_norm] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (hz₁ ▸ f2) ℓ₃.coe_nonneg)
  rw [← hz₁] at f1 f2
  rw [abs_of_pos h0, ← hr]
  have m0 : Measurable fun ω => up (bal s K c τ h z ω) - up z :=
    (continuous_up.measurable.comp ((ms h).comp measurable_prodMk_left)).sub_const _
  have bd : ∀ ω, ‖up (bal s K c τ h z ω) - up z‖ ≤ C₁ * h + 2 := fun ω => by
    rw [dec, hY]
    refine (norm_add_le _ _).trans (add_le_add f2 ?_)
    rw [norm_inr]; exact norm_X _ _ _
  refine ⟨MemLp.of_bound m0.aestronglyMeasurable (C₁ * h + 2) (.of_forall bd), ?_, ?_⟩
  · have iI : Integrable (fun ω => ContinuousLinearMap.inr ℝ E E (Y ω)) (nu E) := (ContinuousLinearMap.inr ℝ E E).integrable_comp iY
    have e1 : ∫ ω, (up (bal s K c τ h z ω) - up z) ∂nu E = (up z₁ - up z) + ContinuousLinearMap.inr ℝ E E (∫ ω, Y ω ∂nu E) := by
      simp only [dec]
      rw [integral_add (integrable_const _) iI, integral_const, probReal_univ, one_smul, ContinuousLinearMap.integral_comp_comm _ iY]
    have e2 := drift_dec s K (((cod E : ℝ) + 1) / 2) c τ h0.le z₁
    rw [← hB₀, ← hM] at e2
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = ∑ j, quad (((cod E : ℝ) + 1) / 2) (z₁.2 : E) (M (stdOrthonormalBasis ℝ E j)) := ⟨_, rfl⟩
    have m2 : ‖∫ ω, Y ω ∂nu E - σ‖ ≤ C₂ * ‖M‖ ^ 3 := by rw [hY, hσ]; exact hC₂ M z₁.2
    rw [← hσ] at e2
    have e3 : ∫ ω, (up (bal s K c τ h z ω) - up z) ∂nu E - h • B₀ (up z) =
        (up z₁ - up z - h • field (fun x => c • s x) (up z)) + h • (field (fun x => c • s x) (up z) - field (fun x => c • s x) (up z₁)) +
          ContinuousLinearMap.inr ℝ E E (∫ ω, Y ω ∂nu E - σ) + h • (B₀ (up z₁) - B₀ (up z)) := by
      rw [e1, map_sub, smul_sub h (B₀ _), e2, smul_sub]; abel
    have t2 : ‖h • (field (fun x => c • s x) (up z) - field (fun x => c • s x) (up z₁))‖ ≤ h * (ℓ₁ * (C₁ * h)) := by
      rw [norm_smul, Real.norm_of_nonneg h0.le]; gcongr
    have t4 : ‖h • (B₀ (up z₁) - B₀ (up z))‖ ≤ h * (ℓ₂ * (C₁ * h)) := by
      rw [norm_smul, Real.norm_of_nonneg h0.le]; gcongr
    have t3 : ‖ContinuousLinearMap.inr ℝ E E (∫ ω, Y ω ∂nu E - σ)‖ ≤ C₂ * (A * r) ^ 3 := by
      rw [norm_inr]; exact m2.trans (by gcongr)
    rw [e3]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add f1 t2)) t3)) t4)).trans ?_
    have r3 : r ≤ √r := Real.le_sqrt_of_sq_le (by nlinarith)
    have r4 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one r0.le r1 (by norm_num)
    have k1 : 0 ≤ C₁ + ℓ₁ * C₁ + ℓ₂ * C₁ := by positivity
    have k2 : 0 ≤ 3 * C₁ ^ 2 + 3 * C₃ * (A ^ 4 + A ^ 3) + 3 * (ℓ₃ * C₁) ^ 2 * J := by positivity
    calc C₁ * h ^ 2 + h * (ℓ₁ * (C₁ * h)) + C₂ * (A * r) ^ 3 + h * (ℓ₂ * (C₁ * h))
        = (C₁ + ℓ₁ * C₁ + ℓ₂ * C₁) * r ^ 4 + C₂ * A ^ 3 * r ^ 3 := by rw [← r2]; ring
      _ ≤ (C₁ + ℓ₁ * C₁ + ℓ₂ * C₁) * r ^ 3 + C₂ * A ^ 3 * r ^ 3 := by gcongr
      _ = (C₁ + ℓ₁ * C₁ + C₂ * A ^ 3 + ℓ₂ * C₁) * (h * r) := by rw [← r2]; ring
      _ ≤ (C₁ + ℓ₁ * C₁ + C₂ * A ^ 3 + ℓ₂ * C₁) * (h * √r) := by gcongr
      _ ≤ _ := by
          have : 0 ≤ (3 * C₁ ^ 2 + 3 * C₃ * (A ^ 4 + A ^ 3) + 3 * (ℓ₃ * C₁) ^ 2 * J) * (h * √r) := by positivity
          linarith
  · have mY : MemLp (fun ω => Y ω - proj (z₁.2 : E) (M ω.1)) 2 (nu E) := by rw [hY]; exact memLp_Y M z₁.2
    have iY2 : Integrable (fun ω => ‖Y ω - proj (z₁.2 : E) (M ω.1)‖ ^ 2) (nu E) := mY.integrable_norm_pow (p := 2) (by norm_num)
    have sY : ∫ ω, ‖Y ω - proj (z₁.2 : E) (M ω.1)‖ ^ 2 ∂nu E ≤ C₃ * (‖M‖ ^ 4 + ‖M‖ ^ 3) := by rw [hY]; exact hC₃ M z₁.2
    have Z : ∀ ω : E × ℝ, up (bal s K c τ h z ω) - up z - r • G₀ (up z) ω.1 =
        (up z₁ - up z) + ContinuousLinearMap.inr ℝ E E (Y ω - proj (z₁.2 : E) (M ω.1)) + r • (G₀ (up z₁) - G₀ (up z)) ω.1 := fun ω => by
      have n1 := noise_dec K c τ h z₁ ω.1
      rw [← hG₀, ← hM, ← hr] at n1
      have n2 : (G₀ (up z₁) - G₀ (up z)) ω.1 = G₀ (up z₁) ω.1 - G₀ (up z) ω.1 := rfl
      rw [dec, map_sub, n2, smul_sub, ← n1]; abel
    have b : ∀ ω : E × ℝ, ‖up (bal s K c τ h z ω) - up z - r • G₀ (up z) ω.1‖ ^ 2 ≤
        3 * (C₁ * h) ^ 2 + 3 * ‖Y ω - proj (z₁.2 : E) (M ω.1)‖ ^ 2 + 3 * (r * (ℓ₃ * (C₁ * h))) ^ 2 * (1 + ‖ω.1‖) ^ 2 := fun ω => by
      rw [Z]
      have u1 : ‖r • (G₀ (up z₁) - G₀ (up z)) ω.1‖ ≤ r * (ℓ₃ * (C₁ * h)) * (1 + ‖ω.1‖) := by
        rw [norm_smul, Real.norm_of_nonneg r0.le, mul_assoc]
        gcongr
        exact ((G₀ (up z₁) - G₀ (up z)).le_opNorm ω.1).trans (mul_le_mul L3 (by linarith) (norm_nonneg _) (by positivity))
      have u2 := (norm_add_le ((up z₁ - up z) + ContinuousLinearMap.inr ℝ E E (Y ω - proj (z₁.2 : E) (M ω.1)))
        (r • (G₀ (up z₁) - G₀ (up z)) ω.1)).trans (add_le_add (norm_add_le _ _) u1)
      rw [norm_inr] at u2
      obtain ⟨x, hx⟩ : ∃ x, x = ‖Y ω - proj (z₁.2 : E) (M ω.1)‖ := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = r * (ℓ₃ * (C₁ * h)) * (1 + ‖ω.1‖) := ⟨_, rfl⟩
      have x0 : 0 ≤ x := hx ▸ norm_nonneg _
      have y0 : 0 ≤ y := hy ▸ by positivity
      rw [← hx, ← hy] at u2
      have u3 := pow_le_pow_left₀ (norm_nonneg _) (u2.trans (add_le_add (add_le_add f2 le_rfl) le_rfl)) 2
      have u4 : 3 * (r * (ℓ₃ * (C₁ * h))) ^ 2 * (1 + ‖ω.1‖) ^ 2 = 3 * y ^ 2 := by rw [hy]; ring
      rw [u4, ← hx]
      refine u3.trans ?_
      nlinarith [sq_nonneg (C₁ * h - x), sq_nonneg (x - y), sq_nonneg (C₁ * h - y)]
    have i1 : Integrable (fun ω : E × ℝ => 3 * (C₁ * h) ^ 2 + 3 * ‖Y ω - proj (z₁.2 : E) (M ω.1)‖ ^ 2) (nu E) :=
      (integrable_const _).add (iY2.const_mul 3)
    have i2 : Integrable (fun ω : E × ℝ => 3 * (r * (ℓ₃ * (C₁ * h))) ^ 2 * (1 + ‖ω.1‖) ^ 2) (nu E) := iJ.const_mul _
    refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity) (i1.add i2) (.of_forall b)).trans ?_
    have e5 : ∫ ω : E × ℝ, (3 * (C₁ * h) ^ 2 + 3 * ‖Y ω - proj (z₁.2 : E) (M ω.1)‖ ^ 2 +
        3 * (r * (ℓ₃ * (C₁ * h))) ^ 2 * (1 + ‖ω.1‖) ^ 2) ∂nu E =
          3 * (C₁ * h) ^ 2 + 3 * ∫ ω, ‖Y ω - proj (z₁.2 : E) (M ω.1)‖ ^ 2 ∂nu E + 3 * (r * (ℓ₃ * (C₁ * h))) ^ 2 * J := by
      rw [integral_add i1 i2, integral_add (integrable_const _) (iY2.const_mul 3), integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul, ← hJ]
    refine e5.le.trans ?_
    have r4 : r ^ 4 ≤ r ^ 3 := pow_le_pow_of_le_one r0.le r1 (by norm_num)
    have r6 : r ^ 6 ≤ r ^ 3 := pow_le_pow_of_le_one r0.le r1 (by norm_num)
    have sM : ‖M‖ ^ 4 + ‖M‖ ^ 3 ≤ (A ^ 4 + A ^ 3) * r ^ 3 := by
      have v1 : ‖M‖ ^ 4 ≤ (A * r) ^ 4 := by gcongr
      have v2 : ‖M‖ ^ 3 ≤ (A * r) ^ 3 := by gcongr
      have v3 : A ^ 4 * r ^ 4 ≤ A ^ 4 * r ^ 3 := by gcongr
      rw [mul_pow] at v1 v2
      linarith
    calc 3 * (C₁ * h) ^ 2 + 3 * ∫ ω, ‖Y ω - proj (z₁.2 : E) (M ω.1)‖ ^ 2 ∂nu E + 3 * (r * (ℓ₃ * (C₁ * h))) ^ 2 * J
        ≤ 3 * (C₁ * h) ^ 2 + 3 * (C₃ * ((A ^ 4 + A ^ 3) * r ^ 3)) + 3 * (r * (ℓ₃ * (C₁ * h))) ^ 2 * J := by
          gcongr
          exact sY.trans (by gcongr)
      _ = 3 * C₁ ^ 2 * r ^ 4 + 3 * C₃ * (A ^ 4 + A ^ 3) * r ^ 3 + 3 * (ℓ₃ * C₁) ^ 2 * J * r ^ 6 := by rw [← r2]; ring
      _ ≤ 3 * C₁ ^ 2 * r ^ 3 + 3 * C₃ * (A ^ 4 + A ^ 3) * r ^ 3 + 3 * (ℓ₃ * C₁) ^ 2 * J * r ^ 3 := by gcongr
      _ = (3 * C₁ ^ 2 + 3 * C₃ * (A ^ 4 + A ^ 3) + 3 * (ℓ₃ * C₁) ^ 2 * J) * (h * r) := by rw [← r2]; ring
      _ ≤ _ := by
          have : 0 ≤ (C₁ + ℓ₁ * C₁ + C₂ * A ^ 3 + ℓ₂ * C₁) * (h * r) := by positivity
          linarith

end RTS.AnisoBalance
