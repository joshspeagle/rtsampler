import RTS.Concentration.FixedStep.MeanRadiusRate

/-!
# Existence of a stationary law invariant under rotations (paper: `thm:concentration`(i))
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal BoundedContinuousFunction

namespace RTS.Existence

open Sampler NoisyStep StepNoise StepMoments StepDrift Concentration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Rotations -/

/-- The action of an isometry on directions and on states. -/
noncomputable def rotD (g : E ≃ₗᵢ[ℝ] E) (u : Dir E) : Dir E := ⟨g u, by simp⟩
noncomputable def rotS (g : E ≃ₗᵢ[ℝ] E) (s : E × Dir E) : E × Dir E := (g s.1, rotD g s.2)

theorem continuous_rotS (g : E ≃ₗᵢ[ℝ] E) : Continuous (rotS g) := by
  refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)
  exact g.continuous.comp (continuous_subtype_val.comp continuous_snd)

theorem KK_rot (g : E ≃ₗᵢ[ℝ] E) (w : E) (u : Dir E) : KK (g w) (rotD g u) = rotD g (KK w u) := by
  ext
  simp only [KK, rotD, kick, Z, g.norm_map, ← map_smul, g.inner_map_map, ← map_add]

theorem nrm_rot (g : E ≃ₗᵢ[ℝ] E) (u : Dir E) (v : E) : nrm (rotD g u) (g v) = rotD g (nrm u v) := by
  by_cases h : v = 0
  · simp [nrm, h]
  · ext
    have : g v ≠ 0 := by simpa using h
    rw [nrm_coe this]
    change _ = g (nrm u v : E)
    rw [nrm_coe h, g.norm_map, map_smul]

theorem step_rot (g : E ≃ₗᵢ[ℝ] E) (h σ d κ ν : ℝ) (s : E × Dir E) (ω : E × E) :
    step h σ d κ ν (rotS g s) (g ω.1, g ω.2) = rotS g (step h σ d κ ν s ω) := by
  have hm : mid h (rotS g s).1 (rotS g s).2 = g (mid h s.1 s.2) := by simp [mid, rotS, rotD]
  have hk : dirK h σ d κ (rotS g s).1 (rotS g s).2 (g ω.1) = rotD g (dirK h σ d κ s.1 s.2 ω.1) := by
    rw [dirK, hm, dirK, ← KK_rot]; simp [rotS]
  have hk2 : ((rotD g (dirK h σ d κ s.1 s.2 ω.1) : Dir E) : E) = g (dirK h σ d κ s.1 s.2 ω.1) := rfl
  refine Prod.ext ?_ ?_
  · change mid h (rotS g s).1 (rotS g s).2 + (h / 2) •
      (dirK h σ d κ (rotS g s).1 (rotS g s).2 (g ω.1) : E) = g (mid h s.1 s.2 + (h / 2) •
        (dirK h σ d κ s.1 s.2 ω.1 : E))
    rw [hm, hk, hk2, map_add, map_smul]
  · change nrm (dirK h σ d κ (rotS g s).1 (rotS g s).2 (g ω.1))
      ((dirK h σ d κ (rotS g s).1 (rotS g s).2 (g ω.1) : E) + ν • g ω.2) =
        rotD g (nrm (dirK h σ d κ s.1 s.2 ω.1) ((dirK h σ d κ s.1 s.2 ω.1 : E) + ν • ω.2))
    rw [hk, hk2, ← nrm_rot, map_add, map_smul]

/-! ### Continuity of the step -/

theorem continuousAt_KK {w : E} (hw : w ≠ 0) (u : Dir E) :
    ContinuousAt (fun p : E × Dir E => KK p.1 p.2) (w, u) := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have c1 : ContinuousAt (fun p : E × Dir E => (p.2 : E)) (w, u) := by fun_prop
  have c2 : ContinuousAt (fun p : E × Dir E => ‖p.1‖⁻¹ • p.1) (w, u) :=
    (ContinuousAt.inv₀ (f := fun p : E × Dir E => ‖p.1‖) (by fun_prop) (norm_ne_zero_iff.mpr hw)).smul (by fun_prop)
  have c3 : ContinuousAt (fun p : E × Dir E => ⟪(p.2 : E), ‖p.1‖⁻¹ • p.1⟫) (w, u) := c1.inner c2
  have c4 : ContinuousAt (fun p : E × Dir E => cosh ‖p.1‖) (w, u) := by fun_prop
  have c5 : ContinuousAt (fun p : E × Dir E => sinh ‖p.1‖) (w, u) := by fun_prop
  have z := (ZK_pos w u).ne'
  have c6 : ContinuousAt (fun p : E × Dir E =>
      (cosh ‖p.1‖ + ⟪(p.2 : E), ‖p.1‖⁻¹ • p.1⟫ * sinh ‖p.1‖)⁻¹) (w, u) :=
    (c4.add (c3.mul c5)).inv₀ z
  exact c6.smul (c1.add (((c5.add ((c4.sub continuousAt_const).mul c3))).smul c2))

theorem continuousAt_nrm {v : E} (hv : v ≠ 0) (u : Dir E) :
    ContinuousAt (fun p : Dir E × E => nrm p.1 p.2) (u, v) := by
  rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
  have c2 : ContinuousAt (fun p : Dir E × E => ‖p.2‖⁻¹ • p.2) (u, v) :=
    (ContinuousAt.inv₀ (f := fun p : Dir E × E => ‖p.2‖) (by fun_prop) (norm_ne_zero_iff.mpr hv)).smul (by fun_prop)
  refine c2.congr ?_
  have : ∀ᶠ p : Dir E × E in 𝓝 (u, v), p.2 ≠ 0 :=
    (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hv
  filter_upwards [this] with p hp using (nrm_coe hp).symm

/-- The step is continuous at a state for all but a null set of the noise. -/
theorem continuousAt_step {h σ d κ ν : ℝ} (s : E × Dir E) (ω : E × E)
    (h1 : (κ * h) • (-mid h s.1 s.2 + (σ / d) • ω.1) ≠ 0)
    (h2 : (dirK h σ d κ s.1 s.2 ω.1 : E) + ν • ω.2 ≠ 0) :
    ContinuousAt (fun s => step h σ d κ ν s ω) s := by
  have cm : Continuous fun s : E × Dir E => mid h s.1 s.2 := by unfold mid; fun_prop
  have ck : ContinuousAt (fun s : E × Dir E => dirK h σ d κ s.1 s.2 ω.1) s := by
    have a : ContinuousAt (fun s : E × Dir E =>
        ((κ * h) • (-mid h s.1 s.2 + (σ / d) • ω.1), s.2)) s := by fun_prop
    exact ContinuousAt.comp (f := fun s : E × Dir E =>
        ((κ * h) • (-mid h s.1 s.2 + (σ / d) • ω.1), s.2)) (continuousAt_KK h1 s.2) a
  have ck' : ContinuousAt (fun s : E × Dir E => (dirK h σ d κ s.1 s.2 ω.1 : E)) s :=
    continuous_subtype_val.continuousAt.comp ck
  refine ContinuousAt.prodMk (cm.continuousAt.add (ck'.const_smul _)) ?_
  have a : ContinuousAt (fun s : E × Dir E => (dirK h σ d κ s.1 s.2 ω.1,
      (dirK h σ d κ s.1 s.2 ω.1 : E) + ν • ω.2)) s := ck.prodMk (ck'.add continuousAt_const)
  exact ContinuousAt.comp (f := fun s : E × Dir E => (dirK h σ d κ s.1 s.2 ω.1,
      (dirK h σ d κ s.1 s.2 ω.1 : E) + ν • ω.2)) (continuousAt_nrm h2 _) a

/-! ### The operator on laws -/

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {h σ T d κ ν : ℝ}

theorem gauss_point [Nontrivial E] (x : E) : ∀ᵐ ζ ∂stdGaussian E, ζ ≠ x := by
  have : stdGaussian E ≪ (volume : Measure E) := by
    rw [← GaussianStart.withDensity_L0]; exact withDensity_absolutelyContinuous _ _
  refine this.ae_le ?_
  have h : (volume : Measure E) {x} = 0 := by simp
  exact compl_mem_ae_iff.mpr h

theorem ae_good [Nontrivial E] (P : Par E h σ T d κ ν) (s : E × Dir E) :
    ∀ᵐ ω ∂NL E, ContinuousAt (fun s => step h σ d κ ν s ω) s := by
  have d0 : 0 < d := by linarith [P.d4]
  have kh : 0 < κ * h := mul_pos (by linarith [P.k1.1]) P.h0
  have σd : 0 < σ / d := div_pos P.hσ d0
  have h1 : ∀ᵐ ω ∂NL E, (κ * h) • (-mid h s.1 s.2 + (σ / d) • ω.1) ≠ 0 := by
    have : ∀ᵐ ζ ∂stdGaussian E, (κ * h) • (-mid h s.1 s.2 + (σ / d) • ζ) ≠ 0 := by
      filter_upwards [gauss_point ((σ / d)⁻¹ • mid h s.1 s.2)] with ζ hζ h0
      apply hζ
      have := (smul_eq_zero.mp h0).resolve_left kh.ne'
      rw [neg_add_eq_zero] at this
      rw [this, smul_smul, inv_mul_cancel₀ σd.ne', one_smul]
    exact Measure.quasiMeasurePreserving_fst.ae this
  have h2 : ∀ᵐ ω ∂NL E, (dirK h σ d κ s.1 s.2 ω.1 : E) + ν • ω.2 ≠ 0 := by
    have m : Measurable fun ω : E × E => (dirK h σ d κ s.1 s.2 ω.1 : E) + ν • ω.2 :=
      (measurable_subtypeVal.comp ((MeanStep.measurable_dirK_right s).comp measurable_fst)).add
        (measurable_snd.const_smul ν)
    have ms : MeasurableSet {ω : E × E | (dirK h σ d κ s.1 s.2 ω.1 : E) + ν • ω.2 ≠ 0} :=
      (m (measurableSet_singleton 0)).compl
    rw [NL, Measure.ae_prod_iff_ae_ae ms]
    refine .of_forall fun ζ => ?_
    have nu := unit_dir (dirK h σ d κ s.1 s.2 ζ)
    rcases eq_or_ne ν 0 with hν | hν
    · refine .of_forall fun ζ' h0 => ?_
      rw [hν, zero_smul, add_zero] at h0
      rw [h0, norm_zero] at nu; exact zero_ne_one nu
    · filter_upwards [gauss_point (-(ν⁻¹ • (dirK h σ d κ s.1 s.2 ζ : E)))] with ζ' hζ h0
      apply hζ
      have : ν • ζ' = -(dirK h σ d κ s.1 s.2 ζ : E) := (neg_eq_of_add_eq_zero_right h0).symm
      rw [← smul_neg, ← this, smul_smul, inv_mul_cancel₀ hν, one_smul]
  filter_upwards [h1, h2] with ω a b using continuousAt_step s ω a b

/-- The law after one step. -/
noncomputable def Pm (h σ d κ ν : ℝ) (μ : Measure (E × Dir E)) : Measure (E × Dir E) :=
  (μ.prod (NL E)).map fun p => step h σ d κ ν p.1 p.2

instance {μ : Measure (E × Dir E)} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (Pm h σ d κ ν μ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_step.aemeasurable).mpr inferInstance

theorem Pm_lintegral {μ : Measure (E × Dir E)} [SFinite μ] {f : E × Dir E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ s, f s ∂Pm h σ d κ ν μ = ∫⁻ s, PP h σ d κ ν f s ∂μ := by
  have m : Measurable fun p : (E × Dir E) × (E × E) => f (step h σ d κ ν p.1 p.2) :=
    hf.comp measurable_step
  rw [Pm, lintegral_map hf measurable_step, lintegral_prod _ m.aemeasurable]
  refine lintegral_congr fun s => ?_
  have m' : Measurable fun ω : E × E => f (step h σ d κ ν s ω) := m.comp measurable_prodMk_left
  exact lintegral_prod _ m'.aemeasurable

/-- The chain maps bounded continuous functions to bounded continuous functions. -/
noncomputable def Pf [Nontrivial E] (P : Par E h σ T d κ ν) (f : (E × Dir E) →ᵇ ℝ) :
    (E × Dir E) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s => ∫ ω, f (step h σ d κ ν s ω) ∂NL E)
    (continuous_iff_continuousAt.mpr fun s => by
      have mr : ∀ s : E × Dir E, Measurable fun ω : E × E => step h σ d κ ν s ω := fun s => by
        have c : ∀ f : (E × Dir E) × (E × E) → E × Dir E, Measurable f →
          Measurable fun ω : E × E => f (s, ω) := fun f hf => hf.comp measurable_prodMk_left
        exact c (fun p => step h σ d κ ν p.1 p.2) measurable_step
      refine continuousAt_of_dominated (bound := fun _ => ‖f‖)
        (.of_forall fun s => (f.continuous.measurable.comp (mr s)).aestronglyMeasurable)
        (.of_forall fun s => .of_forall fun ω => f.norm_coe_le_norm _) (integrable_const _) ?_
      filter_upwards [ae_good P s] with ω hω using f.continuous.continuousAt.comp hω)
    ‖f‖ (fun s => by
      have := norm_integral_le_of_norm_le_const (μ := NL E)
        (.of_forall fun ω => f.norm_coe_le_norm (step h σ d κ ν s ω))
      simpa using this)

theorem Pm_integral [Nontrivial E] (P : Par E h σ T d κ ν) {μ : Measure (E × Dir E)}
    [IsProbabilityMeasure μ] (f : (E × Dir E) →ᵇ ℝ) :
    ∫ s, f s ∂Pm h σ d κ ν μ = ∫ s, Pf P f s ∂μ := by
  have m : Measurable fun p : (E × Dir E) × (E × E) => f (step h σ d κ ν p.1 p.2) :=
    f.continuous.measurable.comp measurable_step
  rw [Pm, integral_map measurable_step.aemeasurable f.continuous.aestronglyMeasurable, integral_prod]
  · rfl
  · exact Integrable.of_bound m.aestronglyMeasurable ‖f‖ (.of_forall fun p => f.norm_coe_le_norm _)

/-- Invariance of a law under rotations. -/
def Inv (μ : Measure (E × Dir E)) : Prop := ∀ g : E ≃ₗᵢ[ℝ] E, μ.map (rotS g) = μ

theorem Pm_inv {μ : Measure (E × Dir E)} [IsProbabilityMeasure μ] (hμ : Inv μ) :
    Inv (Pm h σ d κ ν μ) := by
  intro g
  have mg := (continuous_rotS g).measurable
  have m2 : Measurable (Prod.map g g : E × E → E × E) := by
    have := g.continuous.measurable; exact this.prodMap this
  have n : (NL E).map (Prod.map g g) = NL E := by
    have := g.continuous.measurable
    rw [NL, ← Measure.map_prod_map _ _ this this, stdGaussian_map]
  have k : (μ.prod (NL E)).map (Prod.map (rotS g) (Prod.map g g)) = μ.prod (NL E) := by
    rw [← Measure.map_prod_map _ _ mg m2, hμ g, n]
  conv_rhs => rw [Pm, ← k]
  rw [Pm, Measure.map_map mg measurable_step, Measure.map_map measurable_step (mg.prodMap m2)]
  congr 1
  funext p
  exact (step_rot g h σ d κ ν p.1 p.2).symm

/-- A rotation-invariant start at `x = 0`. -/
theorem start [Nontrivial E] : ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Inv μ ∧
    ∀ᵐ s ∂μ, s.1 = 0 := by
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one' ℝ)
  let u₀ : Dir E := ⟨v, by simp [hv]⟩
  have c : ∀ f : Dir E × E → Dir E, Measurable f → Measurable fun ζ : E => f (u₀, ζ) :=
    fun f hf => hf.comp measurable_prodMk_left
  have mn : Measurable fun ζ : E => nrm u₀ ζ := c (fun p => nrm p.1 p.2) measurable_nrm
  have m : Measurable fun ζ : E => ((0 : E), nrm u₀ ζ) := measurable_const.prodMk mn
  refine ⟨(stdGaussian E).map fun ζ => ((0 : E), nrm u₀ ζ),
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance,
    fun g => ?_, ?_⟩
  · have mg := (continuous_rotS g).measurable
    have mg' : Measurable g := g.continuous.measurable
    conv_rhs => rw [← stdGaussian_map g]
    rw [Measure.map_map mg m, Measure.map_map m mg']
    refine Measure.map_congr ?_
    filter_upwards [gauss_point (0 : E)] with ζ hζ
    refine Prod.ext (by simp [rotS]) ?_
    ext
    have : g ζ ≠ 0 := by simpa using hζ
    change g (nrm u₀ ζ : E) = (nrm u₀ (g ζ) : E)
    rw [nrm_coe hζ, nrm_coe this, g.norm_map, map_smul]
  · rw [ae_map_iff m.aemeasurable (measurableSet_eq_fun measurable_fst measurable_const)]
    simp

set_option maxHeartbeats 2000000 in
/-- `thm:concentration`(i). -/
theorem exists_stationary (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) : ∃ D₀, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
      ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stationary h σ d κ ν μ ∧ Inv μ := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / (20 * (T + 1)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : (T + 1) * θ ≤ 1 / 20 := by rw [hθ]; exact le_of_eq (by field_simp)
  obtain ⟨rs, r0, H⟩ := two_step_drift (T := T) h0 hσ θ
  refine ⟨400 / θ, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd
  have hd1 : 400 ≤ θ * d := by rwa [div_le_iff₀' θ0] at hd
  have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.h16)
  obtain ⟨t, ht⟩ : ∃ t, t = θ * d / (4 * h) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; have := P.d4; positivity
  obtain ⟨G, hG⟩ : ∃ G : E × Dir E → ℝ≥0∞, G = fun s => ENNReal.ofReal (exp (t * ‖s.1‖)) := ⟨_, rfl⟩
  have mG : Measurable G := by rw [hG]; fun_prop
  obtain ⟨b, hb⟩ : ∃ b, b = ENNReal.ofReal (exp (t * (rs + 2 * h))) := ⟨_, rfl⟩
  have PG : ∀ s, PP h σ d κ ν (PP h σ d κ ν G) s ≤ 2⁻¹ * G s + b := by
    intro s
    rw [hG]
    rcases le_or_gt rs ‖s.1‖ with hs | hs
    · refine (H E d κ ν P θ0 θ1 t t0.le s hs).trans (le_add_right ?_)
      have e : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
      rw [e, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
      rw [ht]; exact ConcentrationRate.half_coeff h0 hd1
    · rw [hb]
      refine le_add_left (PP_le fun ω => PP_le fun ω' => ENNReal.ofReal_le_ofReal
        (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ t0.le)))
      have a := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s ω).1
      have b := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 (step h σ d κ ν s ω) ω').1
      linarith
  obtain ⟨μ₀, pμ₀, iμ₀, zμ₀⟩ := start (E := E)
  obtain ⟨μ, hμ⟩ : ∃ μ : ℕ → Measure (E × Dir E), μ = fun n => (Pm h σ d κ ν)^[n] μ₀ := ⟨_, rfl⟩
  have μs : ∀ n, μ (n + 1) = Pm h σ d κ ν (μ n) := fun n => by
    rw [hμ]; exact Function.iterate_succ_apply' _ _ _
  have μ0 : μ 0 = μ₀ := by rw [hμ]; rfl
  have pr : ∀ n, IsProbabilityMeasure (μ n) ∧ Inv (μ n) := by
    intro n; induction n with
    | zero => rw [μ0]; exact ⟨pμ₀, iμ₀⟩
    | succ n ih => have := ih.1; rw [μs]; exact ⟨inferInstance, Pm_inv ih.2⟩
  have prI := fun n => (pr n).1
  -- uniform moment bound
  obtain ⟨A, hA⟩ : ∃ A, A = ENNReal.ofReal (exp (t * h)) + 2 * b := ⟨_, rfl⟩
  have Af : A ≠ ∞ := by
    rw [hA, hb]; exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (by simp)
      ENNReal.ofReal_ne_top⟩
  have bound : ∀ n, ∫⁻ s, G s ∂μ n ≤ A ∧ ∫⁻ s, G s ∂μ (n + 1) ≤ A := by
    intro n; induction n with
    | zero =>
      constructor
      · rw [μ0, hA]
        refine le_add_right ?_
        calc _ ≤ ∫⁻ _, ENNReal.ofReal (exp (t * h)) ∂μ₀ := by
              refine lintegral_mono_ae ?_
              filter_upwards [zμ₀] with s hs
              rw [hG]; simp only [hs, norm_zero]
              exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by rw [mul_zero]; positivity))
          _ = _ := by simp
      · rw [μs, μ0, Pm_lintegral mG, hA]
        refine le_add_right ?_
        calc _ ≤ ∫⁻ _, ENNReal.ofReal (exp (t * h)) ∂μ₀ := by
              refine lintegral_mono_ae ?_
              filter_upwards [zμ₀] with s hs
              refine PP_le fun ω => ?_
              rw [hG]
              refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ t0.le))
              have := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s ω).1
              rwa [hs, norm_zero, zero_add] at this
          _ = _ := by simp
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      rw [μs, μs, Pm_lintegral mG, Pm_lintegral (measurable_PP mG)]
      calc _ ≤ ∫⁻ s, (2⁻¹ * G s + b) ∂μ n := lintegral_mono PG
        _ = 2⁻¹ * ∫⁻ s, G s ∂μ n + b := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ mG]; simp
        _ ≤ 2⁻¹ * A + 2⁻¹ * A := by
            gcongr
            · exact ih.1
            · rw [hA, mul_add, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
              exact le_add_self
        _ = A := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  -- averages
  obtain ⟨V, hV⟩ : ∃ V : ℕ → Measure (E × Dir E), V = fun n =>
    ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n + 1), μ k := ⟨_, rfl⟩
  have c1 : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ((n + 1 : ℕ) : ℝ≥0∞) = 1 := fun n =>
    ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)
  have Vl : ∀ n (f : E × Dir E → ℝ≥0∞), ∫⁻ s, f s ∂V n =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫⁻ s, f s ∂μ k := fun n f => by
    rw [hV]; simp only
    rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  have Vp : ∀ n, IsProbabilityMeasure (V n) := fun n => ⟨by
    have := Vl n 1
    simp only [Pi.one_apply, lintegral_one, measure_univ, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one] at this
    rw [this, c1]⟩
  have Vb : ∀ n, ∫⁻ s, G s ∂V n ≤ A := fun n => by
    rw [Vl]
    calc _ ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), A := by
          gcongr with k; exact (bound k).1
      _ = A := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc, c1, one_mul]
  have Vi : ∀ n, Inv (V n) := fun n g => by
    have mg := (continuous_rotS g).measurable
    rw [hV]; simp only
    rw [Measure.map_smul _ mg.aemeasurable]
    congr 1
    ext s hs
    rw [Measure.map_apply mg hs, Measure.finsetSum_apply, Measure.finsetSum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Measure.map_apply mg hs, (pr k).2 g]
  let W : ℕ → ProbabilityMeasure (E × Dir E) := fun n => ⟨V n, Vp n⟩
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure (E × Dir E)) : Measure (E × Dir E)) |
      μ ∈ Set.range W} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt (ENNReal.div_ne_top Af hε.ne')
    have N0 : (N : ℝ≥0∞) ≠ 0 := (lt_of_le_of_lt zero_le hN).ne'
    refine ⟨Metric.closedBall 0 (N / t) ×ˢ Set.univ, (isCompact_closedBall _ _).prod isCompact_univ, ?_⟩
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have sub : (Metric.closedBall (0 : E) (N / t) ×ˢ (Set.univ : Set (Dir E)))ᶜ ⊆
        {s | (N : ℝ≥0∞) ≤ G s} := by
      intro s hs
      have hs : N / t < ‖s.1‖ := by simpa using hs
      rw [div_lt_iff₀' t0] at hs
      show (N : ℝ≥0∞) ≤ G s
      rw [hG, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hs.le.trans (by linarith [add_one_le_exp (t * ‖s.1‖)]))
    calc V n _ ≤ V n {s | (N : ℝ≥0∞) ≤ G s} := measure_mono sub
      _ ≤ (∫⁻ s, G s ∂V n) / N := meas_ge_le_lintegral_div mG.aemeasurable N0 (ENNReal.natCast_ne_top _)
      _ ≤ A / N := by gcongr; exact Vb n
      _ ≤ ε := by
          rw [ENNReal.div_le_iff N0 (ENNReal.natCast_ne_top _), mul_comm]
          exact (ENNReal.div_le_iff_le_mul (.inl hε.ne') (.inr N0)).mp hN.le
  obtain ⟨μ', -, lim⟩ := (isCompact_closure_of_isTightMeasureSet tight).ultrafilter_le_nhds
    ((hyperfilter ℕ).map W) (by
      rw [le_principal_iff]
      exact Filter.mem_of_superset (Filter.range_mem_map) subset_closure)
  have lim : Tendsto W (hyperfilter ℕ : Filter ℕ) (𝓝 μ') := lim
  have hy : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  refine ⟨μ', inferInstance, ?_, fun g => ?_⟩
  · refine ext_of_forall_integral_eq_of_IsFiniteMeasure (μ := Pm h σ d κ ν (μ' : Measure (E × Dir E)))
      fun f => ?_
    rw [Pm_integral P f]
    have l1 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim (Pf P f)
    have l2 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim f
    have l3 : Tendsto (fun n => ∫ s, Pf P f s ∂V n - ∫ s, f s ∂V n) atTop (𝓝 0) := by
      have iv : ∀ n (f : (E × Dir E) →ᵇ ℝ), ∫ s, f s ∂V n =
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ s, f s ∂μ k := fun n f => by
        rw [hV]; simp only
        rw [integral_smul_measure, integral_finsetSum_measure fun k _ => f.integrable _,
          ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
      have e : ∀ n, ∫ s, Pf P f s ∂V n - ∫ s, f s ∂V n =
          ((n + 1 : ℕ) : ℝ)⁻¹ * (∫ s, f s ∂μ (n + 1) - ∫ s, f s ∂μ 0) := fun n => by
        rw [iv, iv, ← mul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_range_sub (fun n => ∫ s, f s ∂μ n) (n + 1)]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [μs, Pm_integral P f]
      simp only [e]
      refine squeeze_zero_norm (a := fun n : ℕ => 1 / ((n : ℝ) + 1) * (2 * ‖f‖)) (fun n => ?_) ?_
      · rw [norm_mul, norm_inv, Real.norm_natCast, ← one_div]; push_cast
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have k : ∀ n, ‖∫ s, f s ∂μ n‖ ≤ ‖f‖ := fun n => by
          simpa using norm_integral_le_of_norm_le_const (μ := μ n)
            (.of_forall fun s => f.norm_coe_le_norm s)
        exact (norm_sub_le _ _).trans (by linarith [k (n + 1), k 0])
      · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2 * ‖f‖)
    have := tendsto_nhds_unique (l1.sub l2) (l3.mono_left hy)
    linarith
  · have cg := continuous_rotS g
    have l := (ProbabilityMeasure.continuous_map cg).continuousAt.tendsto.comp lim
    have e : (fun ν => ProbabilityMeasure.map ν (rotS g)) ∘ W = W := by
      funext n
      apply Subtype.ext
      exact Vi n g
    rw [e] at l
    have := congrArg (fun m : ProbabilityMeasure (E × Dir E) => (m : Measure (E × Dir E)))
      (tendsto_nhds_unique l lim)
    exact this

end RTS.Existence
