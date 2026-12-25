import RTS.Langevin.RadialOscillator.FixedPointDerivative
import RTS.Langevin.RadialOscillator.NoisyStepNormal
import RTS.HighDim.ExactGradients.RefreshedRadiusFluctuations
import RTS.Concentration.Coordinates.CoordinateStep

/-!
# One step of the radial fluctuations of the noisy chain (paper: `res:radial`)

`(X, u)` is the state of the chain with noisy gradients and partial refreshes in dimension `D = d²`, with `X = x/d`. The radial
fluctuations are `zR = d (|X|² - R_σ) = (|x|² - R_σ D)/√D` and `zQ = d X·u = x·u`. `Reg` collects what is used of a sequence of
chains with `D → ∞`: the fixed point `(R_σ, 0)` of the limit map, the parameters, and the tightness of `(zR, zQ)`.

* `kick_small`: after the kick and the second drift `zQ` is `cR zR + cQ zQ + ω` up to an error that vanishes in probability,
  where `ω = ca ζ·u + cb ζ·n + ct (|ζ|²/d - d)`.
* `kick_rad`: `zR` grows by `h` times the sum of the old and the new `zQ`.
* `refresh_small`: the partial refresh multiplies `zQ` by `ρ` and adds `(1 - ρ²)^(1/2) R_σ^(1/2) ξ·n₁`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusOsc

open Sampler LyapunovStep PlanarStep NoisyStep StepNoise StepMoments StepDrift LimitLinear RadiusKick RadiusNormal CoordProb

section general

variable {ι : Type*} {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  {F G : Type*} [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]

/-- Changes on events of vanishing probability do not matter. -/
theorem small_good {X Y : ∀ i, Ω i → F} {good : ∀ i, Ω i → Prop} (h : Small l P X)
    (g : Tendsto (fun i => P i {ω | ¬ good i ω}) l (𝓝 0)) (e : ∀ᶠ i in l, ∀ ω, good i ω → Y i ω = X i ω) : Small l P Y := by
  intro ε hε
  have s := (h ε hε).add g
  rw [add_zero] at s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds s (.of_forall fun _ => zero_le) ?_
  filter_upwards [e] with i hi
  refine cover (P i) fun ω h1 h2 h3 => h2 ?_
  rw [← hi ω h3]; exact h1

theorem tight_prod {X : ∀ i, Ω i → F} {Y : ∀ i, Ω i → G} (h : Tight l P X) (k : Tight l P Y) :
    Tight l P fun i ω => (X i ω, Y i ω) := by
  refine ((tight_norm.mpr h).add (tight_norm.mpr k)).of_le (.of_forall fun i ω => ?_)
  rw [Prod.norm_mk, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact max_le (by linarith [norm_nonneg (Y i ω)]) (by linarith [norm_nonneg (X i ω)])

end general

section single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The state after the kick and the second drift. -/
noncomputable def ks (h σ d κ : ℝ) (s : E × Dir E) (ζ : E) : E × Dir E :=
  (mid h s.1 s.2 + (h / 2) • (dirK h σ d κ s.1 s.2 ζ : E), dirK h σ d κ s.1 s.2 ζ)

/-- The fluctuation of the squared radius. -/
noncomputable def zR (d R : ℝ) (s : E × Dir E) : ℝ := d * (‖s.1‖ ^ 2 - R)
/-- The radial velocity `x·u`. -/
noncomputable def zQ (d : ℝ) (s : E × Dir E) : ℝ := d * ⟪s.1, (s.2 : E)⟫

theorem ks_fst (h σ d κ : ℝ) (s : E × Dir E) (ζ : E) : ‖(ks h σ d κ s ζ).1‖ ^ 2 =
    ‖s.1‖ ^ 2 + h * ⟪s.1, (s.2 : E)⟫ + h * ⟪(ks h σ d κ s ζ).1, ((ks h σ d κ s ζ).2 : E)⟫ := by
  have hu := unit_dir s.2
  have hv := unit_dir (dirK h σ d κ s.1 s.2 ζ)
  simp only [ks]
  rw [norm_add_sq_real, inner_smul_right, norm_smul, hv, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hv]
  have m : ‖mid h s.1 s.2‖ ^ 2 = ‖s.1‖ ^ 2 + h * ⟪s.1, (s.2 : E)⟫ + h ^ 2 / 4 := by
    rw [mid, norm_add_sq_real, inner_smul_right, norm_smul, hu]
    simp only [norm_eq_abs, mul_one, sq_abs]; ring
  rw [m]
  simp only [norm_eq_abs, mul_one, sq_abs]; ring

/-- The radius after the step. -/
theorem kick_rad (h σ d κ R : ℝ) (s : E × Dir E) (ζ : E) :
    zR d R (ks h σ d κ s ζ) = zR d R s + h * zQ d s + h * zQ d (ks h σ d κ s ζ) := by
  rw [zR, ks_fst, zR, zQ, zQ]; ring

theorem step_eq (h σ d κ ν : ℝ) (s : E × Dir E) (ω : E × E) : step h σ d κ ν s ω =
    ((ks h σ d κ s ω.1).1, nrm (ks h σ d κ s ω.1).2 (((ks h σ d κ s ω.1).2 : E) + ν • ω.2)) := rfl

/-- The squared length of the noise outside of the plane of `u` and `n`. -/
noncomputable def out (u n ζ : E) : ℝ := ‖ζ‖ ^ 2 - ⟪ζ, u⟫ ^ 2 - ⟪ζ, n⟫ ^ 2

theorem kick_eS {h σ d κ : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hd : 0 < d) (hκ : 0 < κ) {n : E} (s : E × Dir E) (ζ : E) (hn : ‖n‖ = 1)
    (hun : ⟪(s.2 : E), n⟫ = 0) (hX : s.1 = ⟪s.1, (s.2 : E)⟫ • (s.2 : E) + √(‖s.1‖ ^ 2 - ⟪s.1, (s.2 : E)⟫ ^ 2) • n)
    (hτ : 0 < out (s.2 : E) n ζ / d ^ 2) :
    ⟪(ks h σ d κ s ζ).1, ((ks h σ d κ s ζ).2 : E)⟫ =
      eS h σ (‖s.1‖ ^ 2, ⟪s.1, (s.2 : E)⟫, ⟪ζ, (s.2 : E)⟫ / d, ⟪ζ, n⟫ / d, out (s.2 : E) n ζ / d ^ 2, κ) + h / 2 := by
  have k := dirK_inner h0 hσ hd hκ hn hun hX hτ
  simp only [obs] at k
  simp only [ks, eS, out]
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unit_dir, k]; ring

theorem refresh_eq {h σ d κ ν : ℝ} (s : E × Dir E) (ζ ξ : E) {n : E} (hn : ‖n‖ = 1) (hun : ⟪((ks h σ d κ s ζ).2 : E), n⟫ = 0)
    (hX : (ks h σ d κ s ζ).1 = ⟪(ks h σ d κ s ζ).1, ((ks h σ d κ s ζ).2 : E)⟫ • ((ks h σ d κ s ζ).2 : E) +
      √(‖(ks h σ d κ s ζ).1‖ ^ 2 - ⟪(ks h σ d κ s ζ).1, ((ks h σ d κ s ζ).2 : E)⟫ ^ 2) • n)
    (hv : ((ks h σ d κ s ζ).2 : E) + ν • ξ ≠ 0) :
    ⟪(step h σ d κ ν s (ζ, ξ)).1, ((step h σ d κ ν s (ζ, ξ)).2 : E)⟫ =
      refr ⟪(ks h σ d κ s ζ).1, ((ks h σ d κ s ζ).2 : E)⟫
        √(‖(ks h σ d κ s ζ).1‖ ^ 2 - ⟪(ks h σ d κ s ζ).1, ((ks h σ d κ s ζ).2 : E)⟫ ^ 2)
        (ν * ⟪ξ, ((ks h σ d κ s ζ).2 : E)⟫) (ν * ⟪ξ, n⟫) (ν ^ 2 * out ((ks h σ d κ s ζ).2 : E) n ξ) := by
  rw [step_eq]
  have k := nrm_inner (u' := (ks h σ d κ s ζ).2) hn hun hX hv
  simp only [real_inner_smul_left, norm_smul] at k
  rw [k]
  congr 1
  rw [out, norm_eq_abs, mul_pow, sq_abs]; ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem zR_meas (d R : ℝ) : Measurable (zR (E := E) d R) := by unfold zR; fun_prop

theorem zQ_meas (d : ℝ) : Measurable (zQ (E := E) d) := by
  have : Measurable fun s : E × Dir E => (s.2 : E) := measurable_subtype_coe.comp measurable_snd
  unfold zQ; fun_prop

theorem ks_meas (h σ d κ : ℝ) : Measurable fun p : (E × Dir E) × E => ks h σ d κ p.1 p.2 := by
  have k := measurable_dirK (h := h) (σ := σ) (d := d) (κ := κ) (E := E)
  have k' : Measurable fun p : (E × Dir E) × E => (dirK h σ d κ p.1.1 p.1.2 p.2 : E) := measurable_subtype_coe.comp k
  have h3 : Measurable fun p : (E × Dir E) × E => (p.1.2 : E) := measurable_subtype_coe.comp (measurable_snd.comp measurable_fst)
  unfold ks mid
  exact Measurable.prodMk (by fun_prop) k

/-- The second moment of a component of the noise. -/
theorem gauss_sq {w : E} (hw : ‖w‖ = 1) :
    ∫⁻ ζ, ENNReal.ofReal (‖⟪ζ, w⟫‖ ^ 2) ∂stdGaussian E = ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂gaussianReal 0 1 := by
  rw [← NoiseMoments.law_inner hw]
  refine Eq.trans ?_ (lintegral_map (f := fun y : ℝ => ENNReal.ofReal (‖y‖ ^ 2)) (by fun_prop) (by fun_prop)).symm
  exact lintegral_congr fun ζ => by rw [real_inner_comm]

theorem real_sq_fin : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ 2) ∂gaussianReal 0 1 ≠ ∞ := by
  have I : Integrable (fun y : ℝ => ‖y‖ ^ 2) (gaussianReal 0 1) := by simpa using HMCLimit.integrable_pow 2
  rw [← ofReal_integral_eq_lintegral_ofReal I (.of_forall fun y => sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

end single

section seq

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] {d κ ν : ℕ → ℝ} {μ : ∀ i, Measure (E i × Dir (E i))}
  [∀ i, IsProbabilityMeasure (μ i)] {h σ T R : ℝ}

/-- The components of the first noise along unit vectors that depend on the state are tight. -/
theorem tight_fst {v : ∀ i, E i × Dir (E i) → E i} (mv : ∀ i, Measurable (v i)) (hv : ∀ i s, ‖v i s‖ = 1) :
    Tight atTop (fun i => (μ i).prod (NL (E i))) fun i p => ⟪p.2.1, v i p.1⟫ := by
  have m : ∀ i, Measurable fun p : (E i × Dir (E i)) × (E i × E i) => ⟪p.2.1, v i p.1⟫ := fun i =>
    (measurable_fst.comp measurable_snd).inner ((mv i).comp measurable_fst)
  refine tight_of_lintegral real_sq_fin (fun i => (m i).norm.aemeasurable) (.of_forall fun i => ?_)
  refine CoordStep.int_le (μ i) (NL (E i)) ((m i).norm.pow_const 2).ennreal_ofReal fun s => ?_
  rw [CoordStep.int_fst (f := fun ζ => ENNReal.ofReal (‖⟪ζ, v i s⟫‖ ^ 2)) (by fun_prop), gauss_sq (hv i s)]

/-- The same for the second noise, where the vectors may also depend on the first noise. -/
theorem tight_snd {v : ∀ i, (E i × Dir (E i)) × E i → E i} (mv : ∀ i, Measurable (v i)) (hv : ∀ i s, ‖v i s‖ = 1) :
    Tight atTop (fun i => (μ i).prod (NL (E i))) fun i p => ⟪p.2.2, v i (p.1, p.2.1)⟫ := by
  have m : ∀ i, Measurable fun p : (E i × Dir (E i)) × (E i × E i) => ⟪p.2.2, v i (p.1, p.2.1)⟫ := fun i =>
    (measurable_snd.comp measurable_snd).inner ((mv i).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  refine tight_of_lintegral real_sq_fin (fun i => (m i).norm.aemeasurable) (.of_forall fun i => ?_)
  refine CoordStep.int_le (μ i) (NL (E i)) ((m i).norm.pow_const 2).ennreal_ofReal fun s => ?_
  have m' : Measurable fun ω : E i × E i => ENNReal.ofReal (‖⟪ω.2, v i (s, ω.1)⟫‖ ^ 2) :=
    (((m i).comp measurable_prodMk_left).norm.pow_const 2).ennreal_ofReal
  rw [NL, lintegral_prod _ m'.aemeasurable]
  refine le_of_eq ?_
  simp only [gauss_sq (hv i (s, _)), lintegral_const, measure_univ, mul_one]

theorem tight_exp {X : ∀ i, (E i × Dir (E i)) × (E i × E i) → ℝ} (mX : ∀ i, Measurable (X i)) {A : ℝ}
    (H : ∀ i s, ∫⁻ ω, ENNReal.ofReal (exp |X i (s, ω)|) ∂NL (E i) ≤ ENNReal.ofReal A) :
    Tight atTop (fun i => (μ i).prod (NL (E i))) X := by
  refine tight_of_lintegral (B := 2 * ENNReal.ofReal A) (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
    (fun i => (mX i).norm.aemeasurable) (.of_forall fun i => ?_)
  refine CoordStep.int_le (μ i) (NL (E i)) ((mX i).norm.pow_const 2).ennreal_ofReal fun s => ?_
  have m : Measurable fun ω : E i × E i => ENNReal.ofReal (exp |X i (s, ω)|) := by
    have := (mX i).comp (measurable_prodMk_left (x := s))
    simp only [Function.comp_def] at this
    fun_prop
  calc ∫⁻ ω, ENNReal.ofReal (‖X i (s, ω)‖ ^ 2) ∂NL (E i) ≤ ∫⁻ ω, 2 * ENNReal.ofReal (exp |X i (s, ω)|) ∂NL (E i) := by
        refine lintegral_mono fun ω => ?_
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := quadratic_le_exp_of_nonneg (abs_nonneg (X i (s, ω)))
        rw [Real.norm_eq_abs]; linarith [abs_nonneg (X i (s, ω))]
    _ = 2 * ∫⁻ ω, ENNReal.ofReal (exp |X i (s, ω)|) ∂NL (E i) := lintegral_const_mul _ m
    _ ≤ _ := by gcongr; exact H i s

/-- What is used of a sequence of chains with `D → ∞`. -/
structure Reg (h σ T R : ℝ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ)
    (μ : ∀ i, Measure (E i × Dir (E i))) : Prop where
  R0 : 0 < R
  fix : Fl h σ T (R, 0) = (R, 0)
  par : ∀ i, Par (E i) h σ T (d i) (κ i) (ν i)
  dim : Tendsto d atTop atTop
  refr : Tendsto (fun i => ν i ^ 2 * d i ^ 2) atTop (𝓝 T)
  tR : Tight atTop μ fun i s => zR (d i) R s
  tQ : Tight atTop μ fun i s => zQ (d i) s

variable (c : Reg h σ T R E d κ ν μ)
include c

theorem Reg.fst {F : Type*} [SeminormedAddCommGroup F] {X : ∀ i, E i × Dir (E i) → F} (t : Tight atTop μ X) :
    Tight atTop (fun i => (μ i).prod (NL (E i))) fun i p => X i p.1 :=
  Tight.comp (P := fun i => (μ i).prod (NL (E i))) (T := fun i =>
      (Prod.fst : (E i × Dir (E i)) × (E i × E i) → E i × Dir (E i))) t
    (fun i => measurable_fst) (.of_forall fun i => by rw [Measure.map_fst_prod, measure_univ, one_smul])

theorem Reg.y1 : Tight atTop (fun i => (μ i).prod (NL (E i))) fun i p => Yn (d i) p.2.1 := by
  refine tight_exp (fun i => (measurable_Yn _).comp (measurable_fst.comp measurable_snd)) (A := 2 * exp (4 * 1)) fun i s => ?_
  have := CoordStep.exp_X1 (c.par i) CoordNoise.nrm_one (by linarith [(c.par i).d4]) s
  exact this

theorem Reg.y2 : Tight atTop (fun i => (μ i).prod (NL (E i))) fun i p => Yn (d i) p.2.2 := by
  refine tight_exp (fun i => (measurable_Yn _).comp (measurable_snd.comp measurable_snd)) (A := 2 * exp (4 * 1)) fun i s => ?_
  exact CoordStep.exp_X5 (c.par i) s

theorem Reg.inv : Small atTop (fun i => (μ i).prod (NL (E i))) fun i _ => (d i)⁻¹ :=
    small_det (tendsto_inv_atTop_zero.comp c.dim)

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem Reg.d0 (i : ℕ) : 0 < d i := by
  linarith [(c.par i).d4]

end seq

/-- A measurable choice of unit normals. -/
structure Nor (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)]
    (n : ∀ i, E i × Dir (E i) → E i) : Prop where
  meas : ∀ i, Measurable (n i)
  one : ∀ i s, ‖n i s‖ = 1
  perp : ∀ i s, ⟪(s.2 : E i), n i s⟫ = 0
  dec : ∀ i s, s.1 = ⟪s.1, (s.2 : E i)⟫ • (s.2 : E i) + √(‖s.1‖ ^ 2 - ⟪s.1, (s.2 : E i)⟫ ^ 2) • n i s

section steps

variable {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
  [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] {d κ ν : ℕ → ℝ} {μ : ∀ i, Measure (E i × Dir (E i))}
  [∀ i, IsProbabilityMeasure (μ i)] {h σ T R : ℝ}

theorem exists_nor (h16 : ∀ i, 16 ≤ Module.finrank ℝ (E i)) : ∃ n, Nor E n := by
  have H : ∀ i, ∃ e₁ e₂ : E i, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 := fun i => by
    let b := stdOrthonormalBasis ℝ (E i)
    have := h16 i
    refine ⟨b ⟨0, by omega⟩, b ⟨1, by omega⟩, b.orthonormal.1 _, b.orthonormal.1 _, b.orthonormal.2 (by simp)⟩
  choose e₁ e₂ h1 h2 h3 using H
  exact ⟨fun i s => nn (e₁ i) (e₂ i) s.1 s.2, fun i => nn_meas _ _, fun i s => (nn_spec (h1 i) (h2 i) (h3 i) s.1 s.2).1,
    fun i s => (nn_spec (h1 i) (h2 i) (h3 i) s.1 s.2).2.1, fun i s => (nn_spec (h1 i) (h2 i) (h3 i) s.1 s.2).2.2⟩

/-- The noise of the kick. -/
noncomputable def om (h σ R d : ℝ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u n ζ : E) : ℝ :=
  ca h σ R * ⟪ζ, u⟫ + cb h σ R * ⟪ζ, n⟫ + ct h σ R * (‖ζ‖ ^ 2 / d - d)

variable (c : Reg h σ T R E d κ ν μ) {n : ∀ i, E i × Dir (E i) → E i} (hn : Nor E n)
include c hn

omit [∀ i, IsProbabilityMeasure (μ i)] in
theorem kappa_lim : Tendsto (fun i => d i * (κ i - 1)) atTop (𝓝 0) := by
  have i0 : Tendsto (fun i => 2 * (d i)⁻¹) atTop (𝓝 0) := by simpa using (tendsto_inv_atTop_zero.comp c.dim).const_mul 2
  refine squeeze_zero (fun i => ?_) (fun i => ?_) i0
  · have := (c.par i).d4
    have := (c.par i).k1
    exact mul_nonneg (by linarith) (by linarith)
  · have h4 := (c.par i).d4
    have h5 : 0 < d i ^ 2 - 1 := by nlinarith
    rw [(c.par i).hκ]
    have e : d i * (d i ^ 2 / (d i ^ 2 - 1) - 1) = d i / (d i ^ 2 - 1) := by field_simp; ring
    rw [e, div_le_iff₀ h5, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith

/-- **The kick.** -/
theorem kick_small : Small atTop (fun i => (μ i).prod (NL (E i))) fun i p => zQ (d i) (ks h σ (d i) (κ i) p.1 p.2.1) -
    (cR h σ R * zR (d i) R p.1 + cQ h σ R * zQ (d i) p.1 + om h σ R (d i) (p.1.2 : E i) (n i p.1) p.2.1) := by
  have hP := c.par 0
  have he := ee_fix hP.h0 c.fix
  obtain ⟨L, hL, eL⟩ := total hP.h0 hP.hσ c.R0 he
  have mu : ∀ i, Measurable fun s : E i × Dir (E i) => (s.2 : E i) := fun i => measurable_subtype_coe.comp measurable_snd
  have t1 := tight_fst (μ := μ) mu fun i s => unit_dir s.2
  have t2 := tight_fst (μ := μ) hn.meas hn.one
  have t3 := c.y1
  have t4 := c.fst c.tR
  have t5 := c.fst c.tQ
  have s1 : Small atTop (fun i => (μ i).prod (NL (E i))) fun i p => ⟪p.2.1, (p.1.2 : E i)⟫ * ⟪p.2.1, (p.1.2 : E i)⟫ * (d i)⁻¹ :=
    (t1.mul t1).mul_small c.inv
  have s2 : Small atTop (fun i => (μ i).prod (NL (E i))) fun i p => ⟪p.2.1, n i p.1⟫ * ⟪p.2.1, n i p.1⟫ * (d i)⁻¹ :=
    (t2.mul t2).mul_small c.inv
  have s3 : Small atTop (fun i => (μ i).prod (NL (E i))) fun i _ => d i * (κ i - 1) := small_det (kappa_lim c hn)
  have t6 := (t3.sub s1.tight).sub s2.tight
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ∀ i, (E i × Dir (E i)) × (E i × E i) → ℝ × ℝ × ℝ × ℝ × ℝ × ℝ, ξ = fun i p =>
    (‖p.1.1‖ ^ 2 - R, ⟪p.1.1, (p.1.2 : E i)⟫, ⟪p.2.1, (p.1.2 : E i)⟫ / d i, ⟪p.2.1, n i p.1⟫ / d i,
      out (p.1.2 : E i) (n i p.1) p.2.1 / d i ^ 2 - 1, κ i - 1) := ⟨_, rfl⟩
  have eT : ∀ i (p : (E i × Dir (E i)) × (E i × E i)), d i * (out (p.1.2 : E i) (n i p.1) p.2.1 / d i ^ 2 - 1) =
      Yn (d i) p.2.1 - ⟪p.2.1, (p.1.2 : E i)⟫ * ⟪p.2.1, (p.1.2 : E i)⟫ * (d i)⁻¹ -
        ⟪p.2.1, n i p.1⟫ * ⟪p.2.1, n i p.1⟫ * (d i)⁻¹ := fun i p => by
    have := (c.d0 i).ne'
    simp only [out, Yn]; field_simp; ring
  have eξ : ∀ i (p : (E i × Dir (E i)) × (E i × E i)), d i • ξ i p = (zR (d i) R p.1, zQ (d i) p.1, ⟪p.2.1, (p.1.2 : E i)⟫,
      ⟪p.2.1, n i p.1⟫, Yn (d i) p.2.1 - ⟪p.2.1, (p.1.2 : E i)⟫ * ⟪p.2.1, (p.1.2 : E i)⟫ * (d i)⁻¹ -
        ⟪p.2.1, n i p.1⟫ * ⟪p.2.1, n i p.1⟫ * (d i)⁻¹, d i * (κ i - 1)) := fun i p => by
    have := (c.d0 i).ne'
    rw [hξ]
    simp only [Prod.smul_mk, smul_eq_mul, eT, zR, zQ, mul_div_cancel₀ _ this]
  have tξ : Tight atTop (fun i => (μ i).prod (NL (E i))) fun i p => d i • ξ i p := by
    simp only [eξ]
    exact tight_prod t4 (tight_prod t5 (tight_prod t1 (tight_prod t2 (tight_prod t6 s3.tight))))
  have F := RadiusFluct.frechet_small hL c.dim tξ
  have e0 : eS h σ (R, 0, 0, 0, 1, 1) = -(h / 2) := by
    have := eD_limit (R := R) (Q := 0) hP.h0 hP.hσ (by simpa using c.R0.le)
    simp only [eS]; rw [this, he]
  have F2 := (F.sub ((s1.add s2).const_mul (ct h σ R))).add (s3.const_mul (ck h σ R))
  refine small_good F2 (good := fun i p => 0 < out (p.1.2 : E i) (n i p.1) p.2.1 / d i ^ 2) ?_ (.of_forall fun i p hp => ?_)
  · have sT : Small atTop (fun i => (μ i).prod (NL (E i))) fun i p => (d i)⁻¹ *
        (Yn (d i) p.2.1 - ⟪p.2.1, (p.1.2 : E i)⟫ * ⟪p.2.1, (p.1.2 : E i)⟫ * (d i)⁻¹ -
          ⟪p.2.1, n i p.1⟫ * ⟪p.2.1, n i p.1⟫ * (d i)⁻¹) := c.inv.mul_tight t6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (sT 1 one_pos) (fun _ => zero_le) fun i => ?_
    refine mono_set _ fun p hp => ?_
    have := (c.d0 i).ne'
    beta_reduce
    rw [← eT, ← mul_assoc, inv_mul_cancel₀ this, one_mul, norm_eq_abs, le_abs]
    right; linarith
  · have k := kick_eS (κ := κ i) hP.h0 hP.hσ (c.d0 i) (by linarith [(c.par i).k1]) p.1 p.2.1 (hn.one i p.1) (hn.perp i p.1)
        (hn.dec i p.1) hp
    have arg : ((‖p.1.1‖ ^ 2, ⟪p.1.1, (p.1.2 : E i)⟫, ⟪p.2.1, (p.1.2 : E i)⟫ / d i, ⟪p.2.1, n i p.1⟫ / d i,
        out (p.1.2 : E i) (n i p.1) p.2.1 / d i ^ 2, κ i) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) = (R, 0, 0, 0, 1, 1) + ξ i p := by
      rw [hξ]; simp
    rw [zQ, k, arg, e0]
    have l1 : d i * L (ξ i p) = L (d i • ξ i p) := by rw [map_smul, smul_eq_mul]
    simp only [smul_eq_mul]
    rw [mul_sub, l1, eξ, eL, om]
    simp only [Yn]
    have := (c.d0 i).ne'
    field_simp
    ring

omit hn [∀ i, IsProbabilityMeasure (μ i)] in
theorem nu_lim : Tendsto (fun i => ν i * d i) atTop (𝓝 √T) := by
  have := (continuous_sqrt.tendsto T).comp c.refr
  refine this.congr fun i => ?_
  simp only [Function.comp_apply]
  rw [← mul_pow, sqrt_sq (mul_nonneg (c.par i).hν (c.par i).hd)]

theorem om_tight : Tight atTop (fun i => (μ i).prod (NL (E i))) fun i p => om h σ R (d i) (p.1.2 : E i) (n i p.1) p.2.1 := by
  have mu : ∀ i, Measurable fun s : E i × Dir (E i) => (s.2 : E i) := fun i => measurable_subtype_coe.comp measurable_snd
  have t1 := tight_fst (μ := μ) mu fun i s => unit_dir s.2
  have t2 := tight_fst (μ := μ) hn.meas hn.one
  refine (((t1.const_mul (ca h σ R)).add (t2.const_mul (cb h σ R))).add (c.y1.const_mul (ct h σ R))).of_le
    (.of_forall fun i p => le_of_eq ?_)
  have := (c.d0 i).ne'
  congr 1
  simp only [om, Yn]; field_simp

theorem kick_tight : Tight atTop (fun i => (μ i).prod (NL (E i))) fun i p => zQ (d i) (ks h σ (d i) (κ i) p.1 p.2.1) := by
  have a := ((((c.fst c.tR).const_mul (cR h σ R)).add ((c.fst c.tQ).const_mul (cQ h σ R))).add (om_tight c hn)).add
      (kick_small c hn).tight
  refine a.of_le (.of_forall fun i p => le_of_eq ?_)
  congr 1; ring

theorem rad_tight : Tight atTop (fun i => (μ i).prod (NL (E i))) fun i p => zR (d i) R (ks h σ (d i) (κ i) p.1 p.2.1) := by
  simp only [kick_rad]
  exact ((c.fst c.tR).add ((c.fst c.tQ).const_mul h)).add ((kick_tight c hn).const_mul h)

/-- **The refresh.** -/
theorem refresh_small : Small atTop (fun i => (μ i).prod (NL (E i))) fun i p =>
    zQ (d i) (step h σ (d i) (κ i) (ν i) p.1 p.2) - rf T * (zQ (d i) (ks h σ (d i) (κ i) p.1 p.2.1) +
      √T * √R * ⟪p.2.2, n i (ks h σ (d i) (κ i) p.1 p.2.1)⟫) := by
  have mk : ∀ i, Measurable fun q : (E i × Dir (E i)) × E i => ks h σ (d i) (κ i) q.1 q.2 := fun i => ks_meas _ _ _ _
  have w1 := tight_snd (μ := μ) (v := fun i q => ((ks h σ (d i) (κ i) q.1 q.2).2 : E i))
    (fun i => measurable_subtype_coe.comp (measurable_snd.comp (mk i))) fun i q => unit_dir _
  have w2 := tight_snd (μ := μ) (v := fun i q => n i (ks h σ (d i) (κ i) q.1 q.2)) (fun i => (hn.meas i).comp (mk i))
      fun i q => hn.one _ _
  have nd := nu_lim c
  have nu0 : Tendsto ν atTop (𝓝 0) := by
    have := nd.mul (tendsto_inv_atTop_zero.comp c.dim)
    rw [mul_zero] at this
    refine this.congr fun i => ?_
    simp only [Function.comp_apply]
    rw [mul_assoc, mul_inv_cancel₀ (c.d0 i).ne', mul_one]
  have sν : Small atTop (fun i => (μ i).prod (NL (E i))) fun i _ => ν i := small_det nu0
  obtain ⟨A, hA⟩ : ∃ A : ∀ i, (E i × Dir (E i)) × (E i × E i) → ℝ, A = fun i p =>
    ν i * ⟪p.2.2, ((ks h σ (d i) (κ i) p.1 p.2.1).2 : E i)⟫ := ⟨_, rfl⟩
  have sA : Small atTop (fun i => (μ i).prod (NL (E i))) A := by rw [hA]; exact sν.mul_tight w1
  have sm : Small atTop (fun i => (μ i).prod (NL (E i))) fun i _ => ν i * d i - √T :=
    small_det (by simpa using nd.sub_const √T)
  have sT : Small atTop (fun i => (μ i).prod (NL (E i))) fun i _ => ν i ^ 2 * d i ^ 2 - T :=
    small_det (by simpa using c.refr.sub_const T)
  have tT : Tight atTop (fun i => (μ i).prod (NL (E i))) fun i _ => ν i ^ 2 * d i ^ 2 :=
    tight_bdd (C := T + 1) (.of_forall fun i _ => by
      have := abs_le.mp (c.par i).hνT
      rw [norm_eq_abs, abs_of_nonneg (by positivity)]; linarith)
  have sY : Small atTop (fun i => (μ i).prod (NL (E i))) fun i p => ν i ^ 2 * d i ^ 2 * Yn (d i) p.2.2 * (d i)⁻¹ :=
    (tT.mul c.y2).mul_small c.inv
  have tZ := kick_tight c hn
  have sq1 : Small atTop (fun i => (μ i).prod (NL (E i))) fun i p =>
      (zR (d i) R (ks h σ (d i) (κ i) p.1 p.2.1)) * (d i)⁻¹ - zQ (d i) (ks h σ (d i) (κ i) p.1 p.2.1) * (d i)⁻¹ *
        (zQ (d i) (ks h σ (d i) (κ i) p.1 p.2.1) * (d i)⁻¹) :=
    ((rad_tight c hn).mul_small c.inv).sub ((tZ.mul_small c.inv).mul_tight (tZ.mul_small c.inv).tight)
  obtain ⟨V, hV⟩ : ∃ V : ∀ i, (E i × Dir (E i)) × (E i × E i) → ℝ × ℝ × ℝ × ℝ, V = fun i p =>
    ((1 + T) + (2 * A i p + (ν i ^ 2 * d i ^ 2 - T) + ν i ^ 2 * d i ^ 2 * Yn (d i) p.2.2 * (d i)⁻¹), A i p, ν i * d i,
      ‖(ks h σ (d i) (κ i) p.1 p.2.1).1‖ ^ 2 - ⟪(ks h σ (d i) (κ i) p.1 p.2.1).1, ((ks h σ (d i) (κ i) p.1 p.2.1).2 : E i)⟫
          ^ 2) :=
    ⟨_, rfl⟩
  have eq1 : ∀ i (p : (E i × Dir (E i)) × (E i × E i)), ‖(ks h σ (d i) (κ i) p.1 p.2.1).1‖ ^ 2 -
      ⟪(ks h σ (d i) (κ i) p.1 p.2.1).1, ((ks h σ (d i) (κ i) p.1 p.2.1).2 : E i)⟫ ^ 2 - R =
      (zR (d i) R (ks h σ (d i) (κ i) p.1 p.2.1)) * (d i)⁻¹ - zQ (d i) (ks h σ (d i) (κ i) p.1 p.2.1) * (d i)⁻¹ *
        (zQ (d i) (ks h σ (d i) (κ i) p.1 p.2.1) * (d i)⁻¹) := fun i p => by
    have := (c.d0 i).ne'
    simp only [zR, zQ]; field_simp; ring
  have sV : Small atTop (fun i => (μ i).prod (NL (E i))) fun i p => V i p - (1 + T, 0, √T, R) := by
    have k := RadiusLimit.small_prod (((sA.const_mul 2).add sT).add sY)
        (RadiusLimit.small_prod sA (RadiusLimit.small_prod sm sq1))
    refine k.of_le (.of_forall fun i p => le_of_eq ?_)
    congr 1
    rw [hV]
    simp only [Prod.mk_sub_mk, sub_zero, eq1, add_sub_cancel_left]
  have T0 : 0 ≤ T := (c.par 0).hT
  have g1 := sV.cont (g := fun v : ℝ × ℝ × ℝ × ℝ => (1 + v.2.1) / √v.1) (by
    have a1 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ => 1 + v.2.1) (1 + T, 0, √T, R) := by fun_prop
    have a2 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ => √v.1) (1 + T, 0, √T, R) := by fun_prop
    exact a1.div a2 (sqrt_pos.mpr (by simp only; linarith)).ne')
  have g2 := sV.cont (g := fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.1 * √v.2.2.2 / √v.1) (by
    have a1 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ => v.2.2.1 * √v.2.2.2) (1 + T, 0, √T, R) := by fun_prop
    have a2 : ContinuousAt (fun v : ℝ × ℝ × ℝ × ℝ => √v.1) (1 + T, 0, √T, R) := by fun_prop
    exact a1.div a2 (sqrt_pos.mpr (by simp only; linarith)).ne')
  refine small_good ((g1.mul_tight tZ).add (g2.mul_tight w2))
    (good := fun i p => ((ks h σ (d i) (κ i) p.1 p.2.1).2 : E i) + ν i • p.2.2 ≠ 0) ?_ (.of_forall fun i p hp => ?_)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (sA 1 one_pos) (fun _ => zero_le) fun i => ?_
    refine mono_set _ fun p hp => ?_
    rw [not_not] at hp
    have k : ⟪((ks h σ (d i) (κ i) p.1 p.2.1).2 : E i) + ν i • p.2.2, ((ks h σ (d i) (κ i) p.1 p.2.1).2 : E i)⟫ = 0 := by
      rw [hp, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, unit_dir] at k
    have : A i p = -1 := by rw [hA]; linarith
    rw [this]; simp
  · have k := refresh_eq (h := h) (σ := σ) (d := d i) (κ := κ i) (ν := ν i) p.1 p.2.1 p.2.2 (hn.one i _) (hn.perp i _)
        (hn.dec i _) hp
    have eS' : (1 + ν i * ⟪p.2.2, ((ks h σ (d i) (κ i) p.1 p.2.1).2 : E i)⟫) ^ 2 +
        (ν i * ⟪p.2.2, n i (ks h σ (d i) (κ i) p.1 p.2.1)⟫) ^ 2 +
        ν i ^ 2 * out ((ks h σ (d i) (κ i) p.1 p.2.1).2 : E i) (n i (ks h σ (d i) (κ i) p.1 p.2.1)) p.2.2 = (V i p).1 := by
      have := (c.d0 i).ne'
      rw [hV, hA]
      simp only [out, Yn]; field_simp; ring
    have e2 : (V i p).2.1 = ν i * ⟪p.2.2, ((ks h σ (d i) (κ i) p.1 p.2.1).2 : E i)⟫ := by rw [hV, hA]
    have e3 : (V i p).2.2.1 = ν i * d i := by rw [hV]
    have e4 : (V i p).2.2.2 = ‖(ks h σ (d i) (κ i) p.1 p.2.1).1‖ ^ 2 -
        ⟪(ks h σ (d i) (κ i) p.1 p.2.1).1, ((ks h σ (d i) (κ i) p.1 p.2.1).2 : E i)⟫ ^ 2 := by rw [hV]
    rw [zQ, k, refr, eS', e2, e3, e4]
    simp only [rf, zQ]
    ring

end steps

end RTS.RadiusOsc
