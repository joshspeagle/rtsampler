import RTS.Concentration.FixedStep.RotationInvariantStationary

/-!
# Rotational symmetry (paper: `ss:noise`, `ss:concentration`)

* `coord_moments`: a law on `E` that is invariant under rotations has coordinate means zero and coordinate variances `E |x|²
  / D`.
* `unique_inv`: the only stationary law of a chain that commutes with rotations is invariant under rotations.
* `obs_law`, `markov`: the law of `(|x|²/D, x·u/√D)` after a noisy step depends on the state only through these two numbers,
  so they form a two-dimensional Markov chain with the transition kernel `Qk`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.TextNoiseSym

open Sampler NoisyStep StepMoments Existence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Rotations between states -/

/-- Two vectors of the same length are exchanged by a reflection, which fixes everything orthogonal to their difference. -/
theorem exists_refl {a b : E} (h : ‖a‖ = ‖b‖) : ∃ g : E ≃ₗᵢ[ℝ] E, g a = b ∧ ∀ v, ⟪v, a - b⟫ = 0 → g v = v := by
  refine ⟨(ℝ ∙ (a - b))ᗮ.reflection, Submodule.reflection_sub h, fun v hv => ?_⟩
  rw [Submodule.reflection_eq_self_iff, Submodule.mem_orthogonal_singleton_iff_inner_left]
  exact hv

/-- States with the same `(|x|², x·u)` are rotations of each other. -/
theorem exists_rot {s s' : E × Dir E} (h : obs s = obs s') : ∃ g : E ≃ₗᵢ[ℝ] E, rotS g s = s' := by
  have h1 : ‖s.1‖ = ‖s'.1‖ := by
    have : ‖s.1‖ ^ 2 = ‖s'.1‖ ^ 2 := congrArg Prod.fst h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp this
  have h2 : ⟪s.1, (s.2 : E)⟫ = ⟪s'.1, (s'.2 : E)⟫ := congrArg Prod.snd h
  obtain ⟨g1, a1, -⟩ := exists_refl (a := (s.2 : E)) (b := (s'.2 : E)) (by rw [norm_dir, norm_dir])
  obtain ⟨g2, a2, b2⟩ := exists_refl (a := g1 s.1) (b := s'.1) (by rw [g1.norm_map, h1])
  have h3 : g2 (s'.2 : E) = s'.2 := b2 _ (by
    rw [inner_sub_right, ← a1, g1.inner_map_map, real_inner_comm, h2, a1, real_inner_comm, sub_self])
  refine ⟨g1.trans g2, Prod.ext a2 (Subtype.ext ?_)⟩
  change g2 (g1 (s.2 : E)) = s'.2
  rw [a1, h3]

theorem obs_rot (g : E ≃ₗᵢ[ℝ] E) (s : E × Dir E) : obs (rotS g s) = obs s := by
  change (‖g s.1‖ ^ 2, ⟪g s.1, g (s.2 : E)⟫) = _
  rw [g.norm_map, g.inner_map_map]; rfl

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Coordinate moments -/

/-- **Coordinate variances** (`eq:bias`): under a law that is invariant under rotations every coordinate `x·a`, `|a| = 1`,
has mean zero and the variance `E |x|² / D`. -/
theorem coord_moments [Nontrivial E] {μ : Measure E} [IsProbabilityMeasure μ] (hμ : ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ)
    (h2 : Integrable (fun x : E => ‖x‖ ^ 2) μ) {a : E} (ha : ‖a‖ = 1) :
    ∫ x, ⟪x, a⟫ ∂μ = 0 ∧ ∫ x, ⟪x, a⟫ ^ 2 ∂μ = (∫ x, ‖x‖ ^ 2 ∂μ) / Module.finrank ℝ E ∧
      Var[fun x => ⟪x, a⟫; μ] = (∫ x, ‖x‖ ^ 2 ∂μ) / Module.finrank ℝ E := by
  have tr : ∀ (g : E ≃ₗᵢ[ℝ] E) (f : E → ℝ), Continuous f → ∫ x, f (g x) ∂μ = ∫ x, f x ∂μ := fun g f hf => by
    conv_rhs => rw [← hμ g]
    rw [integral_map g.continuous.measurable.aemeasurable hf.aestronglyMeasurable]
  have m0 : ∫ x, ⟪x, a⟫ ∂μ = 0 := by
    have h := tr (LinearIsometryEquiv.neg ℝ) (fun x => ⟪x, a⟫) (by fun_prop)
    simp only [LinearIsometryEquiv.coe_neg, inner_neg_left, integral_neg] at h
    linarith
  have same : ∀ b : E, ‖b‖ = 1 → ∫ x, ⟪x, b⟫ ^ 2 ∂μ = ∫ x, ⟪x, a⟫ ^ 2 ∂μ := fun b hb => by
    obtain ⟨g, e, -⟩ := exists_refl (a := b) (b := a) (by rw [ha, hb])
    have h := tr g (fun x => ⟪x, a⟫ ^ 2) (by fun_prop)
    rw [← h]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ⟪x, b⟫ ^ 2 = ⟪g x, a⟫ ^ 2
    rw [← e, g.inner_map_map]
  have i2 : ∀ b : E, ‖b‖ = 1 → Integrable (fun x => ⟪x, b⟫ ^ 2) μ := fun b hb =>
    h2.mono' (by fun_prop) (.of_forall fun x => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have := abs_real_inner_le_norm x b
      rw [hb, mul_one] at this
      gcongr)
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  have s2 : ∫ x, ⟪x, a⟫ ^ 2 ∂μ = (∫ x, ‖x‖ ^ 2 ∂μ) / Module.finrank ℝ E := by
    let b := stdOrthonormalBasis ℝ E
    have e : ∀ x : E, ‖x‖ ^ 2 = ∑ i, ⟪x, b i⟫ ^ 2 := fun x => by
      rw [← b.sum_sq_norm_inner_left x]
      exact Finset.sum_congr rfl fun i _ => by rw [norm_eq_abs, sq_abs]
    rw [eq_div_iff D0.ne']
    simp only [e]
    rw [integral_finsetSum _ fun i _ => i2 _ (b.norm_eq_one i), Finset.sum_congr rfl fun i _ => same _ (b.norm_eq_one i)]
    simp; ring
  refine ⟨m0, s2, ?_⟩
  rw [variance_eq_integral (by fun_prop), m0, ← s2]
  simp

/-- The only stationary law of a chain that commutes with the rotations is invariant under rotations. -/
theorem unique_inv {X : Type*} [MeasurableSpace X] {T : Measure X → Measure X} {g : X → X} (hg : Measurable g)
    (hT : ∀ μ : Measure X, IsProbabilityMeasure μ → T (μ.map g) = (T μ).map g) {μ : Measure X} [IsProbabilityMeasure μ]
    (hs : T μ = μ) (hu : ∀ ν : Measure X, IsProbabilityMeasure ν → T ν = ν → ν = μ) : μ.map g = μ :=
  hu _ ((Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr inferInstance) (by rw [hT μ inferInstance, hs])

/-! ### The reduced chain -/

variable {h σ d κ ν : ℝ}

/-- The noise law is invariant under rotations. -/
theorem noise_inv (g : E ≃ₗᵢ[ℝ] E) : MeasurePreserving (Prod.map g g : E × E → E × E) (NL E) (NL E) := by
  have m := g.continuous.measurable
  refine ⟨m.prodMap m, ?_⟩
  rw [NL, ← Measure.map_prod_map _ _ m m, stdGaussian_map]

/-- **The next `(|x|²/D, x·u/√D)` depends on the state only through the present one** (`lem:apx-reduced`(i),
`ss:concentration`). -/
theorem obs_law {s s' : E × Dir E} (hs : obs s = obs s') {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (obs (step h σ d κ ν s ω)) ∂NL E = ∫⁻ ω, f (obs (step h σ d κ ν s' ω)) ∂NL E := by
  obtain ⟨g, rfl⟩ := exists_rot hs
  have m : Measurable fun ω : E × E => f (obs (step h σ d κ ν (rotS g s) ω)) :=
    hf.comp (measurable_obs.comp (measurable_step.comp measurable_prodMk_left))
  rw [← (noise_inv g).lintegral_comp m]
  refine lintegral_congr fun ω => ?_
  change _ = f (obs (step h σ d κ ν (rotS g s) (g ω.1, g ω.2)))
  rw [step_rot, obs_rot]

/-- A state with prescribed `(|x|², x·u) = (R, q)`, `q² ≤ R`, in the plane of two orthonormal vectors. -/
noncomputable def sec (u n : Dir E) (z : ℝ × ℝ) : E × Dir E := (z.2 • (u : E) + √(z.1 - z.2 ^ 2) • (n : E), u)

theorem obs_sec {u n : Dir E} (hun : ⟪(u : E), (n : E)⟫ = 0) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) : obs (sec u n z) = z := by
  have hq : √(z.1 - z.2 ^ 2) ^ 2 = z.1 - z.2 ^ 2 := sq_sqrt (by linarith)
  have e1 : ‖z.2 • (u : E) + √(z.1 - z.2 ^ 2) • (n : E)‖ ^ 2 = z.1 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hun, norm_dir, norm_dir,
      mul_one, mul_one, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, hq]
    ring
  have e2 : ⟪z.2 • (u : E) + √(z.1 - z.2 ^ 2) • (n : E), (u : E)⟫ = z.2 := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm (u : E) n, hun,
      real_inner_self_eq_norm_sq, norm_dir]
    ring
  exact Prod.ext e1 e2

theorem measurable_sec (u n : Dir E) : Measurable (sec u n) := by unfold sec; fun_prop

/-- Transition kernel of `(|x|²/D, x·u/√D)`. -/
noncomputable def Qk (h σ d κ ν : ℝ) (u n : Dir E) : Kernel (ℝ × ℝ) (ℝ × ℝ) where
  toFun z := (NL E).map fun ω => obs (step h σ d κ ν (sec u n z) ω)
  measurable' := by
    have m : Measurable fun p : (ℝ × ℝ) × (E × E) => obs (step h σ d κ ν (sec u n p.1) p.2) :=
      measurable_obs.comp (measurable_step.comp (((measurable_sec u n).comp measurable_fst).prodMk measurable_snd))
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have e : ∀ z, (NL E).map (fun ω => obs (step h σ d κ ν (sec u n z) ω)) t =
        ∫⁻ ω, t.indicator 1 (obs (step h σ d κ ν (sec u n z) ω)) ∂NL E := fun z => by
      have mz : Measurable fun ω => obs (step h σ d κ ν (sec u n z) ω) :=
        measurable_obs.comp (measurable_step.comp measurable_prodMk_left)
      rw [← lintegral_indicator_one ht, lintegral_map (measurable_one.indicator ht) mz]
    simp only [e]
    exact ((measurable_one.indicator ht).comp m).lintegral_prod_right'

/-- **`(|x|²/D, x·u/√D)` is a Markov chain**: from every state the law of its next value is `Qk` at the present value, for every
dimension `D ≥ 2`. -/
theorem markov {u n : Dir E} (hun : ⟪(u : E), (n : E)⟫ = 0) (s : E × Dir E) :
    (NL E).map (fun ω => obs (step h σ d κ ν s ω)) = Qk h σ d κ ν u n (obs s) := by
  have mm : ∀ s : E × Dir E, Measurable fun ω : E × E => obs (step h σ d κ ν s ω) := fun s =>
    measurable_obs.comp (measurable_step.comp measurable_prodMk_left)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  change _ = ∫⁻ z, f z ∂((NL E).map fun ω => obs (step h σ d κ ν (sec u n (obs s)) ω))
  rw [lintegral_map hf (mm _), lintegral_map hf (mm _)]
  exact obs_law (obs_sec hun (obs_le s)).symm hf

end RTS.TextNoiseSym
