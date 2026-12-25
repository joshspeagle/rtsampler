import RTS.Langevin.RadialOscillator.RadialLimitSmallSteps
import RTS.HighDim.ExactGradients.ObservableAutocorrelations
import RTS.HighDim.ExactGradients.RefreshedRadiusFluctuations
import RTS.Concentration.UniformStep.UniformConcentration

/-!
# The radial fluctuations for `D → ∞` at fixed step (paper: `res:radial`)

`HDim` collects stationary chains with noisy gradients and partial refreshes at fixed `h, σ, T` whose dimension tends to
infinity, with the moment bounds of the concentration theorem. For them:

* `fixed_step`: the pair `((|x|² - E|x|²)/√D, x·u)`, read at any finite set of steps, converges in distribution to the
  stationary chain `z' = J z + N g` with normal noise (`RadiusOscLaw.JJ`, `RadiusOscLaw.NN`).
* `fixed_corr`: the autocorrelation of `|x|²` at lag `n` converges to that of the first component of the limit chain.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusOscDim

open Sampler NoisyStep StepMoments StepDrift LimitLinear CoordPath CoordWeak CoordProb RadiusOscLaw RadiusProcess RadiusLinPath
  RadiusCorr RadiusPair
open RadiusOsc (zR zQ zR_meas zQ_meas)
open DstarJoint (rad)
open Langevin (corr)

/-- Stationary chains at fixed `h`, `σ` and `T` whose dimension tends to infinity, with the moment bounds of the concentration
theorem (`DstarUniform.uniform`). -/
structure HDim (h σ T R : ℝ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ)
    (μ : ∀ i, Measure (E i × Dir (E i))) : Prop where
  R0 : 0 < R
  fix : Fl h σ T (R, 0) = (R, 0)
  par : ∀ i, Par (E i) h σ T (d i) (κ i) (ν i)
  dim : Tendsto d atTop atTop
  refr : Tendsto (fun i => ν i ^ 2 * d i ^ 2) atTop (𝓝 T)
  stat : ∀ i, Stationary h σ (d i) (κ i) (ν i) (μ i)
  mom : ∃ C, 0 ≤ C ∧ ∀ᶠ i in atTop, ∫⁻ s, ENNReal.ofReal (rad R (obs s) ^ 4) ∂μ i ≤ ENNReal.ofReal (C * (1 / d i) ^ 4)
  int : ∀ᶠ i in atTop, Integrable (fun s => ‖s.1‖ ^ 2) (μ i)
  mean : ∃ C, 0 ≤ C ∧ ∀ᶠ i in atTop, |∫ s, ‖s.1‖ ^ 2 ∂μ i - R| ≤ C / d i ^ 2

section single
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem rad_four (R : ℝ) (s : E × Dir E) : rad R (obs s) ^ 4 = ((‖s.1‖ ^ 2 - R) ^ 2 + ⟪s.1, (s.2 : E)⟫ ^ 2) ^ 2 := by
  have : rad R (obs s) ^ 4 = (rad R (obs s) ^ 2) ^ 2 := by ring
  rw [this, rad, sq_sqrt (by positivity)]; rfl

theorem zR_four (d R : ℝ) (s : E × Dir E) : zR d R s ^ 4 ≤ d ^ 4 * rad R (obs s) ^ 4 := by
  rw [rad_four, zR, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [sq_nonneg (‖s.1‖ ^ 2 - R), sq_nonneg ⟪s.1, (s.2 : E)⟫,
      mul_nonneg (sq_nonneg (‖s.1‖ ^ 2 - R)) (sq_nonneg ⟪s.1, (s.2 : E)⟫)]

theorem zQ_four (d R : ℝ) (s : E × Dir E) : zQ d s ^ 4 ≤ d ^ 4 * rad R (obs s) ^ 4 := by
  rw [rad_four, zQ, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [sq_nonneg (‖s.1‖ ^ 2 - R), sq_nonneg ⟪s.1, (s.2 : E)⟫,
      mul_nonneg (sq_nonneg (‖s.1‖ ^ 2 - R)) (sq_nonneg ⟪s.1, (s.2 : E)⟫)]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem lint_four {d R C : ℝ} (hd : 0 < d) {μ : Measure (E × Dir E)} {f : E × Dir E → ℝ}
    (hf : ∀ s, f s ^ 4 ≤ d ^ 4 * rad R (obs s) ^ 4)
    (h : ∫⁻ s, ENNReal.ofReal (rad R (obs s) ^ 4) ∂μ ≤ ENNReal.ofReal (C * (1 / d) ^ 4)) :
    ∫⁻ s, ENNReal.ofReal (f s ^ 4) ∂μ ≤ ENNReal.ofReal C := by
  calc ∫⁻ s, ENNReal.ofReal (f s ^ 4) ∂μ ≤ ∫⁻ s, ENNReal.ofReal (d ^ 4) * ENNReal.ofReal (rad R (obs s) ^ 4) ∂μ :=
      lintegral_mono fun s => by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hf s)
    _ = ENNReal.ofReal (d ^ 4) * ∫⁻ s, ENNReal.ofReal (rad R (obs s) ^ 4) ∂μ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (d ^ 4) * ENNReal.ofReal (C * (1 / d) ^ 4) := by gcongr
    _ = ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp

end single

/-! ### The law at chosen steps -/

section at_steps
variable {S Ω F : Type*} [MeasurableSpace S] [MeasurableSpace Ω] [MeasurableSpace F] [NormedAddCommGroup F] [BorelSpace F]
  [SecondCountableTopology F] {Φ : S × Ω → S}

theorem atK_meas (hΦ : Measurable Φ) {a : S → F} (ma : Measurable a) {m : ℕ} (k : Fin m → ℕ) :
    Measurable fun (p : S × (ℕ → Ω)) (q : Fin m) => a (run Φ p.1 p.2 (k q)) :=
  measurable_pi_iff.mpr fun q => ma.comp (measurable_run hΦ (k q))

/-- The joint law of the observable `a` at the steps `k`. -/
noncomputable def atK (hΦ : Measurable Φ) {a : S → F} (ma : Measurable a) (N : Measure Ω) (μ : Measure S)
    [IsProbabilityMeasure N]
    [IsProbabilityMeasure μ] {m : ℕ} (k : Fin m → ℕ) : ProbabilityMeasure (Fin m → F) :=
  ⟨(μ.prod (seqL N)).map fun p q => a (run Φ p.1 p.2 (k q)),
    (Measure.isProbabilityMeasure_map_iff (atK_meas hΦ ma k).aemeasurable).mpr inferInstance⟩

theorem atK_fdd (hΦ : Measurable Φ) {a : S → F} (ma : Measurable a) (N : Measure Ω) (μ : Measure S) [IsProbabilityMeasure N]
    [IsProbabilityMeasure μ] {m n : ℕ} (k : Fin m → ℕ) (hk : ∀ q, k q < n + 1) :
    (fdd hΦ ma N μ n).map (fun z : Fin (n + 1) → F => fun q => z ⟨k q, hk q⟩) = atK hΦ ma N μ k := by
  have m1 : Measurable fun z : Fin (n + 1) → F => fun q => z ⟨k q, hk q⟩ := measurable_pi_iff.mpr fun q => measurable_pi_apply _
  exact ProbabilityMeasure.toMeasure_injective (Measure.map_map m1 (measurable_path hΦ ma n))

theorem atK_lim {S Ω : ℕ → Type*} [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (Ω i)] {Φ : ∀ i, S i × Ω i → S i}
    {S' Ω' : Type*} [MeasurableSpace S'] [MeasurableSpace Ω'] {Φ' : S' × Ω' → S'}
    {N : ∀ i, Measure (Ω i)} {μ : ∀ i, Measure (S i)} [∀ i, IsProbabilityMeasure (N i)] [∀ i, IsProbabilityMeasure (μ i)]
    {N' : Measure Ω'} {μ' : Measure S'} [IsProbabilityMeasure N'] [IsProbabilityMeasure μ'] {a : ∀ i, S i → F} {a' : S' → F}
    (hΦ : ∀ i, Measurable (Φ i)) (ma : ∀ i, Measurable (a i)) (hΦ' : Measurable Φ') (ma' : Measurable a')
    (lim : ∀ n, Tendsto (fun i => fdd (hΦ i) (ma i) (N i) (μ i) n) atTop (𝓝 (fdd hΦ' ma' N' μ' n))) {m : ℕ} (k : Fin m → ℕ) :
    Tendsto (fun i => atK (hΦ i) (ma i) (N i) (μ i) k) atTop (𝓝 (atK hΦ' ma' N' μ' k)) := by
  have hk : ∀ q, k q < Finset.univ.sup k + 1 := fun q => Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ q))
  have cg : Continuous fun z : Fin (Finset.univ.sup k + 1) → F => fun q => z ⟨k q, hk q⟩ :=
      continuous_pi fun q => continuous_apply _
  have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (lim (Finset.univ.sup k)) cg
  rw [atK_fdd hΦ' ma' N' μ' k hk] at h
  exact h.congr fun i => atK_fdd (hΦ i) (ma i) (N i) (μ i) k hk

end at_steps

section chain
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The law of the pair `(d (|X|² - m), d X·u)` along the chain at the steps `k`, for the start law `μ`. In the unscaled position
`x = √D X` and with `m = E|x|²/D` the pair is `((|x|² - E|x|²)/√D, x·u)`. -/
noncomputable def radAt (h σ d κ ν m : ℝ) (μ : Measure (E × Dir E)) [IsProbabilityMeasure μ] {n : ℕ} (k : Fin n → ℕ) :
    ProbabilityMeasure (Fin n → F2) :=
  atK (Φ := fun p : (E × Dir E) × (E × E) => step h σ d κ ν p.1 p.2) measurable_step (zz_meas d m) (NL E) μ k

/-- The autocorrelation of `|x|²` along the chain at lag `n`. -/
noncomputable def radCorr (h σ d κ ν : ℝ) (μ : Measure (E × Dir E)) (n : ℕ) : ℝ :=
  corr (μ.prod (seqL (NL E))) (fun p => ‖p.1.1‖ ^ 2) fun p =>
    ‖(run (fun q : (E × Dir E) × (E × E) => step h σ d κ ν q.1 q.2) p.1 p.2 n).1‖ ^ 2

end chain

theorem atS_atK {r m : ℕ} (A N : Matrix (Fin 2) (Fin 2) ℝ) (b : Matrix (Fin 2) (Fin r) ℝ) (k : Fin m → ℕ) :
    atS A N b k = atK (G_meas (opL A)) measurable_id (gk N) (gk b) k := rfl

variable {h σ T R : ℝ} {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] {d κ ν : ℕ → ℝ}
  {μ : ∀ i, Measure (E i × Dir (E i))} [∀ i, IsProbabilityMeasure (μ i)]

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- Bounded fourth moments of the two fluctuations. -/
theorem HDim.four (c : HDim h σ T R E d κ ν μ) : ∃ C, 0 ≤ C ∧ ∀ᶠ i in atTop, ∫⁻ s, ENNReal.ofReal (zR (d i) R s ^ 4) ∂μ i ≤
    ENNReal.ofReal C ∧
    ∫⁻ s, ENNReal.ofReal (zQ (d i) s ^ 4) ∂μ i ≤ ENNReal.ofReal C := by
  obtain ⟨C, C0, hC⟩ := c.mom
  refine ⟨C, C0, hC.mono fun i hi => ?_⟩
  have d0 : 0 < d i := by linarith [(c.par i).d4]
  exact ⟨lint_four d0 (zR_four _ _) hi, lint_four d0 (zQ_four _ _) hi⟩

theorem tight_four {f : ∀ i, E i × Dir (E i) → ℝ} (mf : ∀ i, Measurable (f i)) {C : ℝ}
    (h : ∀ᶠ i in atTop, ∫⁻ s, ENNReal.ofReal (f i s ^ 4) ∂μ i ≤ ENNReal.ofReal C) : Tight atTop μ f := by
  refine tight_of_lintegral (B := 1 + ENNReal.ofReal C) (by simp) (fun i => (mf i).norm.aemeasurable) (h.mono fun i hi => ?_)
  calc ∫⁻ s, ENNReal.ofReal (‖f i s‖ ^ 2) ∂μ i ≤ ∫⁻ s, (1 + ENNReal.ofReal (f i s ^ 4)) ∂μ i := lintegral_mono fun s => by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (f i s ^ 2 - 1)]
    _ = 1 + ∫⁻ s, ENNReal.ofReal (f i s ^ 4) ∂μ i := by rw [lintegral_add_left measurable_const]; simp
    _ ≤ _ := by gcongr

theorem HDim.reg (c : HDim h σ T R E d κ ν μ) : RadiusOsc.Reg h σ T R E d κ ν μ := by
  obtain ⟨C, -, hC⟩ := c.four
  exact ⟨c.R0, c.fix, c.par, c.dim, c.refr, tight_four (fun i => zR_meas _ _) (hC.mono fun i hi => hi.1),
    tight_four (fun i => zQ_meas _) (hC.mono fun i hi => hi.2)⟩

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- The mean of `|x|²/D` is close enough to the fixed point `R` for the centering. -/
theorem HDim.center (c : HDim h σ T R E d κ ν μ) : Tendsto (fun i => d i * (R - ∫ s, ‖s.1‖ ^ 2 ∂μ i)) atTop (𝓝 0) := by
  obtain ⟨C, C0, hC⟩ := c.mean
  refine squeeze_zero_norm' (hC.mono fun i hi => ?_) (tendsto_const_nhds.div_atTop c.dim : Tendsto (fun i => C / d i) atTop
      (𝓝 0))
  have d0 : 0 < d i := by linarith [(c.par i).d4]
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos d0, abs_sub_comm]
  calc d i * |∫ s, ‖s.1‖ ^ 2 ∂μ i - R| ≤ d i * (C / d i ^ 2) := by gcongr
    _ = C / d i := by field_simp

/-- Convergence of the paths for any admissible centering `m`. -/
theorem HDim.path (c : HDim h σ T R E d κ ν μ) {m : ℕ → ℝ} (hm : Tendsto (fun i => d i * (R - m i)) atTop (𝓝 0))
    (hA : ∀ i j, Tendsto (fun k => (JJ h σ T R ^ k) i j) atTop (𝓝 0)) {r : ℕ} {b : Matrix (Fin 2) (Fin r) ℝ}
    (st : JJ h σ T R * (b * bᵀ) * (JJ h σ T R)ᵀ + NN h σ T R * (NN h σ T R)ᵀ = b * bᵀ) (n : ℕ) :
    Tendsto (fun i => fdd (Φ := fun p : (E i × Dir (E i)) × (E i × E i) => step h σ (d i) (κ i) (ν i) p.1 p.2) measurable_step
      (zz_meas (d i) (m i)) (NL (E i)) (μ i) n) atTop (𝓝 (fdd (G_meas (opL (JJ h σ T R))) measurable_id (gk (NN h σ T R))
          (gk b) n)) := by
  have hΦ : ∀ i, Measurable fun p : (E i × Dir (E i)) × (E i × E i) => step h σ (d i) (κ i) (ν i) p.1 p.2 :=
      fun i => measurable_step
  have ma : ∀ i, Measurable (zz (E := E i) (d i) (m i)) := fun i => zz_meas _ _
  have o := one c.reg hm
  have tm : Tight atTop μ fun i s => zR (d i) (m i) s := by
    have t1 := c.reg.tR.add (small_det (P := μ) hm).tight
    refine t1.of_le (.of_forall fun i s => le_of_eq ?_)
    congr 1
    simp only [zR]; ring
  exact process hΦ c.stat ma o (start hΦ c.stat ma o (gk_stat st) (opL_stable hA) (tight_two tm c.reg.tQ)) n

/-- **The limit `D → ∞` at fixed step.** -/
theorem fixed_step (c : HDim h σ T R E d κ ν μ) (hA : ∀ i j, Tendsto (fun k => (JJ h σ T R ^ k) i j) atTop (𝓝 0)) {r : ℕ}
    {b : Matrix (Fin 2) (Fin r) ℝ} (st : JJ h σ T R * (b * bᵀ) * (JJ h σ T R)ᵀ + NN h σ T R * (NN h σ T R)ᵀ = b * bᵀ) {m : ℕ}
    (k : Fin m → ℕ) : Tendsto (fun i => radAt h σ (d i) (κ i) (ν i) (∫ s, ‖s.1‖ ^ 2 ∂μ i) (μ i) k) atTop
      (𝓝 (atS (JJ h σ T R) (NN h σ T R) b k)) :=
  atK_lim (fun _ => measurable_step) (fun _ => zz_meas _ _) _ _ (c.path c.center hA st) k

/-! ### The autocorrelations of the squared radius -/

/-- The first component of a normal vector. -/
theorem gk_fst {r : ℕ} (b : Matrix (Fin 2) (Fin r) ℝ) (h0 : 0 ≤ (b * bᵀ) 0 0) : (gk b).map (fun z : F2 => z 0) =
    gl ((b * bᵀ) 0 0) := by
  have m : Measurable fun z : F2 => z 0 := by fun_prop
  haveI : IsProbabilityMeasure ((gk b).map fun z : F2 => z 0) :=
      (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun u => ?_)
  have h := gk_cf b (WithLp.toLp 2 ![u, 0])
  rw [charFun_apply] at h
  rw [gl_cf h0, charFun_apply, integral_map m.aemeasurable (by fun_prop)]
  have e : ∀ z : F2, (⟪z, (WithLp.toLp 2 ![u, 0] : F2)⟫ : ℝ) = ⟪z 0, u⟫ := fun z => by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp
  simp only [e] at h
  rw [h]
  congr 2
  simp [qd]; ring

theorem gl_fourth {V : ℝ} (hV : 0 ≤ V) : ∃ B : ℝ, 0 ≤ B ∧ ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂gl V ≤ ENNReal.ofReal B := by
  have m : Measurable fun x : ℝ => √V * x := by fun_prop
  have I := HMCLimit.integrable_pow 4
  refine ⟨√V ^ 4 * ∫ x, x ^ 4 ∂gaussianReal 0 1, by positivity, ?_⟩
  rw [gl_eq hV, lintegral_map (by fun_prop) m]
  simp only [mul_pow]
  rw [← ofReal_integral_eq_lintegral_ofReal (I.const_mul _) (.of_forall fun x => by positivity), integral_const_mul]

/-- The joint law of the first component at two times. -/
theorem fdd_two {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} {μ : Measure S}
    [IsProbabilityMeasure N] [IsProbabilityMeasure μ] {a : S → F2} (hΦ : Measurable Φ) (ma : Measurable a) (n : ℕ)
    (cg : Continuous fun z : Fin (n + 1) → F2 => (z 0 0, z (Fin.last n) 0)) :
    (fdd hΦ ma N μ n).map (fun z : Fin (n + 1) → F2 => (z 0 0, z (Fin.last n) 0)) =
      pairL (μ.prod (seqL N)) (fun p => a p.1 0) fun p => a (run Φ p.1 p.2 n) 0 :=
  ProbabilityMeasure.toMeasure_injective (Measure.map_map cg.measurable (measurable_path hΦ ma n))

/-- **The autocorrelations of `|x|²` for `D → ∞` at fixed step.** -/
theorem fixed_corr (c : HDim h σ T R E d κ ν μ) (hA : ∀ i j, Tendsto (fun k => (JJ h σ T R ^ k) i j) atTop (𝓝 0)) {r : ℕ}
    {b : Matrix (Fin 2) (Fin r) ℝ} (st : JJ h σ T R * (b * bᵀ) * (JJ h σ T R)ᵀ + NN h σ T R * (NN h σ T R)ᵀ = b * bᵀ)
    (hS : 0 < (b * bᵀ) 0 0) (n : ℕ) :
    Tendsto (fun i => radCorr h σ (d i) (κ i) (ν i) (μ i) n) atTop (𝓝 (rho (JJ h σ T R) (b * bᵀ) n)) := by
  have hΦ : ∀ i, Measurable fun p : (E i × Dir (E i)) × (E i × E i) => step h σ (d i) (κ i) (ν i) p.1 p.2 :=
      fun i => measurable_step
  have cg : Continuous fun z : Fin (n + 1) → F2 => (z 0 0, z (Fin.last n) 0) := by fun_prop
  have k := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (c.path (m := fun _ => R) (by simp) hA st n) cg
  rw [fdd_two (G_meas (opL (JJ h σ T R))) measurable_id n cg] at k
  have k' : Tendsto (fun i => pairL ((μ i).prod (seqL (NL (E i)))) (fun p => zR (d i) R p.1) fun p => zR (d i) R
      (run (fun q : (E i × Dir (E i)) × (E i × E i) => step h σ (d i) (κ i) (ν i) q.1 q.2) p.1 p.2 n)) atTop
      (𝓝 (pairL ((gk b).prod (seqL (gk (NN h σ T R)))) (fun p => p.1 0) fun p => run (G (opL (JJ h σ T R))) p.1 p.2 n 0)) :=
    k.congr fun i => fdd_two (hΦ i) (zz_meas _ _) n cg
  have st0 := gk_stat st
  have mz : Measurable fun z : F2 => z 0 := by fun_prop
  have mg : ∀ i, Measurable fun s : E i × Dir (E i) => zR (d i) R s := fun i => zR_meas _ _
  have q : Measurable fun y : ℝ => ENNReal.ofReal (y ^ 4) := by fun_prop
  have mX : ∀ i, Measurable fun p : (E i × Dir (E i)) × (ℕ → E i × E i) => zR (d i) R p.1 := fun i => (mg i).comp measurable_fst
  have mY : ∀ i, Measurable fun p : (E i × Dir (E i)) × (ℕ → E i × E i) => zR (d i) R
      (run (fun q : (E i × Dir (E i)) × (E i × E i) => step h σ (d i) (κ i) (ν i) q.1 q.2) p.1 p.2 n) := fun i =>
    (mg i).comp (measurable_run (hΦ i) n)
  obtain ⟨C, C0, hC⟩ := c.four
  obtain ⟨B, B0, hB⟩ := gl_fourth hS.le
  -- the marginal laws of the limit
  obtain ⟨p1, p2⟩ := pair_marg (G_meas (opL (JJ h σ T R))) st0 n mz
  rw [gk_fst b hS.le] at p1 p2
  obtain ⟨g1, g2, -⟩ := gl_moments hS.le
  obtain ⟨π₀, hπ⟩ : ∃ π₀, π₀ = pairL ((gk b).prod (seqL (gk (NN h σ T R)))) (fun p => p.1 0) fun p =>
    run (G (opL (JJ h σ T R))) p.1 p.2 n 0 := ⟨_, rfl⟩
  have i1 : ∀ (f : ℝ → ℝ), Measurable f → ∫ z, f z.1 ∂(π₀ : Measure (ℝ × ℝ)) = ∫ y, f y ∂gl ((b * bᵀ) 0 0) := fun f hf => by
    rw [← p1, hπ, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  have i2 : ∀ (f : ℝ → ℝ), Measurable f → ∫ z, f z.2 ∂(π₀ : Measure (ℝ × ℝ)) = ∫ y, f y ∂gl ((b * bᵀ) 0 0) := fun f hf => by
    rw [← p2, hπ, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]
  have lim := RadiusCorr.corr_lim mX mY k' (B := max C B)
    (hC.mono fun i hi => by
      rw [(pair_lint (mX i) (mY i) q).1, (pair_marg (hΦ i) (c.stat i) n (mg i)).1, lintegral_map q (mg i)]
      exact hi.1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    (hC.mono fun i hi => by
      rw [(pair_lint (mX i) (mY i) q).2, (pair_marg (hΦ i) (c.stat i) n (mg i)).2, lintegral_map q (mg i)]
      exact hi.1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    (by
      rw [← lintegral_map (f := fun y : ℝ => ENNReal.ofReal (y ^ 4)) q measurable_fst, p1]
      exact hB.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    (by
      rw [← lintegral_map (f := fun y : ℝ => ENNReal.ofReal (y ^ 4)) q measurable_snd, p2]
      exact hB.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    (by
      rw [← hπ, i1 (fun y => y ^ 2) (by fun_prop), i1 (fun y => y) measurable_id, g1, g2]; simpa using hS)
    (by
      rw [← hπ, i2 (fun y => y ^ 2) (by fun_prop), i2 (fun y => y) measurable_id, g1, g2]; simpa using hS)
  have mX' : Measurable fun p : F2 × (ℕ → F2) => p.1 0 := mz.comp measurable_fst
  have mY' : Measurable fun p : F2 × (ℕ → F2) => run (G (opL (JJ h σ T R))) p.1 p.2 n 0 := mz.comp (measurable_run (G_meas _) n)
  have e0 := corr_map (Q := (gk b).prod (seqL (gk (NN h σ T R)))) mX' mY'
  have e1 := e0.trans (corr_lin st hS n)
  rw [show corr ((pairL ((gk b).prod (seqL (gk (NN h σ T R)))) (fun p => p.1 0) fun p =>
    run (G (opL (JJ h σ T R))) p.1 p.2 n 0 : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) Prod.fst Prod.snd = _ from e1] at lim
  refine lim.congr' (c.int.mono fun i hi => ?_)
  have d0 : 0 < d i := by linarith [(c.par i).d4]
  have I1 : Integrable (fun p : (E i × Dir (E i)) × (ℕ → E i × E i) => ‖p.1.1‖ ^ 2) ((μ i).prod (seqL (NL (E i)))) :=
      hi.comp_fst _
  have mr := measurable_run (hΦ i) n
  have I2 : Integrable (fun p : (E i × Dir (E i)) × (ℕ → E i × E i) =>
      ‖(run (fun q : (E i × Dir (E i)) × (E i × E i) => step h σ (d i) (κ i) (ν i) q.1 q.2) p.1 p.2 n).1‖ ^ 2)
      ((μ i).prod (seqL (NL (E i)))) := by
    have h1 := run_marg (hΦ i) (c.stat i) n
    have h2 : Integrable (fun s : E i × Dir (E i) => ‖s.1‖ ^ 2) (((μ i).prod (seqL (NL (E i)))).map fun p =>
        run (fun q : (E i × Dir (E i)) × (E i × E i) => step h σ (d i) (κ i) (ν i) q.1 q.2) p.1 p.2 n) := by rw [h1]; exact hi
    exact h2.comp_measurable mr
  have a := RadiusFluct.corr_affine I1 I2 d0 (-(d i * R))
  refine Eq.trans ?_ a
  congr 1
  · funext p; rw [zR]; ring
  · funext p; rw [zR]; ring

end RTS.RadiusOscDim
