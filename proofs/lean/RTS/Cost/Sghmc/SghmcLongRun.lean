import RTS.Cost.Sghmc.SghmcMoments

/-!
# A long run of SGHMC, part 2: the mean squared error of the average (paper on the ray tracer, online appendix: `prop:f-sghmc`(ii))

The run of part 1 evaluates the score at the positions `x₁, x₂, …`. Every evaluation uses a batch of `B` data, whose error is `σ ζ` with
`σ² = σ₁² / B`. After `M` steps the run has used `n = M B` data.

* `sum_steps`: the steps are added up, `h ∑ (m - xᵢ₊₁ + σ ζᵢ) = p_M - p₀ + γ (x_M - x₀)`.
* `average_error`: the error of the average is the average of the errors `σ ζᵢ` and a term with the first and the last state.
* `long_run`: `n E (x̄₁ - m₁)² → σ₁²`, for every law of the errors with mean zero and the covariance matrix `I`, every friction, every step
  size with `h² + 2 γ h < 4` and every start with second moments.
* `long_run_normal`, `long_run_coin`: normal errors, and errors `± 1` on the line. The conditions of `long_run` hold for both.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.SghmcCost

open CoordPath (run seqL law run_law prob_iter measurable_run)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h γ σ : ℝ} {m e : E}

/-- **The average of the positions at which the first `M` steps of a run evaluate the score.** The run starts at `ω.1 = (x, p)`, and the
random vectors of its steps are `ω.2 0, ω.2 1, …`. -/
noncomputable def average (h γ σ : ℝ) (m : E) (M : ℕ) (ω : (E × E) × (ℕ → E)) : E :=
  (M : ℝ)⁻¹ • ∑ i ∈ range M, (run (step h γ σ m) ω.1 ω.2 (i + 1)).1

/-- **The sum of the steps of a run.** -/
theorem sum_steps (h γ σ : ℝ) (m : E) (z : E × E) (ζ : ℕ → E) (M : ℕ) :
    h • ∑ i ∈ range M, (m - (run (step h γ σ m) z ζ (i + 1)).1 + σ • ζ i) =
      (run (step h γ σ m) z ζ M).2 - z.2 + γ • ((run (step h γ σ m) z ζ M).1 - z.1) := by
  induction M with
  | zero => simp [run]
  | succ M ih =>
    have e1 : (run (step h γ σ m) z ζ (M + 1)).1 = (run (step h γ σ m) z ζ M).1 + h • (run (step h γ σ m) z ζ M).2 := rfl
    have e2 : (run (step h γ σ m) z ζ (M + 1)).2 = (1 - γ * h) • (run (step h γ σ m) z ζ M).2 +
        h • (m - ((run (step h γ σ m) z ζ M).1 + h • (run (step h γ σ m) z ζ M).2) + σ • ζ M) := rfl
    rw [sum_range_succ, smul_add, ih, e2, e1]
    module

/-- **The error of the average.** -/
theorem average_error (h0 : 0 < h) (γ σ : ℝ) (m e : E) {M : ℕ} (hM : 0 < M) (ω : (E × E) × (ℕ → E)) : ⟪e, average h γ σ m M ω - m⟫ =
    σ / M * ∑ i ∈ range M, ⟪e, ω.2 i⟫ -
      (lin e m γ 1 (run (step h γ σ m) ω.1 ω.2 M) - lin e m γ 1 ω.1) / (h * M) := by
  have s := congrArg (fun y => ⟪e, y⟫) (sum_steps h γ σ m ω.1 ω.2 M)
  simp only [inner_smul_right, inner_sum, inner_add_right, inner_sub_right, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, ← mul_sum] at s
  have M0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp only [average, lin, inner_smul_right, inner_sum, inner_sub_right]
  generalize ∑ i ∈ range M, ⟪e, (run (step h γ σ m) ω.1 ω.2 (i + 1)).1⟫ = X at *
  generalize ∑ i ∈ range M, ⟪e, ω.2 i⟫ = Y at *
  field_simp
  linear_combination -s

section measure

variable [MeasurableSpace E]

/-- The mean square changes little if a small term is added. -/
theorem sq_perturb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N r : Ω → ℝ} (hN : MemLp N 2 P) (hr : MemLp r 2 P) {δ : ℝ} (hδ : 0 < δ) :
    |∫ ω, (N ω - r ω) ^ 2 ∂P - ∫ ω, N ω ^ 2 ∂P| ≤ δ * ∫ ω, N ω ^ 2 ∂P + (1 + 1 / δ) * ∫ ω, r ω ^ 2 ∂P := by
  have i1 := (hN.sub hr).integrable_sq
  have i2 := hN.integrable_sq
  have i3 := hr.integrable_sq
  have b : ∀ ω, |(N ω - r ω) ^ 2 - N ω ^ 2| ≤ δ * N ω ^ 2 + (1 + 1 / δ) * r ω ^ 2 := fun ω => by
    have a : |2 * (N ω * r ω)| ≤ δ * N ω ^ 2 + 1 / δ * r ω ^ 2 := by
      have p : ∀ s : ℝ, s ^ 2 = 1 → 0 ≤ δ * N ω ^ 2 + 1 / δ * r ω ^ 2 - s * (2 * (N ω * r ω)) := fun s hs => by
        have : δ * N ω ^ 2 + 1 / δ * r ω ^ 2 - s * (2 * (N ω * r ω)) = 1 / δ * (δ * N ω - s * r ω) ^ 2 + 1 / δ * (1 - s ^ 2) * r ω ^ 2 := by
          field_simp; ring
        rw [this, hs]
        have : 0 ≤ 1 / δ * (δ * N ω - s * r ω) ^ 2 := by positivity
        linarith
      rw [abs_le]
      constructor
      · linarith [p (-1) (by norm_num)]
      · linarith [p 1 (by norm_num)]
    have c : (N ω - r ω) ^ 2 - N ω ^ 2 = r ω ^ 2 - 2 * (N ω * r ω) := by ring
    rw [c]
    have r0 := sq_nonneg (r ω)
    rw [abs_le] at a ⊢
    constructor
    · linarith [a.2]
    · linarith [a.1]
  have i1' : Integrable (fun ω => (N ω - r ω) ^ 2) P := i1
  rw [← integral_sub i1' i2]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _) (i3.const_mul _)]
  exact integral_mono (i1'.sub i2).abs ((i2.const_mul _).add (i3.const_mul _)) b

variable [FiniteDimensional ℝ E] [BorelSpace E] {ν : Measure E}

/-- The sum of the errors of `M` steps has the mean square `M`. -/
theorem noise_sum (hν : Errors ν) (he : ‖e‖ = 1) (M : ℕ) : MemLp (fun ζ : ℕ → E => ∑ i ∈ range M, ⟪e, ζ i⟫) 2 (seqL ν) ∧
    ∫ ζ, (∑ i ∈ range M, ⟪e, ζ i⟫) ^ 2 ∂seqL ν = M := by
  have := hν.prob
  obtain ⟨m1, z1, v1⟩ := hν.coord he
  have p : ∀ i : ℕ, MeasurePreserving (fun ζ : ℕ → E => ζ i) (seqL ν) ν := fun i => measurePreserving_eval_infinitePi _ i
  have me : Measurable fun x : E => ⟪e, x⟫ := by fun_prop
  have mi : ∀ i, MemLp (fun ζ : ℕ → E => ⟪e, ζ i⟫) 2 (seqL ν) := fun i => m1.comp_measurePreserving (p i)
  have tr : ∀ (i : ℕ) (g : E → ℝ), Measurable g → ∫ ζ, g (ζ i) ∂seqL ν = ∫ x, g x ∂ν := fun i g hg => by
    have := integral_map (μ := seqL ν) (p i).aemeasurable (f := g) hg.aestronglyMeasurable
    rw [(p i).map_eq] at this; exact this.symm
  have zi : ∀ i, ∫ ζ, ⟪e, ζ i⟫ ∂seqL ν = 0 := fun i => (tr i _ me).trans z1
  have vi : ∀ i, Var[fun ζ : ℕ → E => ⟪e, ζ i⟫; seqL ν] = 1 := fun i => by
    rw [variance_of_integral_eq_zero (mi i).aemeasurable (zi i), ← v1]
    exact tr i _ (me.pow_const 2)
  have ind : iIndepFun (fun i (ζ : ℕ → E) => ⟪e, ζ i⟫) (seqL ν) := iIndepFun_infinitePi (X := fun _ x => ⟪e, x⟫) fun _ => me
  have ms : MemLp (fun ζ : ℕ → E => ∑ i ∈ range M, ⟪e, ζ i⟫) 2 (seqL ν) := memLp_finsetSum _ fun i _ => mi i
  refine ⟨ms, ?_⟩
  have z : ∫ ζ, ∑ i ∈ range M, ⟪e, ζ i⟫ ∂seqL ν = 0 := by
    rw [integral_finsetSum _ fun i _ => (mi i).integrable one_le_two]; simp [zi]
  rw [← variance_of_integral_eq_zero ms.aemeasurable z]
  have s := IndepFun.variance_sum (s := range M) (fun i _ => mi i) fun i _ j _ hij => ind.indepFun hij
  have fe : (fun ζ : ℕ → E => ∑ i ∈ range M, ⟪e, ζ i⟫) = ∑ i ∈ range M, fun ζ : ℕ → E => ⟪e, ζ i⟫ := by funext ζ; simp
  rw [fe, s]
  simp [vi]

/-- The law of the state after `k` steps. -/
theorem state_law {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} {μ : Measure S}
    [IsProbabilityMeasure N] [IsProbabilityMeasure μ] (hΦ : Measurable Φ) (k : ℕ) :
    MeasurePreserving (fun p : S × (ℕ → Ω) => run Φ p.1 p.2 k) (μ.prod (seqL N)) ((law Φ N)^[k] μ) := by
  have := prob_iter (N := N) (μ := μ) hΦ k
  refine ⟨measurable_run hΦ k, ?_⟩
  have s := congrArg (Measure.map Prod.fst) (run_law (N := N) (μ := μ) hΦ k)
  have mm : Measurable fun p : S × (ℕ → Ω) => (run Φ p.1 p.2 k, p.2 k) :=
    (measurable_run hΦ k).prodMk ((measurable_pi_apply k).comp measurable_snd)
  rw [Measure.map_map measurable_fst mm, Measure.map_fst_prod, measure_univ, one_smul] at s
  exact s

/-- **The mean squared error of a long run of SGHMC.** The target is `N(m, I)`, and `e` is a vector of length one, for example a coordinate
direction. The errors of the batches of `B` data are `(σ₁ / √B) ζ`, where `ζ` has any law with mean zero and the covariance matrix `I`. For
`h² + 2 γ h < 4` and every start with second moments the average of the positions at which the first `M` steps evaluate the score satisfies
`n E (e · (average - m))² → σ₁²`, where `n = M B` is the number of data that these steps use. -/
theorem long_run {σ₁ : ℝ} (h0 : 0 < h) (hγ : 0 < γ) (stable : h ^ 2 + 2 * γ * h < 4) (m : E) (he : ‖e‖ = 1) {B : ℕ} (hB : 0 < B)
    (hν : Errors ν) {start : Measure (E × E)} [IsProbabilityMeasure start] (hs : MemLp id 2 start) :
    Tendsto (fun M : ℕ => (M * B : ℕ) * ∫ ω, ⟪e, average h γ (σ₁ / √B) m M ω - m⟫ ^ 2 ∂start.prod (seqL ν)) atTop (𝓝 (σ₁ ^ 2)) := by
  have := hν.prob
  have B0 : (0 : ℝ) < B := by exact_mod_cast hB
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = σ₁ / √B := ⟨_, rfl⟩
  have σB : B * σ ^ 2 = σ₁ ^ 2 := by rw [hσ, div_pow, Real.sq_sqrt B0.le]; field_simp
  rw [← hσ]
  obtain ⟨C, C0, hC⟩ := second_moments h0 hγ stable hν he hs σ m
  let P := start.prod (seqL ν)
  let N : ℕ → (E × E) × (ℕ → E) → ℝ := fun M ω => σ / M * ∑ i ∈ range M, ⟪e, ω.2 i⟫
  let r : ℕ → (E × E) × (ℕ → E) → ℝ := fun M ω => (lin e m γ 1 (run (step h γ σ m) ω.1 ω.2 M) - lin e m γ 1 ω.1) / (h * M)
  obtain ⟨R, hR⟩ : ∃ R, R = 4 * (C * form h γ γ 1) / h ^ 2 := ⟨_, rfl⟩
  have ml := lin_meas e m γ 1
  -- the average of the errors
  have hN : ∀ M : ℕ, 0 < M → MemLp (N M) 2 P ∧ ∫ ω, N M ω ^ 2 ∂P = σ ^ 2 / M := fun M hM => by
    have M0 : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    obtain ⟨a, b⟩ := noise_sum hν he M
    refine ⟨(a.comp_measurePreserving measurePreserving_snd).const_mul _, ?_⟩
    simp only [N, mul_pow]
    rw [integral_const_mul, integral_fun_snd (f := fun ζ : ℕ → E => (∑ i ∈ range M, ⟪e, ζ i⟫) ^ 2), b]
    simp; field_simp
  -- the first and the last state
  have hr : ∀ M : ℕ, 0 < M → MemLp (r M) 2 P ∧ ∫ ω, r M ω ^ 2 ∂P ≤ R / M ^ 2 := fun M hM => by
    have M0 : (0 : ℝ) < M := by exact_mod_cast hM
    have one : ∀ k, MemLp (fun ω : (E × E) × (ℕ → E) => lin e m γ 1 (run (step h γ σ m) ω.1 ω.2 k)) 2 P ∧
        ∫ ω, lin e m γ 1 (run (step h γ σ m) ω.1 ω.2 k) ^ 2 ∂P ≤ C * form h γ γ 1 := fun k => by
      have q := state_law (N := ν) (μ := start) (step_meas h γ σ m) k
      refine ⟨(hC k γ 1).1.comp_measurePreserving q, le_of_eq_of_le ?_ (hC k γ 1).2⟩
      rw [← q.map_eq, integral_map q.aemeasurable (ml.pow_const 2).aestronglyMeasurable]
    obtain ⟨a1, b1⟩ := one M
    obtain ⟨a2, b2⟩ := one 0
    refine ⟨((a1.sub a2).mul_const (h * M : ℝ)⁻¹).ae_eq (.of_forall fun ω => ?_), ?_⟩
    · change (lin e m γ 1 (run (step h γ σ m) ω.1 ω.2 M) - lin e m γ 1 ω.1) * (h * M : ℝ)⁻¹ = r M ω
      simp only [r, div_eq_mul_inv]
    have i1 := a1.integrable_sq
    have i2 := a2.integrable_sq
    calc ∫ ω, r M ω ^ 2 ∂P ≤ ∫ ω, 2 / (h * M) ^ 2 * (lin e m γ 1 (run (step h γ σ m) ω.1 ω.2 M) ^ 2 +
          lin e m γ 1 (run (step h γ σ m) ω.1 ω.2 0) ^ 2) ∂P := by
          refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) ((i1.add i2).const_mul _) (.of_forall fun ω => ?_)
          have p : 0 < (h * M) ^ 2 := by positivity
          simp only [r, run, div_pow]
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right p]
          nlinarith [sq_nonneg (lin e m γ 1 (run (step h γ σ m) ω.1 ω.2 M) + lin e m γ 1 ω.1)]
      _ = 2 / (h * M) ^ 2 * (∫ ω, lin e m γ 1 (run (step h γ σ m) ω.1 ω.2 M) ^ 2 ∂P +
          ∫ ω, lin e m γ 1 (run (step h γ σ m) ω.1 ω.2 0) ^ 2 ∂P) := by rw [integral_const_mul, integral_add i1 i2]
      _ ≤ 2 / (h * M) ^ 2 * (C * form h γ γ 1 + C * form h γ γ 1) := by gcongr
      _ = R / M ^ 2 := by rw [hR]; field_simp; ring
  have R0 : 0 ≤ R := by
    have := (integral_nonneg fun ω => sq_nonneg (r 1 ω)).trans (hr 1 one_pos).2
    simpa using this
  -- the limit
  have lim : Tendsto (fun M : ℕ => B * (σ ^ 2 + 2 * R) / √(M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ lim)
  filter_upwards [eventually_gt_atTop 0] with M hM
  obtain ⟨a, b⟩ := hN M hM
  obtain ⟨c, d⟩ := hr M hM
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨s, hs'⟩ : ∃ s, s = √(M : ℝ) := ⟨_, rfl⟩
  have s1 : 1 ≤ s := by rw [hs']; exact Real.one_le_sqrt.mpr M1
  have s0 : 0 < s := by linarith
  have s2 : (M : ℝ) = s ^ 2 := by rw [hs', Real.sq_sqrt (by linarith)]
  have q := sq_perturb a c (δ := 1 / s) (by positivity)
  have ex : ∫ ω, ⟪e, average h γ σ m M ω - m⟫ ^ 2 ∂P = ∫ ω, (N M ω - r M ω) ^ 2 ∂P := by
    refine integral_congr_ae (.of_forall fun ω => ?_)
    beta_reduce
    rw [average_error h0 γ σ m e hM ω]
  rw [b] at q
  rw [← hs', ex, Real.norm_eq_abs]
  have t : (M * B : ℕ) * ∫ ω, (N M ω - r M ω) ^ 2 ∂P - σ₁ ^ 2 = M * B * (∫ ω, (N M ω - r M ω) ^ 2 ∂P - σ ^ 2 / M) := by
    rw [← σB]; push_cast; field_simp
  rw [t, abs_mul, abs_of_nonneg (by positivity)]
  calc M * B * |∫ ω, (N M ω - r M ω) ^ 2 ∂P - σ ^ 2 / M|
      ≤ M * B * (1 / s * (σ ^ 2 / M) + (1 + 1 / (1 / s)) * (R / M ^ 2)) := by
        gcongr
        refine q.trans ?_
        gcongr
    _ = B * (σ ^ 2 / s + (1 + s) / s ^ 2 * R) := by rw [s2]; field_simp
    _ ≤ B * (σ ^ 2 / s + 2 / s * R) := by
        have : (1 + s) / s ^ 2 ≤ 2 / s := by rw [div_le_div_iff₀ (by positivity) s0]; nlinarith
        gcongr
    _ = B * (σ ^ 2 + 2 * R) / s := by field_simp

/-! ### Examples -/

/-- Normal errors satisfy the conditions. -/
theorem errors_normal : Errors (stdGaussian E) where
  prob := inferInstance
  square := IsGaussian.memLp_id _ 2 (by norm_num)
  mean := integral_id_stdGaussian
  cov u := by
    have v := variance_dual_stdGaussian (E := E) (innerSL ℝ u)
    rw [innerSL_apply_norm] at v
    rw [← v, variance_of_integral_eq_zero (by fun_prop)]
    · rfl
    · exact (integral_inner (IsGaussian.integrable_id (μ := stdGaussian E)) u).trans (by simp [integral_id_stdGaussian])

/-- The errors `1` and `-1` with the probability `1/2` each, on the line. -/
noncomputable def coin : Measure ℝ := (2⁻¹ : ℝ≥0∞) • (dirac 1 + dirac (-1))

theorem coin_prob : IsProbabilityMeasure coin := ⟨by
  rw [coin, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, one_add_one_eq_two, smul_eq_mul]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩

theorem coin_integral (f : ℝ → ℝ) : ∫ x, f x ∂coin = (f 1 + f (-1)) / 2 := by
  rw [coin, integral_smul_measure, integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac,
    integral_dirac]
  simp; ring

/-- Errors of another law also satisfy the conditions. -/
theorem errors_coin : Errors coin where
  prob := coin_prob
  square := by
    have := coin_prob
    refine MemLp.of_bound (by fun_prop) 1 ?_
    refine Measure.ae_smul_measure (ae_add_measure_iff.mpr ⟨?_, ?_⟩) _ <;> simp [ae_dirac_eq]
  mean := by rw [coin_integral (fun x => x)]; norm_num
  cov u := by rw [coin_integral (fun x => ⟪u, x⟫ ^ 2)]; simp

/-- **Example**: normal errors, the friction `γ` that balances them, and a run that starts at rest at any point `x`. -/
theorem long_run_normal {σ₁ : ℝ} (h0 : 0 < h) (hγ : 0 < γ) (stable : h ^ 2 + 2 * γ * h < 4) (m x : E) (he : ‖e‖ = 1) {B : ℕ} (hB : 0 < B) :
    Tendsto (fun M : ℕ => (M * B : ℕ) * ∫ ω, ⟪e, average h γ (σ₁ / √B) m M ω - m⟫ ^ 2 ∂(dirac (x, (0 : E))).prod (seqL (stdGaussian E)))
      atTop (𝓝 (σ₁ ^ 2)) :=
  long_run h0 hγ stable m he hB errors_normal ((memLp_const (x, (0 : E))).ae_eq (by rw [Filter.EventuallyEq, ae_dirac_eq]; rfl))

/-- **Example**: errors `±σ`, a stationary variance of one at the midpoints, and `h = 1`, `σ₁ = 1`, `B = 1`, so that `γ = 1/2`. -/
theorem long_run_coin (m : ℝ) :
    Tendsto (fun M : ℕ => (M * 1 : ℕ) * ∫ ω, ⟪(1 : ℝ), average 1 (1 / 2) (1 / √(1 : ℕ)) m M ω - m⟫ ^ 2 ∂(dirac ((0 : ℝ), (0 : ℝ))).prod
      (seqL coin)) atTop (𝓝 (1 ^ 2)) :=
  long_run (by norm_num) (by norm_num) (by norm_num) m (by simp) one_pos errors_coin
    ((memLp_const ((0 : ℝ), (0 : ℝ))).ae_eq (by rw [Filter.EventuallyEq, ae_dirac_eq]; rfl))

end measure

end RTS.SghmcCost
