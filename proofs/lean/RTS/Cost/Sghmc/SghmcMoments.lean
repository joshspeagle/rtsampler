import RTS.Basics.LinearChains.StationaryChainLimits

/-!
# A long run of SGHMC, part 1: second moments (paper on the ray tracer, online appendix: `prop:f-sghmc`)

The target is `N(m, I)`. One step of SGHMC with the friction `γ` and without additional pushes goes from the position `x` and the velocity `p`
to `x' = x + h p` and `p' = (1 - γ h) p + h (m - x' + σ ζ)`. The score is evaluated at `x'`, and its error is `σ ζ`. The vectors `ζ` of the
steps are independent. Their law has the mean zero and the covariance matrix `I` (`Errors`) and is arbitrary otherwise.

For a vector `e` of length one the numbers `e · (x - m)` and `e · p` follow a linear recursion in the plane (`lin_step`).

* `form_step`: how one step changes the quadratic form `form h γ` that belongs to the stationary covariance matrix.
* `second_moments`: the second moments of the states of a run are bounded, for every start with second moments and `h² + 2 γ h < 4`.
* `midpoint_variance`: part (i) of the proposition for every law of the errors. In a stationary law with second moments a coordinate of the
  midpoint `x + (h/2) p` has the variance `σ² h / (2 γ)`.
-/

open MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.SghmcCost

open CoordPath (law Stat prob_iter)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **One step of SGHMC** for the target `N(m, I)`, from the state `q.1 = (x, p)` with the random vector `q.2 = ζ`: the new position is
`x' = x + h p`, and the new velocity is `p' = (1 - γ h) p + h (m - x' + σ ζ)`. -/
noncomputable def step (h γ σ : ℝ) (m : E) (q : (E × E) × E) : E × E :=
  (q.1.1 + h • q.1.2, (1 - γ * h) • q.1.2 + h • (m - (q.1.1 + h • q.1.2) + σ • q.2))

/-- The linear function `a e · (x - m) + b e · p` of the state `(x, p)`. -/
noncomputable def lin (e m : E) (a b : ℝ) (z : E × E) : ℝ := a * ⟪e, z.1 - m⟫ + b * ⟪e, z.2⟫

/-- One step in the direction `e`. -/
theorem lin_step (h γ σ : ℝ) (e m : E) (a b : ℝ) (q : (E × E) × E) : lin e m a b (step h γ σ m q) =
    lin e m (a - b * h) (a * h + b * (1 - γ * h - h ^ 2)) q.1 + b * h * σ * ⟪e, q.2⟫ := by
  simp only [lin, step, inner_add_right, inner_sub_right, inner_smul_right]
  ring

/-! ### The quadratic form of the stationary covariance matrix -/

/-- The stationary covariance matrix of `(e · (x - m), e · p)` is a multiple of the matrix of this form. -/
noncomputable def form (h γ a b : ℝ) : ℝ := (1 - γ * h / 2) * a ^ 2 - h * a * b + b ^ 2

theorem form_step (h γ a b : ℝ) : form h γ (a - b * h) (a * h + b * (1 - γ * h - h ^ 2)) =
    form h γ a b - γ * h * (4 - h ^ 2 - 2 * γ * h) / 2 * b ^ 2 := by
  unfold form; ring

/-- The form is positive definite for `h² + 2 γ h < 4`. -/
theorem form_lower {h γ : ℝ} (stable : h ^ 2 + 2 * γ * h < 4) : ∃ K, 0 < K ∧ ∀ a b, a ^ 2 + b ^ 2 ≤ K * form h γ a b := by
  obtain ⟨d, hd⟩ : ∃ d, d = 4 - h ^ 2 - 2 * γ * h := ⟨_, rfl⟩
  have d0 : 0 < d := by rw [hd]; linarith
  refine ⟨2 + (4 + 2 * h ^ 2) / d, by positivity, fun a b => ?_⟩
  have e : (2 + (4 + 2 * h ^ 2) / d) * form h γ a b =
      2 * (b - h * a / 2) ^ 2 + d / 2 * a ^ 2 + (4 + 2 * h ^ 2) / d * (b - h * a / 2) ^ 2 + (1 + h ^ 2 / 2) * a ^ 2 := by
    have f : form h γ a b = (b - h * a / 2) ^ 2 + d / 4 * a ^ 2 := by rw [form, hd]; ring
    rw [f]; field_simp; ring
  have p1 : 0 ≤ d / 2 * a ^ 2 := by positivity
  have p2 : 0 ≤ (4 + 2 * h ^ 2) / d * (b - h * a / 2) ^ 2 := by positivity
  rw [e]
  nlinarith [sq_nonneg (b - h * a)]

/-! ### The law of the errors and the sum of independent terms -/

section measure

variable [MeasurableSpace E]

/-- **The law `ν` of the vectors `ζ`**: finite second moments, mean zero and the covariance matrix `I`. -/
structure Errors (ν : Measure E) : Prop where
  prob : IsProbabilityMeasure ν
  square : MemLp id 2 ν
  mean : ∫ ζ, ζ ∂ν = 0
  cov : ∀ u : E, ∫ ζ, ⟪u, ζ⟫ ^ 2 ∂ν = ‖u‖ ^ 2

/-- The square of a sum of independent terms, one of which has the mean zero. -/
theorem add_sq {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {μ : Measure S} {ν : Measure T} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {u : S → ℝ} {w : T → ℝ} (hu : MemLp u 2 μ) (hw : MemLp w 2 ν) (w0 : ∫ t, w t ∂ν = 0) :
    MemLp (fun q : S × T => u q.1 + w q.2) 2 (μ.prod ν) ∧
      ∫ q, (u q.1 + w q.2) ^ 2 ∂μ.prod ν = ∫ s, u s ^ 2 ∂μ + ∫ t, w t ^ 2 ∂ν := by
  have m1 : MemLp (fun q : S × T => u q.1) 2 (μ.prod ν) := hu.comp_measurePreserving measurePreserving_fst
  have m2 : MemLp (fun q : S × T => w q.2) 2 (μ.prod ν) := hw.comp_measurePreserving measurePreserving_snd
  refine ⟨m1.add m2, ?_⟩
  have i1 : Integrable (fun q : S × T => u q.1 ^ 2) (μ.prod ν) := m1.integrable_sq
  have i2 : Integrable (fun q : S × T => w q.2 ^ 2) (μ.prod ν) := m2.integrable_sq
  have i3 : Integrable (fun q : S × T => 2 * (u q.1 * w q.2)) (μ.prod ν) :=
    ((hu.integrable one_le_two).mul_prod (hw.integrable one_le_two)).const_mul 2
  have i4 : Integrable (fun q : S × T => u q.1 ^ 2 + 2 * (u q.1 * w q.2)) (μ.prod ν) := i1.add i3
  have e : ∀ q : S × T, (u q.1 + w q.2) ^ 2 = u q.1 ^ 2 + 2 * (u q.1 * w q.2) + w q.2 ^ 2 := fun q => by ring
  simp only [e]
  rw [integral_add i4 i2, integral_add i1 i3, integral_const_mul, integral_prod_mul, w0,
    integral_fun_fst (f := fun s => u s ^ 2), integral_fun_snd (f := fun t => w t ^ 2)]
  simp

variable [FiniteDimensional ℝ E] [BorelSpace E]

theorem Errors.coord {ν : Measure E} (hν : Errors ν) {e : E} (he : ‖e‖ = 1) :
    MemLp (fun ζ => ⟪e, ζ⟫) 2 ν ∧ ∫ ζ, ⟪e, ζ⟫ ∂ν = 0 ∧ ∫ ζ, ⟪e, ζ⟫ ^ 2 ∂ν = 1 := by
  have := hν.prob
  have i : Integrable (fun ζ : E => ζ) ν := hν.square.integrable one_le_two
  refine ⟨(innerSL ℝ e).comp_memLp' hν.square, ?_, by rw [hν.cov, he, one_pow]⟩
  rw [integral_inner i, hν.mean, inner_zero_right]

theorem step_meas (h γ σ : ℝ) (m : E) : Measurable (step h γ σ m) := by unfold step; fun_prop

theorem lin_meas (e m : E) (a b : ℝ) : Measurable (lin e m a b) := by unfold lin; fun_prop

theorem lin_memLp {μ : Measure (E × E)} [IsProbabilityMeasure μ] (hμ : MemLp id 2 μ) (e m : E) (a b : ℝ) : MemLp (lin e m a b) 2 μ := by
  have h1 := ((innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ E E)).comp_memLp' hμ
  have h2 : MemLp (fun z : E × E => ⟪e, z.2⟫) 2 μ := ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)).comp_memLp' hμ
  have h3 : MemLp (fun z : E × E => ⟪e, z.1 - m⟫) 2 μ :=
    (h1.sub (memLp_const ⟪e, m⟫)).ae_eq (.of_forall fun z => by simp [inner_sub_right])
  exact (h3.const_mul a).add (h2.const_mul b)

/-! ### Along a run -/

variable {h γ σ : ℝ} {m e : E} {ν : Measure E}

/-- One step and the second moments of a linear function. -/
theorem law_sq (hν : Errors ν) (he : ‖e‖ = 1) {μ : Measure (E × E)} [IsProbabilityMeasure μ] {a b : ℝ}
    (hμ : MemLp (lin e m (a - b * h) (a * h + b * (1 - γ * h - h ^ 2))) 2 μ) :
    MemLp (lin e m a b) 2 (law (step h γ σ m) ν μ) ∧ ∫ z, lin e m a b z ^ 2 ∂law (step h γ σ m) ν μ =
      ∫ z, lin e m (a - b * h) (a * h + b * (1 - γ * h - h ^ 2)) z ^ 2 ∂μ + (b * h * σ) ^ 2 := by
  have := hν.prob
  obtain ⟨m1, z1, v1⟩ := hν.coord he
  have ms := (step_meas h γ σ m).aemeasurable (μ := μ.prod ν)
  have ml := lin_meas e m a b
  obtain ⟨i1, e1⟩ := add_sq hμ (m1.const_mul (b * h * σ)) (by rw [integral_const_mul, z1, mul_zero])
  have v2 : ∫ ζ, (b * h * σ * ⟪e, ζ⟫) ^ 2 ∂ν = (b * h * σ) ^ 2 := by simp only [mul_pow _ ⟪e, _⟫]; rw [integral_const_mul, v1, mul_one]
  constructor
  · rw [law, memLp_map_measure_iff ml.aestronglyMeasurable ms]
    exact i1.ae_eq (.of_forall fun q => (lin_step h γ σ e m a b q).symm)
  · rw [law, integral_map ms (ml.pow_const 2).aestronglyMeasurable]
    simp only [lin_step]
    rw [e1, v2]

/-- **The second moments of the states of a run are bounded.** The bound holds at all times `k` and for all linear functions
`a e · (x - m) + b e · p`. -/
theorem second_moments (h0 : 0 < h) (hγ : 0 < γ) (stable : h ^ 2 + 2 * γ * h < 4) (hν : Errors ν) (he : ‖e‖ = 1)
    {start : Measure (E × E)} [IsProbabilityMeasure start] (hs : MemLp id 2 start) (σ : ℝ) (m : E) : ∃ C, 0 ≤ C ∧ ∀ k a b,
      MemLp (lin e m a b) 2 ((law (step h γ σ m) ν)^[k] start) ∧
        ∫ z, lin e m a b z ^ 2 ∂(law (step h γ σ m) ν)^[k] start ≤ C * form h γ a b := by
  have := hν.prob
  obtain ⟨K, K0, hK⟩ := form_lower stable
  obtain ⟨d, hd⟩ : ∃ d, d = γ * h * (4 - h ^ 2 - 2 * γ * h) / 2 := ⟨_, rfl⟩
  have d0 : 0 < d := by
    have : 0 < 4 - h ^ 2 - 2 * γ * h := by linarith
    rw [hd]; positivity
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ z, lin e m 1 0 z ^ 2 ∂start + ∫ z, lin e m 0 1 z ^ 2 ∂start := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  refine ⟨A * K + (h * σ) ^ 2 / d, by positivity, fun k => ?_⟩
  induction k with
  | zero =>
    intro a b
    have f0 : 0 ≤ form h γ a b := by
      by_contra n
      nlinarith [hK a b, sq_nonneg a, sq_nonneg b, mul_pos K0 (not_le.mp n |> neg_pos.mpr)]
    refine ⟨lin_memLp hs e m a b, ?_⟩
    have i1 := (lin_memLp hs e m 1 0).integrable_sq
    have i2 := (lin_memLp hs e m 0 1).integrable_sq
    calc ∫ z, lin e m a b z ^ 2 ∂start ≤ ∫ z, (a ^ 2 + b ^ 2) * (lin e m 1 0 z ^ 2 + lin e m 0 1 z ^ 2) ∂start := by
          refine integral_mono (lin_memLp hs e m a b).integrable_sq ((i1.add i2).const_mul _) fun z => ?_
          simp only [lin, one_mul, zero_mul, add_zero, zero_add]
          nlinarith [sq_nonneg (a * ⟪e, z.2⟫ - b * ⟪e, z.1 - m⟫)]
      _ = (a ^ 2 + b ^ 2) * A := by rw [integral_const_mul, integral_add i1 i2, hA]
      _ ≤ K * form h γ a b * A := by gcongr; exact hK a b
      _ ≤ (A * K + (h * σ) ^ 2 / d) * form h γ a b := by
          have : 0 ≤ (h * σ) ^ 2 / d * form h γ a b := by positivity
          linarith
  | succ k ih =>
    intro a b
    have pk := prob_iter (N := ν) (μ := start) (step_meas h γ σ m) k
    rw [Function.iterate_succ_apply']
    obtain ⟨i, le⟩ := ih (a - b * h) (a * h + b * (1 - γ * h - h ^ 2))
    obtain ⟨i', e'⟩ := law_sq (σ := σ) hν he i
    refine ⟨i', ?_⟩
    rw [e']
    rw [form_step, ← hd] at le
    have c : (h * σ) ^ 2 / d * d = (h * σ) ^ 2 := div_mul_cancel₀ _ d0.ne'
    have p : 0 ≤ A * K * d * b ^ 2 := by positivity
    calc _ ≤ (A * K + (h * σ) ^ 2 / d) * (form h γ a b - d * b ^ 2) + (b * h * σ) ^ 2 := by linarith
      _ = (A * K + (h * σ) ^ 2 / d) * form h γ a b - A * K * d * b ^ 2 := by linear_combination -(b ^ 2) * c
      _ ≤ _ := by linarith

/-! ### Stationary laws -/

/-- **The stationary variance of a coordinate at the midpoints is `σ² h / (2 γ)`, for every law of the errors** with mean zero and the
covariance matrix `I`. The mean is `e · m`. -/
theorem midpoint_variance (h0 : 0 < h) (hγ : 0 < γ) (hν : Errors ν) (he : ‖e‖ = 1)
    {μ : Measure (E × E)} [IsProbabilityMeasure μ] (st : Stat (step h γ σ m) ν μ) (hμ : MemLp id 2 μ) :
    ∫ z, ⟪e, z.1 + (h / 2) • z.2⟫ ∂μ = ⟪e, m⟫ ∧ Var[fun z => ⟪e, z.1 + (h / 2) • z.2⟫; μ] = σ ^ 2 * h / (2 * γ) := by
  have := hν.prob
  obtain ⟨m1, z1, -⟩ := hν.coord he
  have hX : MemLp (fun z : E × E => ⟪e, z.1 - m⟫) 2 μ := (lin_memLp hμ e m 1 0).ae_eq (.of_forall fun z => by simp [lin])
  have hP : MemLp (fun z : E × E => ⟪e, z.2⟫) 2 μ := (lin_memLp hμ e m 0 1).ae_eq (.of_forall fun z => by simp [lin])
  have iX := hX.integrable one_le_two
  have iP := hP.integrable one_le_two
  have mid : ∀ z : E × E, ⟪e, z.1 + (h / 2) • z.2⟫ = lin e m 1 (h / 2) z + ⟪e, m⟫ := fun z => by
    simp only [lin, inner_add_right, inner_sub_right, inner_smul_right]; ring
  -- The means.
  have first : ∀ a b, ∫ z, lin e m a b z ∂μ = a * ∫ z, ⟪e, z.1 - m⟫ ∂μ + b * ∫ z, ⟪e, z.2⟫ ∂μ := fun a b => by
    simp only [lin]; rw [integral_add (iX.const_mul a) (iP.const_mul b), integral_const_mul, integral_const_mul]
  have mean_step : ∀ a b, ∫ z, lin e m a b z ∂μ = ∫ z, lin e m (a - b * h) (a * h + b * (1 - γ * h - h ^ 2)) z ∂μ := fun a b => by
    have i := (lin_memLp hμ e m (a - b * h) (a * h + b * (1 - γ * h - h ^ 2))).integrable one_le_two
    have j : Integrable (fun ζ => b * h * σ * ⟪e, ζ⟫) ν := (m1.integrable one_le_two).const_mul _
    conv_lhs => rw [← st]
    rw [law, integral_map (step_meas h γ σ m).aemeasurable (lin_meas e m a b).aestronglyMeasurable]
    simp only [lin_step]
    rw [integral_add (i.comp_fst ν) (j.comp_snd μ), integral_fun_fst (f := lin e m _ _), integral_fun_snd (f := fun ζ => b * h * σ * ⟪e, ζ⟫),
      integral_const_mul, z1]
    simp
  have p0 : ∫ z, ⟪e, z.2⟫ ∂μ = 0 := by
    have s := mean_step 1 0
    rw [first, first] at s
    have : h * ∫ z, ⟪e, z.2⟫ ∂μ = 0 := by linear_combination -s
    exact (mul_eq_zero.mp this).resolve_left h0.ne'
  have x0 : ∫ z, ⟪e, z.1 - m⟫ ∂μ = 0 := by
    have s := mean_step 0 1
    rw [first, first, p0] at s
    have : h * ∫ z, ⟪e, z.1 - m⟫ ∂μ = 0 := by linear_combination s
    exact (mul_eq_zero.mp this).resolve_left h0.ne'
  have l0 : ∀ a b, ∫ z, lin e m a b z ∂μ = 0 := fun a b => by rw [first, p0, x0]; ring
  -- The second moments.
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ z, ⟪e, z.1 - m⟫ ^ 2 ∂μ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = ∫ z, ⟪e, z.1 - m⟫ * ⟪e, z.2⟫ ∂μ := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = ∫ z, ⟪e, z.2⟫ ^ 2 ∂μ := ⟨_, rfl⟩
  have second : ∀ a b, ∫ z, lin e m a b z ^ 2 ∂μ = a ^ 2 * A + 2 * a * b * C + b ^ 2 * D := fun a b => by
    have i1 : Integrable (fun z : E × E => a ^ 2 * ⟪e, z.1 - m⟫ ^ 2) μ := hX.integrable_sq.const_mul _
    have i2 : Integrable (fun z : E × E => 2 * a * b * (⟪e, z.1 - m⟫ * ⟪e, z.2⟫)) μ := (hX.integrable_mul hP).const_mul _
    have i3 : Integrable (fun z : E × E => b ^ 2 * ⟪e, z.2⟫ ^ 2) μ := hP.integrable_sq.const_mul _
    have i4 : Integrable (fun z : E × E => a ^ 2 * ⟪e, z.1 - m⟫ ^ 2 + 2 * a * b * (⟪e, z.1 - m⟫ * ⟪e, z.2⟫)) μ := i1.add i2
    have x : ∀ z : E × E, lin e m a b z ^ 2 =
        a ^ 2 * ⟪e, z.1 - m⟫ ^ 2 + 2 * a * b * (⟪e, z.1 - m⟫ * ⟪e, z.2⟫) + b ^ 2 * ⟪e, z.2⟫ ^ 2 := fun z => by simp only [lin]; ring
    simp only [x]
    rw [integral_add i4 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, hA, hC, hD]
  have sq_step : ∀ a b, a ^ 2 * A + 2 * a * b * C + b ^ 2 * D = (a - b * h) ^ 2 * A +
      2 * (a - b * h) * (a * h + b * (1 - γ * h - h ^ 2)) * C + (a * h + b * (1 - γ * h - h ^ 2)) ^ 2 * D + (b * h * σ) ^ 2 := fun a b => by
    have s := (law_sq (h := h) (γ := γ) (σ := σ) (a := a) (b := b) hν he (lin_memLp hμ e m _ _)).2
    rw [show law (step h γ σ m) ν μ = μ from st, second, second] at s
    exact s
  have c1 : C = -(h / 2) * D := by
    have : h * (C + h / 2 * D) = 0 := by linear_combination (-1 / 2 : ℝ) * sq_step 1 0
    linear_combination (mul_eq_zero.mp this).resolve_left h0.ne'
  have a1 : A = (1 - γ * h / 2) * D := by
    have s : h * (A - (1 - γ * h / 2) * D) = 0 := by
      have := sq_step 1 1
      have := sq_step 1 0
      have := sq_step 0 1
      rw [c1] at *
      linarith
    linear_combination (mul_eq_zero.mp s).resolve_left h0.ne'
  have v : ∫ z, lin e m 1 (h / 2) z ^ 2 ∂μ = σ ^ 2 * h / (2 * γ) := by
    rw [second, eq_div_iff (by positivity)]
    have s := sq_step 0 1
    rw [a1, c1] at s ⊢
    have : h * ((1 ^ 2 * ((1 - γ * h / 2) * D) + 2 * 1 * (h / 2) * (-(h / 2) * D) + (h / 2) ^ 2 * D) * (2 * γ) - σ ^ 2 * h) = 0 := by
      linear_combination s
    linear_combination (mul_eq_zero.mp this).resolve_left h0.ne'
  constructor
  · simp only [mid]
    rw [integral_add ((lin_memLp hμ e m _ _).integrable one_le_two) (integrable_const _), l0]; simp
  · simp only [mid]
    rw [variance_add_const (lin_meas e m _ _).aestronglyMeasurable, variance_of_integral_eq_zero (lin_meas e m _ _).aemeasurable (l0 _ _), v]

end measure

end RTS.SghmcCost
