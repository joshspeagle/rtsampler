import RTS.Cost.AdaptiveRuns.EquivariantSamplerBound
import RTS.Cost.CostLaw.EstimatedCovarianceExcess
import RTS.Adjusted.NoisyTests.PenaltyEveryProposal

/-!
# Examples for the cost bounds (paper: text around `prop:cramer-rao` and `prop:f-batch-tests`)

`info_start`: the start `N(0, I)` carries the shift information one.
`any_rule_terms` extends `prop:f-batch-tests`(ii) to rules that see every term of the batch, and `pen_rule` shows that the penalty test
satisfies its hypotheses.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.OracleExamples

open Oracle ShiftedNoise GaussianStart PenaltyConst
open ConstFrictionMoments (HI)

set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### The shift information of normal laws -/

/-- `(e^{r t²} - 1) / t² → r`. -/
theorem slope_exp {r : ℝ} (hr : 0 ≤ r) : Tendsto (fun t : ℝ => ENNReal.ofReal (exp (r * t ^ 2) -
    1) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0)
    (𝓝 (ENNReal.ofReal r)) := by
  have h1 : HasDerivAt (fun s : ℝ => exp (r * s)) r 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).const_mul r).exp
    simpa using this
  have h2 := hasDerivAt_iff_tendsto_slope_zero.mp h1
  have h3 : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ => t ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact pow_ne_zero 2 ht
  have h4 := (ENNReal.continuous_ofReal.tendsto r).comp (h2.comp h3)
  refine h4.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  have t2 : 0 < t ^ 2 := by positivity
  simp only [Function.comp_apply, zero_add, mul_zero, exp_zero, smul_eq_mul]
  rw [← ENNReal.ofReal_div_of_pos t2]
  congr 1; ring

theorem exp_inner (u : E) : HI (stdGaussian E) (fun y => exp ⟪y, u⟫) (exp (‖u‖ ^ 2 / 2)) := by
  have h := lintegral_exp_inner u
  have m : Measurable fun y : E => exp ⟪y, u⟫ := by fun_prop
  have i : Integrable (fun y : E => exp ⟪y, u⟫) (stdGaussian E) := by
    refine ⟨m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => (exp_pos _).le), h]
    exact ENNReal.ofReal_lt_top
  refine ⟨i, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => (exp_pos _).le) m.aestronglyMeasurable, h,
    ENNReal.toReal_ofReal (exp_pos _).le]

/-- The density of `N(0, I)`. -/
noncomputable def p0 (y : E) : ℝ := exp (-L0 y)

theorem p0_pos (y : E) : 0 < p0 y := exp_pos _
theorem p0_meas : Measurable (p0 : E → ℝ) := by have := measurable_L0 (E := E); unfold p0; fun_prop
theorem law_p0 : lawOf (p0 : E → ℝ) = stdGaussian E := withDensity_L0

/-- The chi-square distance of `N(u, I)` from `N(0, I)`. -/
theorem chi_p0 (u : E) : chi (p0 : E → ℝ) u = ENNReal.ofReal (exp (‖u‖ ^ 2) - 1) := by
  have e : ∀ y : E, (p0 (y - u) - p0 y) ^ 2 / p0 y = p0 y * (exp (⟪y, u⟫ - ‖u‖ ^ 2 / 2) - 1) ^ 2 := fun y => by
    have h : p0 (y - u) = p0 y * exp (⟪y, u⟫ - ‖u‖ ^ 2 / 2) := by
      unfold p0; rw [← exp_add]; congr 1; unfold L0; rw [norm_sub_sq_real]; ring
    have := (p0_pos y).ne'
    rw [h]; field_simp
  have mf : Measurable fun y : E => (exp (⟪y, u⟫ - ‖u‖ ^ 2 / 2) - 1) ^ 2 := by fun_prop
  have hi : HI (stdGaussian E) (fun y => (exp (⟪y, u⟫ - ‖u‖ ^ 2 / 2) - 1) ^ 2) (exp (‖u‖ ^ 2) - 1) := by
    have c : HI (stdGaussian E) (fun _ : E => (1 : ℝ)) 1 := ⟨integrable_const _, by simp⟩
    refine ((((exp_inner ((2 : ℝ) • u)).mul (exp (-‖u‖ ^ 2))).sub ((exp_inner u).mul (2 * exp (-‖u‖ ^ 2 / 2)))).add c).congr
      (fun y => ?_) ?_
    · have a1 : exp (-‖u‖ ^ 2) * exp ⟪y, (2 : ℝ) • u⟫ = exp (⟪y, u⟫ - ‖u‖ ^ 2 / 2) ^ 2 := by
        rw [← exp_natCast_mul, ← exp_add, real_inner_smul_right]; congr 1; push_cast; ring
      have a2 : exp (-‖u‖ ^ 2 / 2) * exp ⟪y, u⟫ = exp (⟪y, u⟫ - ‖u‖ ^ 2 / 2) := by rw [← exp_add]; congr 1; ring
      rw [a1, mul_assoc, a2]; ring
    · rw [mul_assoc, ← exp_add, ← exp_add, norm_smul]
      have b1 : -‖u‖ ^ 2 + (‖(2 : ℝ)‖ * ‖u‖) ^ 2 / 2 = ‖u‖ ^ 2 := by norm_num; ring
      have b2 : -‖u‖ ^ 2 / 2 + ‖u‖ ^ 2 / 2 = 0 := by ring
      rw [b1, b2, exp_zero]; ring
  rw [chi]
  simp only [e]
  have := lintegral_lawOf (p := (p0 : E → ℝ)) p0_meas mf.ennreal_ofReal
  simp only [ENNReal.ofReal_mul (p0_pos _).le]
  rw [← this, law_p0, ← ofReal_integral_eq_lintegral_ofReal hi.1 (.of_forall fun y => sq_nonneg _), hi.2]

/-- **`I₀ = 1` for the start `N(0, I)`.** -/
theorem info_start {e : E} (he : ‖e‖ = 1) :
    Tendsto (fun t : ℝ => chi (p0 : E → ℝ) (t • e) / ENNReal.ofReal (t ^ 2)) (𝓝[≠] 0) (𝓝 (ENNReal.ofReal 1)) := by
  refine (slope_exp zero_le_one).congr fun t => ?_
  rw [chi_p0, norm_smul, he, mul_one, norm_eq_abs, sq_abs, one_mul]

/-! ### Rules that see every term of a batch -/

section Rules

open TestChain MidpointOrder

theorem std_eq : stdGaussian ℝ = gaussianReal 0 1 := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_stdGaussian, charFun_gaussianReal]
  congr 1
  rw [norm_eq_abs]
  push_cast
  rw [← Complex.ofReal_pow, sq_abs]
  push_cast; ring

theorem gs_one : Gs (stdGaussian ℝ) (ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) :=
  ⟨GaussOp.isN_std.congr rfl fun t => (real_inner_self_eq_norm_sq t).symm, fun _ _ => rfl, fun _ => rfl⟩

/-- Mean acceptance probability at the log ratio `w` of a rule that sees every term `w + t ζ_j` of a batch. -/
noncomputable def accT {n : ℕ} (A : (Fin n → ℝ) → ℝ) (t : ℝ≥0) (w : ℝ) : ℝ :=
  ∫ ζ, A (fun j => w + t * ζ j) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)

/-- The rule on the mean of the terms: the residuals are drawn afresh. -/
noncomputable def red {n : ℕ} [NeZero n] (A : (Fin n → ℝ) → ℝ) (t : ℝ≥0) (y : ℝ) : ℝ :=
  ∫ ζ, A (fun j => y + t * (ζ j - av ζ)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 1)

variable {n : ℕ} [NeZero n] {A : (Fin n → ℝ) → ℝ}

theorem red_facts (mA : Measurable A) (A0 : ∀ y, 0 ≤ A y) (A1 : ∀ y, A y ≤ 1) (t : ℝ≥0) :
    Measurable (red A t) ∧ (∀ y, 0 ≤ red A t y) ∧ ∀ y, red A t y ≤ 1 := by
  have ma := av_meas (J := Fin n) (E := ℝ)
  have m : Measurable fun q : ℝ × (Fin n → ℝ) => A fun j => q.1 + t * (q.2 j - av q.2) :=
    mA.comp (measurable_pi_iff.mpr fun j => by fun_prop)
  refine ⟨(m.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : Fin n => gaussianReal 0 1)).measurable,
    fun y => integral_nonneg fun ζ => A0 _, fun y => ?_⟩
  have i : Integrable (fun ζ : Fin n → ℝ => A fun j => y + t * (ζ j - av ζ)) (Measure.pi fun _ : Fin n => gaussianReal 0 1) :=
    Integrable.of_bound (C := 1) (m.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun ζ => by rw [norm_of_nonneg (A0 _)]; exact A1 _)
  have := integral_mono i (integrable_const (1:ℝ)) fun ζ => A1 _
  simpa [red] using this

/-- The mean `w + t ζ̄` of the terms has the law `N(w, t²/n)`. -/
theorem law_av (t : ℝ≥0) (w : ℝ) : (Measure.pi fun _ : Fin n => gaussianReal 0 1).map (fun ζ => w + t * av ζ) =
    gaussianReal w (t ^ 2 / n) := by
  have n0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ma := av_meas (J := Fin n) (E := ℝ)
  have h := law_mean (J := Fin n) gs_one
  rw [std_eq, Fintype.card_fin] at h
  have e : (fun ζ : Fin n → ℝ => w + t * av ζ) = ((w + ·) ∘ ((t / √n : ℝ) * ·)) ∘ fun ζ => √(n:ℝ) • av ζ := by
    funext ζ
    have : √(n:ℝ) ≠ 0 := (sqrt_pos.mpr n0).ne'
    simp only [Function.comp_apply, smul_eq_mul]; field_simp
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), h, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianReal_map_const_mul, gaussianReal_map_const_add]
  congr 1
  · simp
  · ext; push_cast; rw [mul_one]; change (t / √(n:ℝ) : ℝ) ^ 2 = _; rw [div_pow, sq_sqrt n0.le]

/-- **The mean is sufficient**: a rule on all terms accepts as often as the rule `red A t` on their mean, at every log ratio. -/
theorem reduce (mA : Measurable A) (A0 : ∀ y, 0 ≤ A y) (A1 : ∀ y, A y ≤ 1) (t : ℝ≥0) (w : ℝ) :
    accT A t w = AnyRule.acc (red A t) (t ^ 2 / n) w := by
  have ma := av_meas (J := Fin n) (E := ℝ)
  have L := law_shift (J := Fin n) gs_one
  rw [std_eq] at L
  have m1 : Measurable fun ζ : Fin n → ℝ => A fun j => w + t * ζ j := mA.comp (measurable_pi_iff.mpr fun j => by fun_prop)
  have m2 : Measurable fun p : (Fin n → ℝ) × (Fin n → ℝ) => A fun j => w + t * sh p j := m1.comp sh_meas
  have i2 : Integrable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => A fun j => w + t * sh p j)
      ((Measure.pi fun _ : Fin n => gaussianReal 0 1).prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)) :=
    Integrable.of_bound (C := 1) m2.aestronglyMeasurable (.of_forall fun ζ => by rw [norm_of_nonneg (A0 _)]; exact A1 _)
  rw [AnyRule.acc, ← law_av (n := n) t w, integral_map (by fun_prop) (red_facts mA A0 A1 t).1.aestronglyMeasurable, accT]
  conv_lhs => rw [← L]
  rw [integral_map sh_meas.aemeasurable m1.aestronglyMeasurable, integral_prod_symm _ i2]
  refine integral_congr_ae (.of_forall fun p2 => ?_)
  simp only [red]
  refine integral_congr_ae (.of_forall fun p1 => ?_)
  simp only [sh]
  congr 1; funext j; ring

variable {D : ℕ}

local notation "Eu" => EuclideanSpace ℝ (Fin D)

/-- The bound of `prop:f-batch-tests`(ii) from its pointwise form: the mean acceptance `α` of a pair is at most the one of the penalty
test, and it may depend on anything. -/
theorem of_pointwise {q : Kernel Eu Eu} [IsMarkovKernel q] {μ : Measure Eu} [IsProbabilityMeasure μ] {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric (μ ⊗ₘ q) Prod.swap Λ) (hx : ∀ i, MemLp (fun x : Eu => x i) 2 μ) {v : Eu × Eu → ℝ≥0}
    (hv : Measurable v) (hvw : ∀ z, v z.swap = v z) {B : Eu × Eu → ℝ} (mB : Measurable B) (B0 : ∀ z, 0 ≤ B z)
    (iB : Integrable B (μ ⊗ₘ q)) {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (v z : ℝ) * B z)
    {α : Eu × Eu → ℝ} (mα : Measurable α) (α0 : ∀ z, 0 ≤ α z) (hdb : ∀ z, α z.swap * exp (-Λ z) = α z)
    (hle : ∀ z, ENNReal.ofReal (α z) ≤ Penalty.accN (NNReal.sqrt (v z)) (Λ z)) {i : Fin D}
    (hmin : ∀ j, jump (mh q _ mα.ennreal_ofReal) μ i ≤ jump (mh q _ mα.ennreal_ofReal) μ j) :
    jump (mh q _ mα.ennreal_ofReal) μ i ≤ 4 / 3.01 * (∫ z, B z ∂(μ ⊗ₘ q)) / (D * σ2) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Q ℱ (mh q _ mα.ennreal_ofReal) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      3.01 * (D * σ2) - (∫ z, B z ∂(μ ⊗ₘ q)) ≤ avar * (∫ z, B z ∂(μ ⊗ₘ q))) := by
  have A1 : ∀ z, ENNReal.ofReal (α z) ≤ 1 := fun z => (hle z).trans (accN_le_one _ _)
  have hr := reversible (hA := mα.ennreal_ofReal) hΛ A1 fun z => by rw [← ENNReal.ofReal_mul (α0 _), hdb]
  have := isMarkov_mh (q := q) (hA := mα.ennreal_ofReal) A1
  have E0 : 0 ≤ ∫ z, B z ∂(μ ⊗ₘ q) := integral_nonneg B0
  obtain ⟨c0, c⟩ := AnyProposal.cost (hA := mα.ennreal_ofReal) (i := i) A1 hr σ0 (by norm_num : (0 : ℝ) < 4 / 3.01) E0
    (AnyProposal.total_le MeasurableSet.univ (by rwa [Measure.restrict_univ]) (s := fun z => NNReal.sqrt (v z)) (by fun_prop)
      (fun z => by rw [hvw]) (fun z => by rw [AnyProposal.pen, Set.indicator_univ]; exact hle z) (by fun_prop)
      (fun z => by rw [Prod.fst_swap, Prod.snd_swap, norm_sub_rev]) mB B0 iB σ0
      (fun z => by rw [Real.coe_sqrt, sq_sqrt (v z).coe_nonneg]; exact hn z) cap_max)
    fun j => by
      rw [← AnyProposal.ofReal_jump hr.invariant (hx i), ← AnyProposal.ofReal_jump hr.invariant (hx j)]
      exact ENNReal.ofReal_le_ofReal (hmin j)
  refine ⟨?_, fun h1 Ω m0 Q _ ℱ x C avar hl => ?_⟩
  · rw [← AnyProposal.toReal_ejump]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) c0
  · obtain ⟨-, c1, c2⟩ := c h1 C hl
    rw [show (4 : ℝ) / (4 / 3.01) = 3.01 by norm_num] at c2
    exact c2.trans c1

/-- **`prop:f-batch-tests`(ii) for rules that see every term.** The batch at the pair `z` has `b z ≥ 1` terms `Λ z + t z ζ_j` with
independent standard normal `ζ_j`, and the variance `t z ^ 2` of a term is at least `σ₁² |x' - x|²`. The rule `A n s` is any measurable
function of the `n` terms with values in `[0, 1]` that satisfies detailed balance at every log ratio. -/
theorem any_rule_terms {q : Kernel Eu Eu} [IsMarkovKernel q] {μ : Measure Eu} [IsProbabilityMeasure μ] {Λ : Eu × Eu → ℝ}
    (hΛ : FlipSymmetric (μ ⊗ₘ q) Prod.swap Λ) (hx : ∀ i, MemLp (fun x : Eu => x i) 2 μ) {t : Eu × Eu → ℝ≥0}
    (ht : Measurable t) (htw : ∀ z, t z.swap = t z) {b : Eu × Eu → ℕ} (mb : Measurable b) (b1 : ∀ z, b z ≠ 0) (hbw : ∀ z,
        b z.swap = b z)
    (ib : Integrable (fun z => (b z : ℝ)) (μ ⊗ₘ q)) {σ2 : ℝ} (σ0 : 0 < σ2) (hn : ∀ z, σ2 * ‖z.2 - z.1‖ ^ 2 ≤ (t z : ℝ) ^ 2)
    {A : ∀ n : ℕ, ℝ≥0 → (Fin n → ℝ) → ℝ} (mA : ∀ n s, Measurable (A n s)) (A0 : ∀ n s y, 0 ≤ A n s y) (A1 : ∀ n s y, A n s y ≤ 1)
    (hdb : ∀ n s, n ≠ 0 → s ≠ 0 → ∀ w, accT (A n s) s w = exp (-w) * accT (A n s) s (-w))
    (hA : Measurable fun z => accT (A (b z) (t z)) (t z) (Λ z)) {i : Fin D}
    (hmin : ∀ j, jump (mh q _ hA.ennreal_ofReal) μ i ≤ jump (mh q _ hA.ennreal_ofReal) μ j) :
    jump (mh q _ hA.ennreal_ofReal) μ i ≤ 4 / 3.01 * (∫ z, (b z : ℝ) ∂(μ ⊗ₘ q)) / (D * σ2) ∧
    (Var[fun x : Eu => x i; μ] = 1 → ∀ {Ω : Type*} {m0 : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
      {ℱ : Filtration ℕ m0} {x : ℕ → Ω → Eu} (_ : ReversibleChain.Chain Q ℱ (mh q _ hA.ennreal_ofReal) μ x) {avar : ℝ}
      (_ : Tendsto (fun n : ℕ => Var[fun ω => ∑ k ∈ range n, x k ω i; Q] / n) atTop (𝓝 avar)),
      3.01 * (D * σ2) - (∫ z, (b z : ℝ) ∂(μ ⊗ₘ q)) ≤ avar * (∫ z, (b z : ℝ) ∂(μ ⊗ₘ q))) := by
  have b0 : ∀ z, (0:ℝ) < b z := fun z => by exact_mod_cast Nat.pos_of_ne_zero (b1 z)
  -- detailed balance at the log ratio of the pair, since no noise forces `x' = x`
  have bal : ∀ z, accT (A (b z) (t z)) (t z) (Λ z) = exp (-Λ z) * accT (A (b z) (t z)) (t z) (-Λ z) := fun z => by
    rcases eq_or_ne (t z) 0 with e | e
    · have h : z.2 = z.1 := by
        by_contra h
        have h1 := hn z
        rw [e, NNReal.coe_zero, zero_pow two_ne_zero, ← mul_zero (0 : ℝ)] at h1
        exact AnyProposal.no_move σ0 h1 (.inr h) rfl
      rw [AnyProposal.ratio_zero hΛ.odd h]; simp
    · exact hdb _ _ (b1 z) e (Λ z)
  refine of_pointwise (v := fun z => t z ^ 2 / b z) hΛ hx (by fun_prop) (fun z => by rw [htw, hbw]) (by fun_prop) (fun z => (b0 z).le)
    ib σ0 (fun z => ?_) hA (fun z => integral_nonneg fun ζ => A0 _ _ _) (fun z => ?_) (fun z => ?_) hmin
  · push_cast; rw [div_mul_cancel₀ _ (b0 z).ne']; exact hn z
  · rw [hbw, htw, hΛ.odd, bal z, mul_comm]
  · have : NeZero (b z) := ⟨b1 z⟩
    obtain ⟨f1, f2, f3⟩ := red_facts (mA (b z) (t z)) (A0 _ _) (A1 _ _) (t z)
    have R := reduce (mA (b z) (t z)) (A0 _ _) (A1 _ _) (t z)
    rw [R]
    refine AnyRule.acc_le_accN f1 f2 f3 f1 f2 f3 (fun h w => ?_) ?_
    · rw [← R, ← R]; exact hdb _ _ (b1 z) (fun e => h (by simp [e])) w
    · rw [← R, ← R]; exact bal z

/-- The penalty test on the mean of the terms, as a rule on all terms. -/
noncomputable def pen (n : ℕ) (s : ℝ≥0) (T : Fin n → ℝ) : ℝ := min 1 (exp (-((n : ℝ)⁻¹ * ∑ j, T j) - s ^ 2 / (2 * n)))

/-- It satisfies the hypotheses of `any_rule_terms`. -/
theorem pen_rule (n : ℕ) (s : ℝ≥0) : Measurable (pen n s) ∧ (∀ T, 0 ≤ pen n s T) ∧ (∀ T, pen n s T ≤ 1) ∧
    (n ≠ 0 → s ≠ 0 → ∀ w, accT (pen n s) s w = exp (-w) * accT (pen n s) s (-w)) := by
  refine ⟨by unfold pen; fun_prop, fun T => le_min zero_le_one (exp_pos _).le, fun T => min_le_left _ _, fun n1 s1 w => ?_⟩
  have : NeZero n := ⟨n1⟩
  have n0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero n1
  have ma := av_meas (J := Fin n) (E := ℝ)
  obtain ⟨v, hv⟩ : ∃ v : ℝ≥0, v = s ^ 2 / n := ⟨_, rfl⟩
  have v0 : v ≠ 0 := by rw [hv]; positivity
  have m : Measurable fun y : ℝ => min 1 (exp (-y - v / 2)) := by fun_prop
  -- the rule sees the mean of the terms, which is normal with the variance `v`
  have key : ∀ w, accT (pen n s) s w = AnyRule.acc (fun y => min 1 (exp (-y - v / 2))) v w := fun w => by
    rw [AnyRule.acc, hv, ← law_av (n := n) s w, integral_map (by fun_prop) (by rw [← hv]; exact m.aestronglyMeasurable), accT]
    refine integral_congr_ae (.of_forall fun ζ => ?_)
    simp only [pen]
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, av_eq, Fintype.card_fin, smul_eq_mul]
    push_cast
    congr 2; field_simp
  rw [key, key]
  refine (AnyRule.balance_iff m (fun _ => le_min zero_le_one (exp_pos _).le) (fun _ => min_le_left _ _) m
    (fun _ => le_min zero_le_one (exp_pos _).le) (fun _ => min_le_left _ _) v0).mpr (.of_forall fun y => ?_) w
  rw [mul_min_of_nonneg _ _ (exp_pos _).le, mul_one, ← exp_add, min_comm]
  congr 1
  rw [show -y - (v : ℝ) / 2 + (-(-y - v) - v / 2) = 0 by ring, exp_zero]

end Rules

end RTS.OracleExamples
