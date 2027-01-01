import RTS.Paper.Thermostat.SmoothPosterior
import RTS.Accuracy.Blocks.DelocalizedEntries
import RTS.Accuracy.BiasSize.BiasSizeBetter

/-!
# The size of the bias, and one parameter among many (`thm:s-size`, `prop:many`, statements of the Online Supplement)

The section `sec:s-many` of the Online Supplement contains these statements, and the paper mentions them in `sec:cancellation`. The assumptions are
those of the appendix `app:bias` of the paper: the derivatives of `L` of order two and higher are bounded, the score points inward far from the
origin, and the errors of the gradients are bounded together with all their derivatives.

The bound `eq:size` for the part of the bias that comes from the batches is in `thm:s-size`(ii). Let `H(x) ≽ λ I` for every `x` with `λ > 0`, and
let `C_γ = max {1/γ, 1/√λ}`. Then

`|b_f - b_f⁰| ≤ C_γ Var_π(f)^{1/2} (E_π[|Σ₁ s|² / (16 B²) + 2 |T₃|² / (9 B⁴)])^{1/2}`,

where `T₃(x)` is the array with the entries `E[ζ_a ζ_b ζ_k]`, and `ζ` is the error of a single estimate at `x`.

> **Proposition (One parameter among many).** Suppose that `|∂_i ∂_j L| ≤ Ω_ij` for all `i ≠ j`, that `|(Σ₁)_ij| ≤ B Θ_ij` for all `i` and `j`,
> and that for every `j`
>
> `λ ≤ ∂_j² L ≤ Λ`, `∑_{i ≠ j} Ω_ji ≤ ω < λ`, `∑_i Θ_ji ≤ c₂`, `∑_{a,b} |∂_a ∂_b ∂_j L| ≤ c₃`, `∑_{a,b} |(T₃)_abj| ≤ B² c₄`.
>
> Let `γ² ≥ 2 (λ + Λ)`. If `f` depends on one parameter and has the Lipschitz constant one, then
>
> `|b_f| ≤ (1/(λ - ω)) [(1/4) (Λ + ω + c₂) √Λ + (1/8 + √2/24) c₃ + (√2/3) c₄]`.

**Where to look.** `bias_size` is the bound `eq:size`, and `one_parameter` is the proposition, with its conditions in the structure
`WeakInteraction`. The assumptions of the appendix `app:bias` are `SmoothSetting` in `SmoothPosterior.lean`. `OnlyStationary` and `BiasSecond`
are defined in `StationaryLaw.lean`.

**Notation.** `B = 2 |J|`. The coefficient `b_f` belongs to Algorithm 1 and `b_f⁰` to the chain with full scores (`fullStep`).
`hessianMatrix L x` is `∇²L(x)`, `score L` is `s`, and `covMatrix p fun i => g i x` is `Σ₁(x)`. In `one_parameter` the parameter space is
`ℝ^D`, the vector `unit j` is the unit vector of the parameter `j`, and `partialDeriv j f` is the partial derivative `∂_j f`. The names `lam`,
`Lam` and `om` stand for `λ`, `Λ` and `ω`. The functions `f` belong to the class `𝒮` of the appendix `app:bias`, which contains the functions of
Theorem 4 (`ExponentialGrowth.slow`).

**Differences from the text.** In the bound with `c₃` the derivatives are taken in the order `∂_j ∂_a ∂_b L`. The order does not matter, because
`L` is smooth.

**The assumptions can hold.** A logistic regression with a normal prior satisfies those of `bias_size` (`logistic_setting`). The file
`RTS/Accuracy/Blocks/SparseLogisticChain.lean` of the archive checks the conditions of `one_parameter` for logistic regressions in which every
observation involves few parameters and every parameter few observations, with numbers that do not depend on `D`.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open Real (exp log)
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.Paper.Thermostat

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [MeasurableSpace ι]

/-- The Hessian matrix `∇²L(x)`. -/
noncomputable def hessianMatrix (L : E → ℝ) (x : E) : E →L[ℝ] E := fderiv ℝ (gradient L) x

/-- The entry `E[(ζ · a)(ζ · b)(ζ · c)]` of the array `T₃(x)` of third moments, where `ζ` is the error of a single estimate of the score at
`x`. -/
noncomputable def thirdMoment (L : E → ℝ) (p : Measure ι) (g : ι → E → E) (x a b c : E) : ℝ :=
  ∫ i, ⟪g i x - score L x, a⟫ * ⟪g i x - score L x, b⟫ * ⟪g i x - score L x, c⟫ ∂p

/-- The number `|T₃(x)|²`: the sum of the squares of all entries, for the vectors `a`, `b`, `c` of an orthonormal basis. -/
noncomputable def thirdMomentSq (L : E → ℝ) (p : Measure ι) (g : ι → E → E) (x : E) : ℝ :=
  ∑ a, ∑ b, ∑ c, thirdMoment L p g x (stdOrthonormalBasis ℝ E a) (stdOrthonormalBasis ℝ E b) (stdOrthonormalBasis ℝ E c) ^ 2

/-- The unit vector of the parameter `j`. -/
noncomputable abbrev unit {D : ℕ} (j : Fin D) : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single j 1

/-- The partial derivative `∂_j f`. -/
noncomputable def partialDeriv {D : ℕ} (j : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  fderiv ℝ f x (unit j)

/-- **The conditions of `one_parameter`** on the matrices `Ω` and `Θ` and on the numbers `λ`, `Λ`, `ω`, `c₂`, `c₃` and `c₄`. -/
structure WeakInteraction {D : ℕ} (L : EuclideanSpace ℝ (Fin D) → ℝ) (p : Measure ι)
    (g : ι → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) (B : ℝ) (Ω Θ : Fin D → Fin D → ℝ) (lam Lam om c₂ c₃ c₄ : ℝ) : Prop where
  /-- `|∂_i ∂_j L| ≤ Ω_ij` for `i ≠ j` -/
  coupling : ∀ x i j, i ≠ j → |partialDeriv i (partialDeriv j L) x| ≤ Ω i j
  /-- `|(Σ₁)_ij| ≤ B Θ_ij` -/
  noise : ∀ x i j, |⟪unit i, covMatrix p (fun k => g k x) (unit j)⟫| ≤ B * Θ i j
  /-- `λ ≤ ∂_j² L ≤ Λ` -/
  curvature : ∀ x j, lam ≤ partialDeriv j (partialDeriv j L) x ∧ partialDeriv j (partialDeriv j L) x ≤ Lam
  /-- `∑_{i ≠ j} Ω_ji ≤ ω < λ` -/
  weak : (∀ j, ∑ i ∈ univ.erase j, Ω j i ≤ om) ∧ om < lam
  /-- `∑_i Θ_ji ≤ c₂` -/
  noise_sum : ∀ j, ∑ i, Θ j i ≤ c₂
  /-- `∑_{a,b} |∂_j ∂_a ∂_b L| ≤ c₃` -/
  third_sum : ∀ x j, ∑ a, ∑ b, |partialDeriv j (partialDeriv a (partialDeriv b L)) x| ≤ c₃
  /-- `∑_{a,b} |(T₃)_abj| ≤ B² c₄` -/
  skew_sum : ∀ x j, ∑ a, ∑ b, |thirdMoment L p g x (unit a) (unit b) (unit j)| ≤ B ^ 2 * c₄

end Definitions

/-! ### These definitions are those of the archive -/

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The functions of Theorem 4 belong to the class `𝒮`. -/
theorem ExponentialGrowth.slow {f : E → ℝ} (hf : ExponentialGrowth f) : SlowGrowth fun z : State E => f z.1 := by
  refine ⟨hf.1.comp contDiff_fst, fun k θ θ0 => ?_⟩
  obtain ⟨C, hC⟩ := hf.2 k
  refine ⟨|C| * exp (C ^ 2 / (4 * θ)), fun z => ?_⟩
  have e : ‖iteratedFDeriv ℝ k (fun z : State E => f z.1) z‖ ≤ ‖iteratedFDeriv ℝ k f z.1‖ * ∏ _ : Fin k, ‖ContinuousLinearMap.fst ℝ E E‖ := by
    have q := (ContinuousLinearMap.fst ℝ E E).iteratedFDeriv_comp_right hf.1 z (i := k) (by exact_mod_cast le_top)
    have c : (fun z : State E => f z.1) = f ∘ (ContinuousLinearMap.fst ℝ E E) := rfl
    rw [c, q]
    exact ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
  have n : ∏ _ : Fin k, ‖ContinuousLinearMap.fst ℝ E E‖ ≤ 1 := by
    rw [prod_const]; exact pow_le_one₀ (ContinuousLinearMap.opNorm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E E)
  have a : ‖iteratedFDeriv ℝ k (fun z : State E => f z.1) z‖ ≤ ‖iteratedFDeriv ℝ k f z.1‖ :=
    e.trans ((mul_le_mul_of_nonneg_left n (norm_nonneg _)).trans_eq (mul_one _))
  have q : C * ‖z.1‖ ≤ C ^ 2 / (4 * θ) + θ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) := by
    have s : 0 ≤ (C - 2 * θ * ‖z.1‖) ^ 2 / (4 * θ) := by positivity
    have : (C - 2 * θ * ‖z.1‖) ^ 2 / (4 * θ) = C ^ 2 / (4 * θ) - C * ‖z.1‖ + θ * ‖z.1‖ ^ 2 := by field_simp; ring
    have v : 0 ≤ θ * ‖z.2‖ ^ 2 := by positivity
    rw [mul_add]; linarith
  calc _ ≤ C * exp (C * ‖z.1‖) := a.trans (hC z.1)
    _ ≤ |C| * exp (C * ‖z.1‖) := mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le
    _ ≤ |C| * (exp (C ^ 2 / (4 * θ)) * exp (θ * (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))) := by
      rw [← Real.exp_add]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr q) (abs_nonneg C)
    _ = _ := by ring

variable [FiniteDimensional ℝ E]

theorem fderiv_score (L : E → ℝ) (x : E) : fderiv ℝ (score L) x = -hessianMatrix L x := by
  have : score L = fun x => -gradient L x := rfl
  rw [this, fderiv_fun_neg]; rfl

/-- The derivatives of the score are the second derivatives of `L`. -/
theorem score_deriv {L : E → ℝ} (h : ContDiff ℝ ∞ L) (x u v : E) :
    ⟪fderiv ℝ (score L) x u, v⟫ = -fderiv ℝ (fun y => fderiv ℝ L y v) x u := by
  have d := ((score_smooth h).1.differentiable (by simp) x).hasFDerivAt
  have e : (fun y => fderiv ℝ L y v) = fun y => -⟪score L y, v⟫ := funext fun y => grad_score L y v
  have k : HasFDerivAt (fun y => -⟪score L y, v⟫) _ x := (d.inner ℝ (hasFDerivAt_const v x)).neg
  rw [e, k.fderiv]
  simp

theorem score_deriv₂ {L : E → ℝ} (h : ContDiff ℝ ∞ L) (x u v w : E) :
    ⟪fderiv ℝ (fderiv ℝ (score L)) x u v, w⟫ = -fderiv ℝ (fun y => fderiv ℝ (fun y => fderiv ℝ L y w) y v) x u := by
  have cs : ContDiff ℝ ∞ (fderiv ℝ (score L)) := (score_smooth h).1.fderiv_right (by simp)
  have d := (cs.differentiable (by simp) x).hasFDerivAt
  have e : (fun y => fderiv ℝ (fun y => fderiv ℝ L y w) y v) = fun y => -⟪fderiv ℝ (score L) y v, w⟫ := funext fun y => by
    rw [score_deriv h, neg_neg]
  have k : HasFDerivAt (fun y => fderiv ℝ (score L) y v) ((ContinuousLinearMap.apply ℝ E v).comp (fderiv ℝ (fderiv ℝ (score L)) x)) x :=
    (ContinuousLinearMap.apply ℝ E v).hasFDerivAt.comp x d
  have k' : HasFDerivAt (fun y => -⟪fderiv ℝ (score L) y v, w⟫) _ x := (k.inner ℝ (hasFDerivAt_const w x)).neg
  rw [e, k'.fderiv]
  simp

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p] {L : E → ℝ}
  {g : ι → E → E}

/-- The covariance matrix of a single estimate is that of its error. -/
theorem SmoothSetting.cov (A : SmoothSetting L p g) (x : E) :
    covMatrix p (fun i => g i x) = BatchVar.Cv (fun i => p.real {i}) fun i => g i x - score L x := by
  ext e
  rw [covMatrix, A.unbiased, integral_fintype Integrable.of_finite, BatchVar.Cv_apply, _root_.sum_apply]
  exact sum_congr rfl fun i _ => rfl

omit [FiniteDimensional ℝ E] in
theorem third_sum_eq (e : ι → E) (a b c : E) :
    ∫ i, ⟪e i, a⟫ * ⟪e i, b⟫ * ⟪e i, c⟫ ∂p = ∑ i, p.real {i} * (⟪e i, a⟫ * ⟪e i, b⟫ * ⟪e i, c⟫) := by
  rw [integral_fintype Integrable.of_finite]; rfl

end Bridge

/-! ### The size of the bias -/

section Size

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p]
  {L : E → ℝ} {g : ι → E → E}

/-- **The stationary distributions of both chains**, for all `h ≤ h₁`. This is how the statements below use the archive. -/
theorem laws_exist (A : SmoothSetting L p g) (hB : 2 ≤ Fintype.card J) {γ h₁ : ℝ}
    (one : ∀ h, 0 < h → h ≤ h₁ → NfxBias.One {0} (ChainStep.Pk (score L)
        (fun b x => CutSharp.nv (BatchVar.av fun i => g i x - score L x) b) (batchLaw J p)
        (CutSharp.Kx (3 / 2) fun (a : J → ι) x => CutSharp.Rb (fun i => g i x - score L x) 1 a) γ h) ∧
      NfxBias.One {0} (NfxBias.fullG (score L) γ h)) :
    ∃ μ μ₀ : ℝ → Measure (State E),
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (step h γ g) (drawLaw J E p) (μ h) ∧
        OnlyStationary (fullStep L h γ) (stdGaussian E) (μ₀ h)) ∧
      ∀ f b,
        (NfxBias.Order2 {0} (posterior L) (ChainStep.Pk (score L)
          (fun b x => CutSharp.nv (BatchVar.av fun i => g i x - score L x) b) (batchLaw J p)
          (CutSharp.Kx (3 / 2) fun (a : J → ι) x => CutSharp.Rb (fun i => g i x - score L x) 1 a) γ) h₁ f b →
            BiasSecond μ h₁ (posterior L) f b) ∧
        (NfxBias.Order2 {0} (posterior L) (NfxBias.fullG (score L) γ) h₁ f b → BiasSecond μ₀ h₁ (posterior L) f b) := by
  have kA := fun h z => algorithm_kernel (p := p) (J := J) hB A.continuous_score (fun i => (A.errors i).1.continuous)
    (fun i x => (add_sub_cancel (score L x) (g i x)).symm) h γ z
  have kF := fun h z => full_kernel A.continuous_score h γ z
  have mA : ∀ h, Measurable fun q : State E × Draws J ι E => step h γ g q.1 q.2 := fun h =>
    step_measurable (fun i => (A.continuous i).measurable) h γ
  have mF := fun h => fullStep_measurable A.continuous_score h γ
  have ex : ∀ h, ∃ m : Measure (State E) × Measure (State E), 0 < h → h ≤ h₁ →
      OnlyStationary (step h γ g) (drawLaw J E p) m.1 ∧ OnlyStationary (fullStep L h γ) (stdGaussian E) m.2 := fun h => by
    by_cases c : 0 < h ∧ h ≤ h₁
    · obtain ⟨m, hm⟩ := exists_only (mA h) (kA h) (one h c.1 c.2).1
      obtain ⟨m', hm'⟩ := exists_only (mF h) (kF h) (one h c.1 c.2).2
      exact ⟨(m, m'), fun _ _ => ⟨hm, hm'⟩⟩
    · exact ⟨(0, 0), fun a b => (c ⟨a, b⟩).elim⟩
  choose m hm using ex
  exact ⟨fun h => (m h).1, fun h => (m h).2, hm, fun f b =>
    ⟨biasSecond_of_order mA kA fun h a c => (hm h a c).1, biasSecond_of_order mF kF fun h a c => (hm h a c).2⟩⟩

/-- **The size of the bias**: a bound for the part that comes from the batches. -/
theorem bias_size (A : SmoothSetting L p g) {lam γ : ℝ} (l0 : 0 < lam) (convex : ∀ x, lam • (1 : E →L[ℝ] E) ≤ hessianMatrix L x)
    (hγ : 0 < γ) (hB : 2 ≤ Fintype.card J) {B : ℝ} (B_eq : B = 2 * Fintype.card J) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ μ₀ : ℝ → Measure (State E),
      -- for all small `h`, `μ h` is the only stationary distribution of Algorithm 1, and `μ₀ h` that of the chain with full scores
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (step h γ g) (drawLaw J E p) (μ h) ∧
        OnlyStationary (fullStep L h γ) (stdGaussian E) (μ₀ h)) ∧
      ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) →
        ∃ b b₀ : ℝ, BiasSecond μ h₁ (posterior L) f b ∧ BiasSecond μ₀ h₁ (posterior L) f b₀ ∧
          |b - b₀| ≤ max (1 / γ) (1 / √lam) * √(Var[f; posterior L]) *
            √(∫ x, (‖covMatrix p (fun i => g i x) (score L x)‖ ^ 2 / (16 * B ^ 2) + 2 * thirdMomentSq L p g x / (9 * B ^ 4))
              ∂posterior L) := by
  classical
  obtain ⟨S, hs⟩ := A.force
  obtain ⟨h₁, h10, one, H⟩ := DuoSize.algo_size_low (κ := 3 / 2) (ν := batchLaw J p) (ξ := fun i x => g i x - score L x) (m := lam)
    A.smooth (grad_score L) hs l0 (fun x w => by
      have := form_of_le (convex x) w
      rw [fderiv_score]
      change ⟪w, lam • w⟫ ≤ ⟪w, hessianMatrix L x w⟫ at this
      change _ ≤ -⟪-hessianMatrix L x w, w⟫
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at this
      rw [inner_neg_left, neg_neg, real_inner_comm]; exact this)
    hγ (by norm_num) hB (fun i => measureReal_nonneg) (weights_sum (p := p)) A.errors A.mean_zero (batch_prob p)
  obtain ⟨μ, μ₀, hμ, or⟩ := laws_exist (J := J) A hB one
  refine ⟨h₁, h10, μ, μ₀, hμ, fun f hf => ?_⟩
  obtain ⟨b₀, b, O₀, O, bd, -⟩ := H f (slowGrowth_iff.mp hf)
  refine ⟨b, b₀, (or f b).1 O, (or f b₀).2 O₀, ?_⟩
  have cf : Continuous f := hf.1.continuous.comp (Continuous.prodMk_left (0 : E))
  have t : ∀ x, thirdMomentSq L p g x = ExplAlgo.T3 (fun i => p.real {i}) fun i => g i x - score L x := fun x => by
    simp only [thirdMomentSq, thirdMoment, third_sum_eq, ExplAlgo.T3]
  rw [variance_eq_integral cf.measurable.aemeasurable, B_eq]
  simp only [A.cov, t]
  exact bd

end Size

/-! ### One parameter among many -/

section One

variable {D : ℕ} [NeZero D] {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι}
  [IsProbabilityMeasure p] {L : EuclideanSpace ℝ (Fin D) → ℝ} {g : ι → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
  {Ω Θ : Fin D → Fin D → ℝ} {lam Lam om c₂ c₃ c₄ : ℝ}

/-- **One parameter among many.** The function `f` is `x ↦ ψ (x j)` with a function `ψ` of one variable. -/
theorem one_parameter (A : SmoothSetting L p g) (hB : 2 ≤ Fintype.card J)
    (W : WeakInteraction L p g (2 * Fintype.card J) Ω Θ lam Lam om c₂ c₃ c₄) {γ : ℝ} (hγ : 0 < γ) (strong : 2 * (lam + Lam) ≤ γ ^ 2) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ : ℝ → Measure (State (EuclideanSpace ℝ (Fin D))),
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (step h γ g) (drawLaw J (EuclideanSpace ℝ (Fin D)) p) (μ h)) ∧
      ∀ (j : Fin D) (ψ : ℝ → ℝ), (∀ s t, |ψ s - ψ t| ≤ |s - t|) → SlowGrowth (fun z : State (EuclideanSpace ℝ (Fin D)) => ψ (z.1 j)) →
        ∃ b : ℝ, BiasSecond μ h₁ (posterior L) (fun x => ψ (x j)) b ∧
          |b| ≤ (lam - om)⁻¹ * (1 / 4 * (Lam + om + c₂) * √Lam + (1 / 8 + √2 / 24) * c₃ + √2 / 3 * c₄) := by
  classical
  let e := EuclideanSpace.basisFun (Fin D) ℝ
  have he : ∀ i, e i = unit i := fun i => EuclideanSpace.basisFun_apply _ _ i
  obtain ⟨j₀⟩ : Nonempty (Fin D) := ⟨0⟩
  have n0 : (0 : ℝ) < 2 * Fintype.card J := by have : 0 < Fintype.card J := by omega
                                               positivity
  have P : BlkGeom.Pot L (score L) := ⟨A.smooth, grad_score L, A.force, A.inward⟩
  -- the numbers are positive
  have Θ0 : ∀ i j, 0 ≤ Θ i j := fun i j => nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (W.noise 0 i j)) n0
  have om0 : 0 ≤ om := (sum_nonneg fun i hi => (abs_nonneg _).trans (W.coupling 0 j₀ i (ne_of_mem_erase hi).symm)).trans (W.weak.1 j₀)
  have l0 : 0 < lam := om0.trans_lt W.weak.2
  have L0 : 0 < Lam := l0.trans_le ((W.curvature 0 j₀).1.trans (W.curvature 0 j₀).2)
  have c20 : 0 ≤ c₂ := (sum_nonneg fun i _ => Θ0 j₀ i).trans (W.noise_sum j₀)
  have c30 : 0 ≤ c₃ := (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans (W.third_sum 0 j₀)
  have c40 : 0 ≤ c₄ := nonneg_of_mul_nonneg_right
    ((sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans (W.skew_sum 0 j₀)) (pow_pos n0 2)
  have sd : ∀ x i j, ⟪fderiv ℝ (score L) x (e j), e i⟫ = -partialDeriv j (partialDeriv i L) x := fun x i j => by
    rw [he, he, score_deriv A.smooth]; rfl
  have H : BlkEntry.Entries e (score L) (fun i => p.real {i}) (fun i x => g i x - score L x) (2 * Fintype.card J) lam Lam om c₃ c₂ c₄
      (fun i j => if i = j then 0 else Ω i j) Θ := by
    refine ⟨fun x j => ?_, fun x j => ?_, fun i j => ?_, fun x i j ne => ?_, fun i => ?_, fun x j => ?_, fun x i j => ?_, W.noise_sum,
      fun x j => ?_⟩
    · rw [sd, neg_neg]; exact (W.curvature x j).1
    · rw [sd, neg_neg]; exact (W.curvature x j).2
    · split_ifs with c
      · exact le_rfl
      · exact (abs_nonneg _).trans (W.coupling 0 i j c)
    · change |⟪fderiv ℝ (score L) x (e j), e i⟫| ≤ if i = j then 0 else Ω i j
      rw [BlkDeloc.pot_sym P, real_inner_comm, sd, abs_neg, ite_eq_right ne]; exact W.coupling x i j ne
    · refine (sum_le_sum fun j hj => ?_).trans (W.weak.1 i)
      change (if i = j then 0 else Ω i j) ≤ Ω i j
      rw [ite_eq_right (ne_of_mem_erase hj).symm]
    · have q : ∀ a b, ⟪fderiv ℝ (fderiv ℝ (score L)) x (e j) (e a), e b⟫ = -partialDeriv j (partialDeriv a (partialDeriv b L)) x :=
        fun a b => by rw [he, he, he, score_deriv₂ A.smooth]; rfl
      simp only [q, abs_neg]; exact W.third_sum x j
    · change |⟪BatchVar.Cv (fun i => p.real {i}) (fun i => g i x - score L x) (e j), e i⟫| ≤ _
      rw [← A.cov, he, he, real_inner_comm]; exact W.noise x i j
    · have q : ∀ a b, ⟪ExplAlgo.Tk (fun i => p.real {i}) (fun i => g i x - score L x) (e j) (e a), e b⟫ =
          thirdMoment L p g x (unit a) (unit b) (unit j) := fun a b => by
        rw [he, he, he, ExplAlgo.Tk_in, thirdMoment, third_sum_eq]
        exact sum_congr rfl fun i _ => by ring
      simp only [q]; exact W.skew_sum x j
  obtain ⟨h₁, h10, one, K⟩ := BlkEntry.entry_bias (J := J) (κ := 3 / 2) (ν := batchLaw J p) P H l0 L0 hγ (by norm_num) hB
    (fun i => measureReal_nonneg) (weights_sum (p := p)) A.errors A.mean_zero (batch_prob p)
  obtain ⟨μ, μ₀, hμ, or⟩ := laws_exist (J := J) A hB one
  refine ⟨h₁, h10, μ, fun h a b => (hμ h a b).1, fun j ψ lip hf => ?_⟩
  have t := slowGrowth_iff.mp hf
  obtain ⟨a, loc, sa⟩ := BlkEntry.entry_weak P H l0 W.weak.2 hγ strong (f := fun x => ψ (x j)) (l := fun i => if i = j then 1 else 0) t
    (fun i => by split_ifs <;> norm_num) fun x y => by
      have q : ∑ i, (if i = j then (1 : ℝ) else 0) * |⟪e i, y - x⟫| = |⟪e j, y - x⟫| := by
        rw [sum_eq_single j (fun i _ ne => by rw [ite_eq_right ne, zero_mul]) fun h => (h (mem_univ j)).elim, ite_eq_left rfl, one_mul]
      change |ψ (y j) - ψ (x j)| ≤ ∑ i, (if i = j then (1 : ℝ) else 0) * |⟪e i, y - x⟫|
      rw [q, he, EuclideanSpace.inner_single_left]
      refine (lip _ _).trans (le_of_eq ?_)
      simp
  obtain ⟨b₀, b, -, O, -, bd⟩ := K _ a t loc
  refine ⟨b, (or _ b).1 O, bd.trans ?_⟩
  have s1 : ∑ i, (if i = j then (1 : ℝ) else 0) = 1 := by
    rw [sum_eq_single j (fun i _ ne => ite_eq_right ne) fun h => (h (mem_univ j)).elim, ite_eq_left rfl]
  rw [s1, one_div] at sa
  have n : 0 ≤ (Lam + om + c₂) / 4 * √Lam + (1 / 8 + √2 / 24) * c₃ + √2 / 3 * c₄ := by positivity
  refine (mul_le_mul_of_nonneg_right sa n).trans (le_of_eq ?_)
  ring

end One

end RTS.Paper.Thermostat
