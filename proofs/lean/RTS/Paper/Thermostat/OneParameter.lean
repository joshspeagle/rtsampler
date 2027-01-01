import RTS.Paper.Thermostat.BiasField
import RTS.Accuracy.Blocks.DelocalizedEntries
import RTS.Accuracy.BiasSize.BiasSizeBetter

/-!
# The size of the bias, and one parameter among many (`thm:s-size`, `prop:many`, statements of the Online Supplement)

The section `sec:s-many` of the Online Supplement contains these statements, and the paper mentions them in `sec:cancellation`. The
assumptions are those of the appendix `app:bias` of the paper: the derivatives of `L` of order two and higher are bounded, the score points
inward far from the origin, and the errors of the gradients are bounded together with all their derivatives.

The bound `eq:size` for the part of the bias that comes from the batches is in `thm:s-size`(ii). Let `H(x) ≽ η I` for every `x` with a
number `η` of any sign, and let the posterior satisfy the Poincaré inequality `Var_π(u) ≤ E_π|∇u|² / λ` with `λ > 0`. Let
`C_γ = (1 + max {γ² - η, 0} / λ)^{1/2} / γ`. For `H(x) ≽ λ I` with `λ > 0` one can take `η = λ`, and then `C_γ = max {1/γ, 1/√λ}`. In both
cases

`|b_f - b_f⁰| ≤ C_γ Var_π(f)^{1/2} (E_π[|Σ₁ s|² / (16 B²) + 2 |T₃|² / (9 B⁴)])^{1/2}`,

where `T₃(x)` is the array with the entries `E[ζ_a ζ_b ζ_k]`, and `ζ` is the error of a single estimate at `x`.

> **Proposition (One parameter among many).** Suppose that `|∂_i ∂_j L| ≤ Ω_ij` for all `i ≠ j`, that `|(Σ₁)_ij| ≤ B Θ_ij` for all `i` and
> `j`, and that for every `j`
>
> `λ ≤ ∂_j² L ≤ Λ`, `∑_{i ≠ j} Ω_ji ≤ ω < λ`, `∑_i Θ_ji ≤ c₂`, `∑_{a,b} |∂_a ∂_b ∂_j L| ≤ c₃`, `∑_{a,b} |(T₃)_abj| ≤ B² c₄`.
>
> Let `γ² ≥ 2 (λ + Λ)`. If `f` depends on one parameter and has the Lipschitz constant one, then
>
> `|b_f| ≤ (1/(λ - ω)) [(1/4) (Λ + ω + c₂) √Λ + (1/8 + √2/24) c₃ + (√2/3) c₄]`.

**Where to look.** `bias_size_poincare` is the bound `eq:size`, `bias_size` is this bound for `H(x) ≽ λ I` with `λ > 0`, and `one_parameter` is the
proposition, with its conditions in the structure `WeakInteraction`. The assumptions of the appendix `app:bias` are `SmoothSetting` in
`SmoothPosterior.lean`. `OnlyStationary` and `BiasSecond` are defined in `StationaryLaw.lean`.

**Notation.** `B = 2 |J|`. The coefficient `b_f` belongs to Algorithm 1 and `b_f⁰` to the chain with full scores (`fullStep`).
`hessianMatrix L x` is `∇²L(x)`, `score L` is `s`, and `covMatrix p fun i => g i x` is `Σ₁(x)`. In `one_parameter` the parameter space is
`ℝ^D`, the vector `unit j` is the unit vector of the parameter `j`, and `partialDeriv j f` is the partial derivative `∂_j f`. The names
`lam`, `Lam` and `om` stand for `λ`, `Λ` and `ω`. The functions `f` belong to the class `𝒮` of the appendix `app:bias`, which contains the
functions of Theorem 4 (`ExponentialGrowth.slow`).

**Differences from the text.** In the bound with `c₃` the derivatives are taken in the order `∂_j ∂_a ∂_b L`. The order does not matter,
because `L` is smooth.

**The assumptions can hold.** A logistic regression with a normal prior satisfies those of `bias_size` (`logistic_setting`). In
`RTS/Accuracy/BiasSize/PerturbedPoincare.lean` the archive proves the Poincaré inequality for a logistic regression with randomly flipped
labels, whose `L` need not be convex (`HypoFlip.flip_target`). The file `RTS/Accuracy/Blocks/SparseLogisticChain.lean` of the archive checks
the conditions of `one_parameter` for logistic regressions in which every observation involves few parameters and every parameter few
observations, with numbers that do not depend on `D`.
-/

open MeasureTheory Measure ProbabilityTheory Finset
open Real (exp log)
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.Paper.Thermostat

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ι : Type*} [MeasurableSpace ι]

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

variable [FiniteDimensional ℝ E]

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

/-- The curvature of `L` in the archive. -/
theorem curvature_form {η : ℝ} (low : ∀ x, η • (1 : E →L[ℝ] E) ≤ hessianMatrix L x) (x w : E) :
    η * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ (score L) x w, w⟫ := by
  have := form_of_le (low x) w
  rw [fderiv_score]
  change ⟪w, η • w⟫ ≤ ⟪w, hessianMatrix L x w⟫ at this
  change _ ≤ -⟪-hessianMatrix L x w, w⟫
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at this
  rw [inner_neg_left, neg_neg, real_inner_comm]; exact this

/-- **The size of the bias without convexity**: a bound for the part that comes from the batches. The number `η` is a lower bound of the
curvature of `L`, which may be negative, and `lam` is a constant in the Poincaré inequality of the posterior. -/
theorem bias_size_poincare (A : SmoothSetting L p g) {η lam γ : ℝ} (low : ∀ x, η • (1 : E →L[ℝ] E) ≤ hessianMatrix L x) (l0 : 0 < lam)
    (poincare : ∀ u : E → ℝ, SlowGrowth (fun z : State E => u z.1) → Var[u; posterior L] ≤ (∫ x, ‖gradient u x‖ ^ 2 ∂posterior L) / lam)
    (hγ : 0 < γ) (hB : 2 ≤ Fintype.card J) {B : ℝ} (B_eq : B = 2 * Fintype.card J) :
    ∃ h₁ : ℝ, 0 < h₁ ∧ ∃ μ μ₀ : ℝ → Measure (State E),
      -- for all small `h`, `μ h` is the only stationary distribution of Algorithm 1, and `μ₀ h` that of the chain with full scores
      (∀ h, 0 < h → h ≤ h₁ → OnlyStationary (step h γ g) (drawLaw J E p) (μ h) ∧
        OnlyStationary (fullStep L h γ) (stdGaussian E) (μ₀ h)) ∧
      ∀ f : E → ℝ, SlowGrowth (fun z : State E => f z.1) →
        ∃ b b₀ : ℝ, BiasSecond μ h₁ (posterior L) f b ∧ BiasSecond μ₀ h₁ (posterior L) f b₀ ∧
          |b - b₀| ≤ √(1 + max (γ ^ 2 - η) 0 / lam) / γ * √(Var[f; posterior L]) *
            √(∫ x, (‖covMatrix p (fun i => g i x) (score L x)‖ ^ 2 / (16 * B ^ 2) + 2 * thirdMomentSq L p g x / (9 * B ^ 4))
              ∂posterior L) := by
  classical
  have cont : ∀ {f : E → ℝ}, SlowGrowth (fun z : State E => f z.1) → Continuous f := fun hf =>
    hf.1.continuous.comp (Continuous.prodMk_left (0 : E))
  have T : HypoSize.Target L (score L) η lam := ⟨A.smooth, grad_score L, A.force, A.inward, curvature_form low, l0, fun u hu => by
    have k := poincare u (slowGrowth_iff.mpr hu)
    rw [variance_eq_integral (cont (slowGrowth_iff.mpr hu)).measurable.aemeasurable] at k
    have e : ∀ x, ‖gradient u x‖ = ‖fderiv ℝ u x‖ := fun x => LinearIsometryEquiv.norm_map _ _
    simp only [e] at k
    exact k⟩
  obtain ⟨h₁, h10, one, H⟩ := DuoSize.algo_size (κ := 3 / 2) (ν := batchLaw J p) (ξ := fun i x => g i x - score L x) T
    hγ (by norm_num) hB (fun i => measureReal_nonneg) (weights_sum (p := p)) A.errors A.mean_zero (batch_prob p)
  obtain ⟨μ, μ₀, hμ, or⟩ := laws_exist (J := J) A hB one
  refine ⟨h₁, h10, μ, μ₀, hμ, fun f hf => ?_⟩
  obtain ⟨b₀, b, O₀, O, bd, -⟩ := H f (slowGrowth_iff.mp hf)
  refine ⟨b, b₀, (or f b).1 O, (or f b₀).2 O₀, ?_⟩
  have t : ∀ x, thirdMomentSq L p g x = ExplAlgo.T3 (fun i => p.real {i}) fun i => g i x - score L x := fun x => by
    simp only [thirdMomentSq, thirdMoment, third_sum_eq, ExplAlgo.T3]
  rw [variance_eq_integral (cont hf).measurable.aemeasurable, B_eq]
  simp only [cov_errors A.mean_zero, t]
  exact bd

/-- **The size of the bias** for a convex `L`: a bound for the part that comes from the batches. If the curvature of `L` is at least `lam`,
the posterior satisfies the Poincaré inequality with the constant `lam`. -/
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
  obtain ⟨S, hs⟩ := A.force
  have T := HypoSize.target_low A.smooth (grad_score L) hs l0 (curvature_form convex)
  have k := bias_size_poincare (J := J) A convex l0 (fun u hu => by
    have cu : Continuous u := hu.1.continuous.comp (Continuous.prodMk_left (0 : E))
    rw [variance_eq_integral cu.measurable.aemeasurable]
    have e : ∀ x, ‖gradient u x‖ = ‖fderiv ℝ u x‖ := fun x => LinearIsometryEquiv.norm_map _ _
    simp only [e]
    exact T.poinc u (slowGrowth_iff.mp hu)) hγ hB B_eq
  rwa [show √(1 + max (γ ^ 2 - lam) 0 / lam) / γ = max (1 / γ) (1 / √lam) from DuoConst.Cd_low l0 hγ] at k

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
      rw [← cov_errors A.mean_zero, he, he, real_inner_comm]; exact W.noise x i j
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
