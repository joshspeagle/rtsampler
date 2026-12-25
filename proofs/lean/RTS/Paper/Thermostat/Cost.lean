import RTS.Paper.Thermostat.ManyData
import RTS.Paper.Thermostat.Price
import RTS.LargeData.CostLargeData.CostWarmUpAllParts

/-!
# Gradient cost of the directional thermostat (`thm:cost`, Theorem 10)

The paper (writing `γ_r` for refresh friction, `x_⋆` for the mode/mean, `n` for run length, and `M₀, M_max` for the dimensionless horizon
bounds, called `γ`, `m`, `K`, and `T₀, T` in the Lean definitions below):

> **Theorem 10 (Gradient cost of the directional thermostat).** Let `x̄_n` be the average of the first `n` positions of Algorithm 1, and define
> the refresh cost
>
> `c_{γ_r}(w) = (4B/h²) tanh (γ_r h/2) |H⁻¹ w|² / (wᵀ H⁻¹ w)`.
>
> (i) Under the setting and step-size rule of Theorem 6, the scaled mean squared error `n B E[(w · (x̄_n - x_⋆))²] / (wᵀ H⁻¹ w)` converges as
> `n → ∞` from every start with finite second moments to a finite limit `cost(w)` satisfying
>
> `c(w) + 0.707 c_{γ_r}(w) ≤ cost(w) ≤ 1.361 c(w) + c_{γ_r}(w)`.
>
> (ii) Under the large-sample setting of Theorem 8 with the automatic step size `h` and `c(w)` evaluated at `x_⋆`, fix any `δ ∈ (0, 1)` and
> `M_max > 0`. There exist constants `c₀, C, M₀, N₁ > 0` depending on the data only through the constants of Theorem 8 (with only `N₁` depending
> on `M_max`) such that for all `N ≥ N₁`, outside a warm-up failure event of probability at most `e^{-c₀ R}`, every `w ≠ 0` admits a number
> `cost(w)` satisfying
>
> `c(w) - C √N ≤ cost(w) ≤ 1.361 c(w) + C √N`.
>
> Setting `σ_n² = cost(w) wᵀ H⁻¹ w / (n B)`, for all `M₀ N ≤ n ≤ M_max N` the chain average `w · x̄_n` lies, with probability at least `1 - δ`,
> within distance `δ σ_n` of a random variable whose mean squared error for `w · x_⋆` is at most `(1 + δ) σ_n²`. If `L` is convex, the
> posterior mean and covariance replace `x_⋆` and `H⁻¹`.

The number `c(w) = wᵀ H⁻¹ Σ₁ H⁻¹ w / wᵀ H⁻¹ w` is equation (24). In Lean it is `drawCost`, from the file `Price.lean`. "At the mode" means that
`Σ₁` is the covariance matrix `Σ₁(m)`.

**Where to look.** `averagePosition` is `x̄_K`, and `refreshCost` is `c_γ(w)`. The two parts of the theorem are `cost_normal` and
`cost_many_data`. The conclusion of part (ii) for one step size is `CostNearMode`, and its statement on the average is `AverageError`.

**Notation.** `B` is `2 * Fintype.card J`. The matrix `Hinv` is `H⁻¹`, and `covMatrix p ζ` is `Σ₁`, the covariance matrix of the error of
one estimate of the score, if the observation has the distribution `p`.

**Differences from the paper.**
* `x̄_K` is the average of the positions after the steps `1, …, K`, so the start is not included.
* If `L` is convex, the mean and the covariance of the posterior replace `m` and `H⁻¹` in the statement on the average. The number `cost(w)`
  stays the same.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

universe u v w

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The cost of the refresh** (25), `c_γ(w) = (4B/h²) tanh (γh/2) |H⁻¹ w|² / (wᵀ H⁻¹ w)`. -/
noncomputable def refreshCost (B γ h : ℝ) (Hinv : E →L[ℝ] E) (w : E) : ℝ := 4 * B / h ^ 2 * tanh (γ * h / 2) * (‖Hinv w‖ ^ 2 / ⟪w, Hinv w⟫)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J ι : Type*} [Fintype J]

/-- **The average `x̄_K`** of the positions after the steps `1, …, K`. -/
noncomputable def averagePosition (h γ : ℝ) (g : ι → E → E) (K : ℕ) (ω : State E × (ℕ → Draws J ι E)) : E :=
  (K : ℝ)⁻¹ • ∑ k ∈ range K, (state h γ g (k + 1) ω).1

variable (J) [MeasurableSpace ι]

/-- **The error of the average.** Let `σ² = cost(w) wᵀ V w / (K B)`. For every direction `w` and for all `K` between `k₀` and `k₁` the average
`w · x̄_K` is, with a probability of at least `1 - δ`, within the distance `δ σ` of a random variable `Y` whose mean squared error as an estimate
of `w · x` is at most `(1 + δ) σ²`. -/
def AverageError (p : Measure ι) [IsProbabilityMeasure p] (g : ι → E → E) (start : Measure (State E)) (h γ : ℝ) (x : E) (V : E →L[ℝ] E)
    (cost : E → ℝ) (δ k₀ k₁ : ℝ) : Prop :=
  ∀ w, w ≠ 0 → ∀ K : ℕ, k₀ ≤ K → K ≤ k₁ →
    let σ := √(cost w * ⟪w, V w⟫ / (K * (2 * Fintype.card J)))
    ∃ Y : State E × (ℕ → Draws J ι E) → ℝ, MemLp Y 2 (runLaw J p start) ∧
      ∫ ω, (Y ω - ⟪w, x⟫) ^ 2 ∂runLaw J p start ≤ (1 + δ) * σ ^ 2 ∧
      1 - δ ≤ (runLaw J p start).real {ω | |⟪w, averagePosition h γ g K ω⟫ - Y ω| ≤ δ * σ}

/-- **The conclusion of part (ii) for the step size `h`.** The run starts at `q₀` with a standard normal velocity. -/
def CostNearMode [Fintype ι] (p : Measure ι) [IsProbabilityMeasure p] (loss : ι → E → ℝ) (m q₀ : E) (Hinv : E →L[ℝ] E)
    (γ C δ k₀ k₁ h : ℝ) : Prop :=
  ∃ cost : E → ℝ,
    -- `c(w) - C √N ≤ cost(w) ≤ 1.361 c(w) + C √N`
    (∀ w, w ≠ 0 → drawCost Hinv (covMatrix p fun i => dataScore loss i m) w - C * √(Fintype.card ι) ≤ cost w ∧
      cost w ≤ 1.361 * drawCost Hinv (covMatrix p fun i => dataScore loss i m) w + C * √(Fintype.card ι)) ∧
    -- the error relative to the mode `m` and the covariance matrix `H⁻¹`
    AverageError J p (dataScore loss) ((Measure.dirac q₀).prod (stdGaussian E)) h γ m Hinv cost δ k₀ k₁ ∧
    -- the error relative to the mean and the covariance matrix of the posterior, if `L` is convex
    (ConvexOn ℝ Set.univ (total loss) → AverageError J p (dataScore loss) ((Measure.dirac q₀).prod (stdGaussian E)) h γ
      (∫ x, x ∂posterior (total loss)) (covMatrix (posterior (total loss)) id) cost δ k₀ k₁)

end Definitions

/-! ### These definitions are those of the archive -/

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The covariance matrix of the errors in the archive. -/
theorem covMatrix_finite {ζ : ι → E} (mean0 : ∑ i, p.real {i} • ζ i = 0) : covMatrix p ζ = BatchVar.Cv (fun i => p.real {i}) ζ := by
  rw [covMatrix, integral_fintype (Integrable.of_finite)]
  have : ∫ i, ζ i ∂p = 0 := by rw [integral_fintype (Integrable.of_finite)]; exact mean0
  simp only [this, sub_zero]; rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem drawCost_eq (Hinv Sig : E →L[ℝ] E) (w : E) : drawCost Hinv Sig w = CostLaw.unit Hinv Sig w := by
  rw [CostLaw.unit, drawCost, real_inner_comm]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem refreshCost_eq (γ h : ℝ) (Hinv : E →L[ℝ] E) (w : E) : refreshCost (2 * Fintype.card J) γ h Hinv w =
    CostHalves.lam J h γ * CostLaw.unit Hinv (ContinuousLinearMap.id ℝ E) w := by
  rw [CostHalves.unit_one]; rfl

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [MeasurableSpace E] [BorelSpace E] in
theorem inner_average (h γ : ℝ) (g : ι → E → E) {K : ℕ} (K0 : 0 < K) (ω : State E × (ℕ → Draws J ι E)) (w m : E) :
    ∑ k ∈ range K, ⟪w, (state h γ g (k + 1) ω).1 - m⟫ = K * ⟪w, averagePosition h γ g K ω - m⟫ := by
  have K1 : (K : ℝ) ≠ 0 := by exact_mod_cast K0.ne'
  simp only [inner_sub_right, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, averagePosition, real_inner_smul_right, inner_sum]
  field_simp

variable [DecidableEq J]

/-- The cost of the archive after `K` steps. -/
theorem cost_eq (hB : 2 ≤ Fintype.card J) {H Hinv : E →L[ℝ] E} {m : E} {ζ : ι → E} {h γ : ℝ} (start : Measure (State E))
    [IsProbabilityMeasure start] (w : E) {K : ℕ} (K0 : 0 < K) :
    CostHalves.cost false J (fun i => p.real {i}) ζ (3 / 2) H Hinv m h γ (start.prod (Measure.dirac 0)) w K =
      K * (2 * Fintype.card J) * (∫ ω, ⟪w, averagePosition h γ (normalScore H m ζ) K ω - m⟫ ^ 2 ∂runLaw J p start) / ⟪w, Hinv w⟫ := by
  have K1 : (K : ℝ) ≠ 0 := by exact_mod_cast K0.ne'
  rw [BigCostLaw.cost_path (ν := batchLaw J p) hB (batch_prob p) start w K0]
  have e : ∀ o : State E × (ℕ → Draws J ι E),
      (∑ j ∈ range K, ⟪w, (GrowRuns.run (BigCostLaw.Fg ζ H m h γ) o.1 o.2 (j + 1)).1 - m⟫) ^ 2 =
        K ^ 2 * ⟪w, averagePosition h γ (normalScore H m ζ) K o - m⟫ ^ 2 := fun o => by
    rw [← mul_pow, ← inner_average h γ _ K0]
    simp only [state_eq]; rfl
  have i : ∫ o : State E × (ℕ → Draws J ι E), (∑ j ∈ range K, ⟪w, (GrowRuns.run (BigCostLaw.Fg ζ H m h γ) o.1 o.2 (j + 1)).1 - m⟫) ^ 2
      ∂start.prod (CostSequential.draws ((batchLaw J p).prod (stdGaussian E))) =
        K ^ 2 * ∫ ω, ⟪w, averagePosition h γ (normalScore H m ζ) K ω - m⟫ ^ 2 ∂runLaw J p start := by
    simp only [e]; exact integral_const_mul _ _
  rw [i]
  field_simp

/-- If everything outside of the event `A` lies in an event with a probability of at most `δ`, then `A` has at least the probability `1 - δ`. -/
theorem le_of_close {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A B : Set Ω} {δ : ℝ} (hB : P.real B ≤ δ)
    (h : ∀ o, o ∉ A → o ∈ B) : 1 - δ ≤ P.real A := by
  have u : (1 : ℝ) ≤ P.real A + P.real B := by
    rw [← probReal_univ (μ := P)]
    refine (measureReal_mono fun o _ => ?_).trans (measureReal_union_le A B)
    by_cases a : o ∈ A
    · exact Or.inl a
    · exact Or.inr (h o a)
  linarith

end Bridge

/-! ### Part (i) -/

section Normal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J ι : Type*} [Fintype J] [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p]
  {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ h : ℝ}

/-- **Theorem 10 (i)** (`thm:cost`). The mean square of `w · (x̄_K - m)` is an integral over all random numbers of the run. The limit
`cost w` is positive, so the integral is a finite number for all large `K`. -/
theorem cost_normal (setting : Setting J p H Hinv ζ γ) (m : E) (hh : 0 < h) (rule : StepRule J p H ζ γ h) :
    ∃ cost : E → ℝ, ∀ w, w ≠ 0 →
      (∀ start : Measure (State E), IsProbabilityMeasure start → MemLp id 2 start →
        Tendsto (fun K : ℕ => K * (2 * Fintype.card J) *
          (∫ ω, ⟪w, averagePosition h γ (normalScore H m ζ) K ω - m⟫ ^ 2 ∂runLaw J p start) / ⟪w, Hinv w⟫) atTop (𝓝 (cost w))) ∧
      -- `c(w) + 0.707 c_γ(w) ≤ cost(w) ≤ 1.361 c(w) + c_γ(w)`
      drawCost Hinv (covMatrix p ζ) w + 0.707 * refreshCost (2 * Fintype.card J) γ h Hinv w ≤ cost w ∧
      cost w ≤ 1.361 * drawCost Hinv (covMatrix p ζ) w + refreshCost (2 * Fintype.card J) γ h Hinv w := by
  classical
  obtain ⟨I, hI, main, -⟩ := CostRule.cost_law (J := J) (m := m) (fun _ => measureReal_nonneg) weights_sum setting.mean0 setting.batch
    setting.symm setting.pos' setting.friction
  obtain rfl := setting.unique hI
  obtain ⟨k, lim, band⟩ := main h hh (form_le_largest setting.symm (sq_nonneg h) rule.curvature)
  refine ⟨k false, fun w hw => ⟨fun start ps hs => ?_, ?_⟩⟩
  · obtain ⟨C, C0, c⟩ := lim false start (fin2 hs) w hw
    have z : Tendsto (fun K : ℕ => C / √(K : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ z)
    filter_upwards [eventually_gt_atTop 0] with K K0
    rw [Real.norm_eq_abs, ← cost_eq setting.batch start w K0]
    exact (c K K0).2
  · have b := ((band false).2.1 ((rule_iff setting.batch setting).mp ⟨rule.heat, rule.tail⟩)).1 w hw
    rw [covMatrix_finite setting.mean0, drawCost_eq, refreshCost_eq, ← mul_assoc]
    exact b

end Normal

/-! ### Part (ii) -/

section Large

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The cost `c(w)` at the mode is `N` times the number of passes in the archive. -/
theorem drawCost_data {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] {p : Measure ι} [IsProbabilityMeasure p]
    {loss : ι → E → ℝ} {m : E} {M lam ς r : ℝ} (A : Regular loss m M lam ς r) (hu : ∀ i, p.real {i} = 1 / Fintype.card ι)
    (N0 : (0 : ℝ) < Fintype.card ι) (Hinv : E →L[ℝ] E) (w : E) : drawCost Hinv (covMatrix p fun i => dataScore loss i m) w =
      Fintype.card ι * BigCostPass.passes (fun i => gradient (loss i)) m ((Fintype.card ι : ℝ) • Hinv) w := by
  have mean0 : ∑ i, p.real {i} • dataScore loss i m = 0 := by
    simp only [hu, dataScore, smul_smul, ← smul_sum, A.mode, smul_zero]
  have a : ∀ i, ⟪gradient (loss i) m, ((Fintype.card ι : ℝ) • Hinv) w⟫ = Fintype.card ι * ⟪gradient (loss i) m, Hinv w⟫ := fun i =>
    real_inner_smul_right _ _ _
  have b : ⟪w, ((Fintype.card ι : ℝ) • Hinv) w⟫ = Fintype.card ι * ⟪w, Hinv w⟫ := real_inner_smul_right _ _ _
  rw [covMatrix_finite mean0, drawCost, real_inner_comm, BatchVar.Cv_form, BigCostPass.passes, b]
  simp only [a, hu, dataScore, real_inner_smul_left, mul_pow, neg_sq, ← mul_assoc, ← mul_sum]
  rcases eq_or_ne ⟪w, Hinv w⟫ 0 with z | z
  · simp [z]
  · field_simp

/-- **Theorem 10 (ii)** (`thm:cost`). The order of the numbers is that of the paper: the constants of Theorem 8, then `δ` with the numbers `c₀`,
`C` and `T₀`, then `T` with `N₁`, and the data set comes last. -/
theorem cost_many_data [Nontrivial E] (J : Type w) [Fintype J] (hB : 2 ≤ Fintype.card J) {M lam ς r C₀ γ : ℝ} (hγ : 0 < γ) :
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ c₀ C T₀ : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < T₀ ∧ ∀ T : ℝ, 0 < T → ∃ N₁ : ℕ,
      ∀ {ι : Type u} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι], N₁ ≤ Fintype.card ι →
      -- the data and the posterior
      ∀ (loss : ι → E → ℝ) (m : E), Regular loss m M lam ς r → ∀ Hinv : E →L[ℝ] E, hessian (total loss) m * Hinv = 1 →
      -- the start, and the distribution `p` of an observation in a batch
      ∀ q₀, ‖q₀ - m‖ ≤ C₀ / √(Fintype.card ι) → ∀ (p : Measure ι) [IsProbabilityMeasure p], (∀ i, p.real {i} = 1 / Fintype.card ι) →
      -- the probability that the conclusion fails for the automatic step
      ∀ R : ℕ, (warmUpLaw J p R E).real {ω | ¬ CostNearMode J p loss m q₀ Hinv γ C δ (T₀ * Fintype.card ι) (T * Fintype.card ι)
        (automaticStep (hessian (total loss) q₀) (fun i => dataScore loss i q₀) γ ω)} ≤ exp (-(c₀ * R)) := by
  classical
  obtain ⟨β₀, c, C, C', β0, c0, C0, W⟩ := BigCostWarmAll.main.{u} (E := E) (J := J) (κ := M) (l := lam) (ς := ς) (r := r) (γ₀ := γ)
    (γ₁ := γ) (C₀ := C₀) (Λ := M * (1 + r)) hB hγ
  obtain ⟨n₃, G⟩ := start_facts.{u} (E := E) M lam ς r C₀
  intro δ δ0 _
  obtain ⟨T₀, T0, W⟩ := W δ δ0
  refine ⟨c, max C' 1, T₀, c0, lt_max_of_lt_right one_pos, T0, fun T _ => ?_⟩
  obtain ⟨n₁, -, W⟩ := W T
  refine ⟨max n₁ n₃, fun {ι} _ _ _ hN loss m A Hinv inverse q₀ hq p _ hu R => ?_⟩
  have N1 : n₁ ≤ Fintype.card ι := (le_max_left _ _).trans hN
  have N3 : n₃ ≤ Fintype.card ι := (le_max_right _ _).trans hN
  obtain ⟨N0, hq', sym, pos, up⟩ := G N3 A q₀ hq
  have N0' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast N0
  have D := A.data N0
  have hp' : ∀ b, (batchLaw J p).real {b} = CutSharp.pp (BatchVar.pr (BigDefs.unif ι)) b := fun b => by
    rw [batch_prob, uniform_weights hu]
  have K := W N1 D q₀ hq' (batchLaw J p) hp' γ le_rfl le_rfl (hessian (total loss) q₀) sym pos up R
  refine le_trans (measureReal_mono fun ω hω => ?_) K
  refine fun ⟨lo, good⟩ => hω ?_
  rw [automaticStep_data hB]
  obtain ⟨I, k, ⟨hI, -⟩, -, -, -, passes, err, conv⟩ := good _ lo le_rfl
  have inv : ∀ x, hessian (total loss) m (Hinv x) = x := fun x => congrArg (fun T : E →L[ℝ] E => T x) inverse
  -- the inverse of the Hessian is unique
  have eI : I = Hinv := by
    ext x
    have a : hessian (total loss) m (I x - Hinv x) = 0 := by
      have := hI x
      rw [smul_smul, mul_inv_cancel₀ N0'.ne', one_smul] at this
      rw [map_sub, this, inv, sub_self]
    have b := A.low (I x - Hinv x)
    rw [a, inner_zero_left] at b
    have d : ‖I x - Hinv x‖ ^ 2 ≤ 0 := by
      by_contra k; push Not at k; exact absurd b (not_le.mpr (mul_pos (mul_pos N0' A.lam_pos) k))
    exact sub_eq_zero.mp (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm d (sq_nonneg _))))
  subst eI
  have pr : IsProbabilityMeasure (runLaw J p ((Measure.dirac q₀).prod (stdGaussian E))) := by unfold runLaw; infer_instance
  -- the average of the algorithm in the archive
  have av : ∀ (η : ℝ) (K : ℕ) (o : State E × (ℕ → Draws J ι E)), averagePosition η γ (dataScore loss) K o =
      BigCost.avg (BigDefs.alg (fun i => gradient (loss i)) η γ) o K := fun η K o => by simp only [averagePosition, state_data]; rfl
  -- the random variable `Y` is the average of the reference chain of the archive, which starts at the same state
  have tail : ∀ {η : ℝ} {x : E} {V : E → ℝ} {V' : E →L[ℝ] E}, (∀ w, V w = ⟪w, V' w⟫) → BigCost.AvgErr (fun i => gradient (loss i)) m
      ((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) q₀ (batchLaw J p) η γ ((Measure.dirac q₀).prod (stdGaussian E)) x V (k false) δ T₀ T →
      AverageError J p (dataScore loss) ((Measure.dirac q₀).prod (stdGaussian E)) η γ x V' (k false) δ
        (T₀ * Fintype.card ι) (T * Fintype.card ι) := fun {η x V V'} hV ⟨near, size⟩ w hw K K1 K2 => by
    have K0 : 0 < K := by exact_mod_cast (mul_pos T0 N0').trans_le K1
    obtain ⟨-, mem, -, up⟩ := size K w K1 hw
    intro σ
    have hσ : σ = BigCost.sd J (k false w) (V w) K := by
      change √(k false w * ⟪w, V' w⟫ / (K * (2 * Fintype.card J))) = _
      rw [BigCost.sd, hV, mul_comm (K : ℝ)]
    rw [hσ]
    refine ⟨fun o => ⟪w, BigCost.avg (BigDefs.ref (J := J) (fun i => gradient (loss i)) ((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m)
      m q₀ η γ) o K - m⟫ + ⟪w, x⟫, mem.add (memLp_const _), ?_, le_of_close near fun o ho => ⟨K, w, K0, K2, hw, ?_⟩⟩
    · simp only [add_sub_cancel_right]; exact up
    · have a : δ * BigCost.sd J (k false w) (V w) K < |⟪w, averagePosition η γ (dataScore loss) K o⟫ -
          (⟪w, BigCost.avg (BigDefs.ref (J := J) (fun i => gradient (loss i)) ((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m)
            m q₀ η γ) o K - m⟫ + ⟪w, x⟫)| := not_le.mp fun l => ho l
      rw [av] at a
      refine a.le.trans (le_of_eq (congrArg _ ?_))
      have e : ⟪w, BigCost.avg (BigDefs.alg (fun i => gradient (loss i)) η γ) o K - x⟫ =
        ⟪w, BigCost.avg (BigDefs.alg (fun i => gradient (loss i)) η γ) o K⟫ - ⟪w, x⟫ := inner_sub_right _ _ _
      rw [e]; ring
  refine ⟨k false, fun w hw => ?_, tail (fun _ => rfl) err, fun cv => tail (fun w => ?_) (conv _ (total_gradient A) cv)⟩
  · have hK : ∀ x, ((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) (((Fintype.card ι : ℝ) • I) x) = x := fun x => by
      change (Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m ((Fintype.card ι : ℝ) • I x) = x
      rw [map_smul, inv, smul_smul, inv_mul_cancel₀ N0'.ne', one_smul]
    obtain ⟨a, b⟩ := passes _ hK false w hw
    rw [drawCost_data A hu N0']
    have s : √(Fintype.card ι : ℝ) * √(Fintype.card ι : ℝ) = Fintype.card ι := mul_self_sqrt N0'.le
    have s0 : 0 < √(Fintype.card ι : ℝ) := sqrt_pos.mpr N0'
    have e : C' / √(Fintype.card ι : ℝ) * Fintype.card ι = C' * √(Fintype.card ι : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff s0.ne', mul_assoc, s]
    have m1 : C' * √(Fintype.card ι : ℝ) ≤ max C' 1 * √(Fintype.card ι : ℝ) := mul_le_mul_of_nonneg_right (le_max_left _ _) s0.le
    rw [le_div_iff₀ N0', sub_mul, e] at a
    rw [div_le_iff₀ N0', add_mul, e] at b
    constructor <;> linarith
  · obtain ⟨pr, m2⟩ := posterior_moments A N0 cv
    exact (covMatrix_form m2 w).symm

end Large

end RTS.Paper.Thermostat
