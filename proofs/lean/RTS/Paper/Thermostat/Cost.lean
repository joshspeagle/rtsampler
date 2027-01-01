import RTS.Paper.Thermostat.CostAnyErrors
import RTS.Paper.Thermostat.ManyData
import RTS.Paper.Thermostat.Price
import RTS.Paper.Thermostat.StepRule
import RTS.LargeData.CostLargeData.CostWarmUpAllParts

/-!
# Gradient cost of the directional thermostat (`thm:cost`, Theorem 10)

The paper (writing `γ_r` for refresh friction, `x_⋆` for the mode/mean, `n` for run length, and `M₀, M_max` for the dimensionless horizon
bounds, called `γ`, `m`, `K`, and `T₀, T` in the Lean definitions below):

> **Theorem 10 (Gradient cost of the directional thermostat).** Let `x̄_n` be the average of the first `n` positions of Algorithm 1, and
> define the refresh cost
>
> `c_{γ_r}(w) = (4B/h²) tanh (γ_r h/2) |H⁻¹ w|² / (wᵀ H⁻¹ w)`.
>
> (i) Under the setting and either step-size rule (24) or (26) of Theorem 6, every `w ≠ 0` admits `cost(w)` satisfying
>
> `c(w) + 0.707 c_{γ_r}(w) ≤ cost(w) ≤ 1.361 c(w) + c_{γ_r}(w)`
>
> such that `n B E[(w · (x̄_n - x_⋆))²] / (wᵀ H⁻¹ w) = cost(w) + O(1/n)` from every start with finite second moments.
>
> (ii) Under the large-sample setting of Theorem 8 with the automatic step size `h` and `c(w)` at `x_⋆`, there exist `c₀, C > 0`, for every
> `δ > 0` a number `M₀ > 0`, and for every `M_max` a threshold `N₁`, all depending on the data only through the constants of Theorem 8, such
> that for `N ≥ N₁`, outside a warm-up event of probability at most `e^{-c₀ R}`, every `w ≠ 0` admits `cost(w)` satisfying
>
> `c(w) - C √N ≤ cost(w) ≤ 1.361 c(w) + C √N`.
>
> Set `σ_n(w)² = cost(w) wᵀ H⁻¹ w / (nB)`. There are random vectors `Y_n` with two properties. With probability at least `1 - δ`, `|w ·
> x̄_n - w · Y_n| ≤ δ σ_n(w)` for all `1 ≤ n ≤ M_max N` and all `w ≠ 0` simultaneously. For all `n ≥ M₀ N` and `w ≠ 0`, the MSE of `w ·
> Y_n` for `w · x_⋆` lies between `(1 - δ) σ_n(w)²` and `(1 + δ) σ_n(w)²`. If `L` is convex, both hold with the posterior mean and
> covariance in place of `x_⋆` and `H⁻¹`.

The number `c(w) = wᵀ H⁻¹ Σ₁ H⁻¹ w / wᵀ H⁻¹ w` is equation (31), `eq:price`. In Lean it is `drawCost`, from the file `Price.lean`. In part
(ii) `Σ₁` is the covariance matrix `Σ₁(m)` at the mode.

**Where to look.** `averagePosition` is `x̄_K`, and `refreshCost` is `c_γ(w)`. The two parts of the theorem are `cost_normal` and
`cost_many_data`. The conclusion of part (ii) for one step size is `CostNearMode`, and its statement on the average is `AverageError`.

**Notation.** `B` is `2 * Fintype.card J`. The matrix `Hinv` is `H⁻¹`, and `covMatrix p ζ` is `Σ₁`, the covariance matrix of the error of
one estimate of the score, if the observation has the distribution `p`.

**Differences from the paper.**
* `x̄_K` is the average of the positions after the steps `1, …, K`, so the start is not included.
* In part (i) the conditions are (26), which is `JointRule` in the file `StepRule.lean`. The conditions (24) imply them.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

universe u v w

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The cost of the refresh** (32), `c_γ(w) = (4B/h²) tanh (γh/2) |H⁻¹ w|² / (wᵀ H⁻¹ w)`. -/
noncomputable def refreshCost (B γ h : ℝ) (Hinv : E →L[ℝ] E) (w : E) : ℝ := 4 * B / h ^ 2 * tanh (γ * h / 2) * (‖Hinv w‖ ^ 2 / ⟪w, Hinv w⟫)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {J ι : Type*} [Fintype J]

/-- **The average `x̄_K`** of the positions after the steps `1, …, K`. -/
noncomputable def averagePosition (h γ : ℝ) (g : ι → E → E) (K : ℕ) (ω : State E × (ℕ → Draws J ι E)) : E :=
  (K : ℝ)⁻¹ • ∑ k ∈ range K, (state h γ g (k + 1) ω).1

variable (J) [MeasurableSpace ι]

/-- **The error of the average.** Let `σ_K(w)² = cost(w) wᵀ V w / (K B)`. There are random vectors `Y 1, Y 2, …`, functions of the same random
numbers as the run, with two properties. Outside of one event with a probability of at most `δ`, the distance of `w · x̄_K` and `w · Y K` is
at most `δ σ_K(w)` for all `K` between `1` and `k₁` and all directions `w` at the same time. For every `K ≥ k₀` and every direction `w` the
mean squared error of `w · Y K` as an estimate of `w · x` is between `(1 - δ) σ_K(w)²` and `(1 + δ) σ_K(w)²`. -/
def AverageError (p : Measure ι) [IsProbabilityMeasure p] (g : ι → E → E) (start : Measure (State E)) (h γ : ℝ) (x : E) (V : E →L[ℝ] E)
    (cost : E → ℝ) (δ k₀ k₁ : ℝ) : Prop :=
  let σ (K : ℕ) (w : E) := √(cost w * ⟪w, V w⟫ / (K * (2 * Fintype.card J)))
  ∃ Y : ℕ → State E × (ℕ → Draws J ι E) → E,
    (runLaw J p start).real {ω | ¬ ∀ K : ℕ, 1 ≤ K → K ≤ k₁ → ∀ w, w ≠ 0 → |⟪w, averagePosition h γ g K ω⟫ - ⟪w, Y K ω⟫| ≤ δ * σ K w} ≤ δ ∧
    ∀ K : ℕ, k₀ ≤ K → ∀ w, w ≠ 0 → MemLp (fun ω => ⟪w, Y K ω⟫) 2 (runLaw J p start) ∧
      (1 - δ) * σ K w ^ 2 ≤ ∫ ω, (⟪w, Y K ω⟫ - ⟪w, x⟫) ^ 2 ∂runLaw J p start ∧
      ∫ ω, (⟪w, Y K ω⟫ - ⟪w, x⟫) ^ 2 ∂runLaw J p start ≤ (1 + δ) * σ K w ^ 2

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

end Bridge

/-! ### Part (i) -/

section Normal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J ι : Type*} [Fintype J] [MeasurableSpace ι] {p : Measure ι} [IsProbabilityMeasure p] {H Hinv : E →L[ℝ] E} {ζ : ι → E} {γ h : ℝ}

/-- The factors of the cost for the numbers `0.636` and `0.413` of the step rule. -/
theorem cost_factors {z g : ℝ} (q : 19 / 16 * z + g ≤ 0.636) : RevTCost.fac z g 0.413 ≤ 1.361 ∧ 0.707 ≤ WarmBounds.uu z g ^ 2 := by
  have u : 0.841 ≤ WarmBounds.uu z g := by unfold WarmBounds.uu; linarith
  have u0 : 0 < WarmBounds.uu z g := by linarith
  constructor
  · have a : 0.2645 / WarmBounds.uu z g ≤ 0.2645 / 0.841 := by gcongr
    have b : WarmBounds.up z g 0.413 ≤ 1.146 := by
      refine max_le ?_ ?_
      · refine inv_le_of_inv_le₀ (by norm_num) ?_
        norm_num at a ⊢; linarith
      · have : 0.413 / (4 * WarmBounds.uu z g ^ 2) ≤ 0.413 / (4 * 0.841 ^ 2) := by gcongr
        norm_num at this ⊢; linarith
    rw [RevTCost.fac_eq]
    have d : WarmBounds.up z g 0.413 / WarmBounds.uu z g ≤ 1.146 / 0.841 := by gcongr
    norm_num at d ⊢; linarith
  · calc (0.707 : ℝ) ≤ 0.841 ^ 2 := by norm_num
      _ ≤ _ := by gcongr

/-- **Theorem 10 (i)** (`thm:cost`), for errors with any law with mean zero and finite second moments. The mean square of `w · (x̄_K - m)`
is an integral over all random numbers of the run. From every start with finite second moments the scaled mean square differs from
`cost w` by at most a multiple of `1 / K`. -/
theorem cost_normal (setting : Setting J p H Hinv ζ γ) (mζ : Measurable ζ) (finite : MemLp ζ 2 p) (m : E) (hh : 0 < h)
    (rule : JointRule J p H ζ γ h) : ∃ cost : E → ℝ, ∀ w, w ≠ 0 →
      (∀ start : Measure (State E), IsProbabilityMeasure start → MemLp id 2 start → ∃ C : ℝ, ∀ K : ℕ, 1 ≤ K →
        |K * (2 * Fintype.card J) * (∫ ω, ⟪w, averagePosition h γ (normalScore H m ζ) K ω - m⟫ ^ 2 ∂runLaw J p start) / ⟪w, Hinv w⟫ - cost w| ≤
          C / K) ∧
      -- `c(w) + 0.707 c_γ(w) ≤ cost(w) ≤ 1.361 c(w) + c_γ(w)`
      drawCost Hinv (covMatrix p ζ) w + 0.707 * refreshCost (2 * Fintype.card J) γ h Hinv w ≤ cost w ∧
      cost w ≤ 1.361 * drawCost Hinv (covMatrix p ζ) w + refreshCost (2 * Fintype.card J) γ h Hinv w := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨0, fun w hw => absurd (Subsingleton.elim w 0) hw⟩
  have J0 : (0 : ℝ) < 2 * Fintype.card J := by
    have : (0 : ℝ) < Fintype.card J := by exact_mod_cast (show 0 < Fintype.card J by have := setting.batch; omega)
    linarith
  -- the largest eigenvalue of `H` is positive
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have l0 : 0 < largestEigenvalue H := by
    have a := (setting.pos' u hu).trans_le (CutSharp.lmax_le setting.symm u)
    exact pos_of_mul_pos_left a (sq_nonneg _)
  have T := halfLaw (J := J) mζ finite setting.mean_zero setting.batch h
  have sym := fun β : J → ι => halfCov_sym h fun j => ζ (β j)
  obtain ⟨f1, f2⟩ := cost_factors rule.joint
  obtain ⟨I, hI, cost, lim, band⟩ := T.cost (m := m) (C := covMatrix p ζ) (l := fun β => excess h fun j => ζ (β j)) setting.symm setting.pos'
    hh setting.friction (integral_nonneg fun b => meanEigenvalue_nonneg h ζ b) (mul_pos (pow_pos hh 2) l0) (by linarith [rule.joint])
    (fun x => form_le_largest setting.symm (sq_nonneg h) le_rfl x) (fun e => mean_le_meanEigenvalue finite h e)
    (((largestEigenvalue_integrable T.iR sym T.nn).sub (integrable_const (3 / 2))).pos_part) (fun β => le_max_right _ _)
    (fun β x => (CutSharp.lmax_le (sym β) x).trans (mul_le_mul_of_nonneg_right
      (by have := le_max_left (largestEigenvalue (halfCov h fun j => ζ (β j)) - 3 / 2) 0
          change largestEigenvalue _ ≤ 3 / 2 + max _ _; linarith) (sq_nonneg _)))
    (by have := rule.tail; rwa [excess_first] at this) f1 f2 J0 (fun e => by
      rw [real_inner_comm, covMatrix_form finite, variance_of_integral_eq_zero (memLp_form finite e).aemeasurable (by
        rw [integral_inner (finite.integrable one_le_two), setting.mean_zero, inner_zero_right])]
      exact batch_second finite setting.mean_zero setting.batch e)
  obtain rfl := setting.unique hI
  refine ⟨cost, fun w hw => ⟨fun start ps hs => ?_, ?_⟩⟩
  · obtain ⟨C, -, c⟩ := lim start (fin2 hs) w hw
    refine ⟨C, fun K K0 => (le_of_eq ?_).trans (c K K0)⟩
    have mS := normalStep_measurable (J := J) (H := H) (m := m) mζ finite setting.mean_zero setting.batch h γ
    have mst : ∀ k, Measurable (state (J := J) h γ (normalScore H m ζ) k) := fun k => path_measurable mS k
    have mp : Measurable fun ω => (state (J := J) h γ (normalScore H m ζ) K ω,
        ∑ j ∈ range K, ((state (J := J) h γ (normalScore H m ζ) (j + 1) ω).1 - m)) :=
      (mst K).prodMk (Finset.measurable_fun_sum _ fun j _ => (mst (j + 1)).fst.sub_const m)
    rw [← sum_gen mζ finite setting.mean_zero setting.batch start K, integral_map mp.aemeasurable (by fun_prop)]
    congr 5
    funext ω
    have K1 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
    have := inner_average h γ (normalScore H m ζ) K0 ω w m
    rw [← inner_sum] at this
    beta_reduce
    rw [real_inner_smul_right, this, inv_mul_cancel_left₀ K1]
  · have b := band.1 w hw
    rw [drawCost_eq, refreshCost_eq, ← mul_assoc]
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

/-- **Theorem 10 (ii)** (`thm:cost`). The order of the numbers is that of the paper: the constants of Theorem 8 with `c₀` and `C`, then `δ`
with `T₀`, then `T` with `N₁`, and the data set comes last. -/
theorem cost_many_data [Nontrivial E] (J : Type w) [Fintype J] (hB : 2 ≤ Fintype.card J) {M lam ς r C₀ γ : ℝ} (hγ : 0 < γ) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ δ : ℝ, 0 < δ → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₁ : ℕ,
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
  refine ⟨c, max C' 1, c0, lt_max_of_lt_right one_pos, fun δ δ0 => ?_⟩
  obtain ⟨T₀, T0, W⟩ := W δ δ0
  refine ⟨T₀, T0, fun T => ?_⟩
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
  have eI : I = Hinv := BigCostRef.inv_unique (BigWinNoise.pos_N D N0') (fun x => by
    rw [smul_smul, mul_inv_cancel₀ N0'.ne', one_smul, inv]) hI
  subst eI
  have pr : IsProbabilityMeasure (runLaw J p ((Measure.dirac q₀).prod (stdGaussian E))) := by unfold runLaw; infer_instance
  -- the average of the algorithm in the archive
  have av : ∀ (η : ℝ) (K : ℕ) (o : State E × (ℕ → Draws J ι E)), averagePosition η γ (dataScore loss) K o =
      BigCost.avg (BigDefs.alg (fun i => gradient (loss i)) η γ) o K := fun η K o => by simp only [averagePosition, state_data]; rfl
  -- the random vector `Y K` is the average of the reference chain of the archive, which starts at the same state
  have tail : ∀ {η : ℝ} {x : E} {V : E → ℝ} {V' : E →L[ℝ] E}, (∀ w, V w = ⟪w, V' w⟫) → BigCost.AvgErr (fun i => gradient (loss i)) m
      ((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m) q₀ (batchLaw J p) η γ ((Measure.dirac q₀).prod (stdGaussian E)) x V (k false) δ T₀ T →
      AverageError J p (dataScore loss) ((Measure.dirac q₀).prod (stdGaussian E)) η γ x V' (k false) δ
        (T₀ * Fintype.card ι) (T * Fintype.card ι) := fun {η x V V'} hV ⟨near, size⟩ => by
    have hσ : ∀ (K : ℕ) w, √(k false w * ⟪w, V' w⟫ / (K * (2 * Fintype.card J))) = BigCost.sd J (k false w) (V w) K := fun K w => by
      rw [BigCost.sd, hV, mul_comm (K : ℝ)]
    refine ⟨fun K o => BigCost.avg (BigDefs.ref (J := J) (fun i => gradient (loss i)) ((Fintype.card ι : ℝ)⁻¹ • hessian (total loss) m)
      m q₀ η γ) o K - m + x, le_trans (measureReal_mono fun o ho => ?_) near, fun K K1 w hw => ?_⟩
    · simp only [Set.mem_setOf_eq, not_forall, not_le, hσ, av] at ho
      obtain ⟨K, K0, K2, w, hw, a⟩ := ho
      refine ⟨K, w, K0, K2, hw, a.le.trans (le_of_eq (congrArg _ ?_))⟩
      simp only [inner_add_right, inner_sub_right]; ring
    · obtain ⟨-, mem, lo, up⟩ := size K w K1 hw
      simp only [hσ, inner_add_right, add_sub_cancel_right]
      exact ⟨mem.add (memLp_const _), lo, up⟩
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
