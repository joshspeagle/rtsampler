import RTS.LargeData.CostLargeData.CostReferenceUniform
import RTS.LargeData.ReferencePath.AlgorithmLargeData

/-!
# Averages along a run (paper: `cor:ld-cost`)

The statements about the cost of an average use the average of the positions after the steps `1, …, K` as a function of the random numbers of the run. The algorithm and the reference chain use the same random numbers.

* `avg`, `sd`: the average, and the standard deviation that a cost predicts for it.
* `IsCost`: the number of `thm:cost-law` for the reference chain. `noise` and `fresh` are the parts of the noise and of the refresh in its bounds.
* `Bounds`, `Size`, `Conv`: the bounds of the cost, its size, and the cost of the average of finitely many positions.
* `cost_avg`: the cost of the first `K` positions of `CostHalves` is `2 |J| K` times the mean square error of the average over the variance of the target.
* `avg_lt`: two averages are as close as the positions.
* `relax_of_rule`: the step rule implies the rule with both right sides multiplied by `4/3`.
* `ratio`: the part of the refresh is small relative to the cost of the noise.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigCost

open BigDefs BatchVar HalvesRule
open CutSharp (pp)
open GrowRuns (run)
open CostHalves (Limit Within lam)
open CostLaw (unit)

section defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {B : Type*}

/-- **The average of the positions after the steps `1, …, K`** of the run with the step `F` and the random numbers `o`. -/
noncomputable def avg (F : E × E → B × E → E × E) (o : (E × E) × (ℕ → B × E)) (K : ℕ) : E := (K : ℝ)⁻¹ • ∑ j ∈ range K, (run F o.1 o.2 (j + 1)).1

/-- **The standard deviation of the average of `K` positions that the cost `c` predicts**, if `v` is the variance of the target: `c` datum-gradients buy one effective sample, and `K` steps
use `2 |J| K` of them. -/
noncomputable def sd (J : Type*) [Fintype J] (c v : ℝ) (K : ℕ) : ℝ := √(c * v / (2 * Fintype.card J * K))

theorem inner_avg (F : E × E → B × E → E × E) (o : (E × E) × (ℕ → B × E)) (w m : E) {K : ℕ} (K0 : 0 < K) :
    ⟪w, avg F o K - m⟫ = (K : ℝ)⁻¹ * ∑ j ∈ range K, ⟪w, (run F o.1 o.2 (j + 1)).1 - m⟫ := by
  have K1 : (K : ℝ) ≠ 0 := by exact_mod_cast K0.ne'
  simp only [avg, inner_sub_right, sum_sub_distrib, inner_smul_right, inner_sum, sum_const, card_range, nsmul_eq_mul]
  field_simp

/-- Two averages are as close as the positions. -/
theorem avg_lt (F G : E × E → B × E → E × E) (o : (E × E) × (ℕ → B × E)) {s ε : ℝ} (s0 : 0 ≤ s) {K : ℕ} (K0 : 0 < K)
    (a : ∀ k : ℕ, k ≤ K → s * ‖(run F o.1 o.2 k).1 - (run G o.1 o.2 k).1‖ < ε) : s * ‖avg F o K - avg G o K‖ < ε := by
  have K1 : (0 : ℝ) < K := by exact_mod_cast K0
  have b := sum_lt_sum_of_nonempty (nonempty_range_iff.mpr K0.ne') fun j hj => a (j + 1) (mem_range.mp hj)
  rw [sum_const, card_range, nsmul_eq_mul, ← mul_sum] at b
  have d := norm_sum_le (range K) fun j => (run F o.1 o.2 (j + 1)).1 - (run G o.1 o.2 (j + 1)).1
  have f := mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_left d s0).trans_lt b) (inv_pos.mpr K1)
  rw [inv_mul_cancel_left₀ K1.ne'] at f
  have e : avg F o K - avg G o K = (K : ℝ)⁻¹ • ∑ j ∈ range K, ((run F o.1 o.2 (j + 1)).1 - (run G o.1 o.2 (j + 1)).1) := by
    rw [avg, avg, ← smul_sub, sum_sub_distrib]
  rw [e, norm_smul, norm_inv, norm_natCast]
  linarith

theorem sd_sq {J : Type*} [Fintype J] {c v : ℝ} (c0 : 0 ≤ c) (v0 : 0 ≤ v) (K : ℕ) : sd J c v K ^ 2 = c * v / (2 * Fintype.card J * K) := sq_sqrt (by positivity)

theorem sd_pos {J : Type*} [Fintype J] (J0 : 0 < Fintype.card J) {c v : ℝ} (c0 : 0 < c) (v0 : 0 < v) {K : ℕ} (K0 : 0 < K) : 0 < sd J c v K := sqrt_pos.mpr (by positivity)

/-- The part of the refresh is bounded and the cost of the noise is of the order `N`, so the cost is at most a factor `f + C / N` above the cost of the noise. -/
theorem ratio [FiniteDimensional ℝ E] {C' H I : E →L[ℝ] E} {l f l₀ C N : ℝ} {κ : E → ℝ} (W : Within C' H I l f l₀ κ) (N0 : 0 < N) (C0 : 0 ≤ C) {w : E} (hw : w ≠ 0)
    (a : N ≤ C * unit I C' w) (b : l * unit I (ContinuousLinearMap.id ℝ E) w ≤ C) : κ w ≤ (f + C ^ 2 / N) * unit I C' w := by
  refine ((W.1 w hw).2).trans ?_
  have : C ≤ C ^ 2 / N * unit I C' w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ N0]
    calc C * N ≤ C * (C * unit I C' w) := by gcongr
      _ = _ := by ring
  linarith

end defs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι]

/-- The step rule implies the rule with both right sides multiplied by `4/3`. -/
theorem relax_of_rule {w : ι → ℝ} {ξ : ι → E} {h γ : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (R : Rule J w ξ γ h) : WarmRule.Relax (pr w) (both (J := J) ξ) (top ξ) (1 / 4) γ h := by
  obtain ⟨a, b⟩ := R
  refine ⟨a.trans (by norm_num), ?_⟩
  have t := (KickStep.tanh_le (x := γ * h / 2) (by positivity)).1
  have b' : ∑ β, pr w β * WarmRule.ex h (top ξ β) ≤ 0.41 * tanh (γ * h / 2) := b
  refine b'.trans ?_
  rw [le_div_iff₀ (by norm_num)]
  linarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))]
variable {g : ι → E → E} {m q₀ : E} {H I : E →L[ℝ] E} {h γ : ℝ}

/-- **The cost of the average of the first `K` positions of the reference chain** is `2 |J| K` times the mean square of the error of the average along `w`, divided by the variance of the target along `w`. -/
theorem cost_avg (hN : 2 ≤ Fintype.card J) {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pp (pr (unif ι)) b) (μ : Measure (E × E)) [IsProbabilityMeasure μ] (w : E) {K : ℕ}
    (K0 : 0 < K) : CostHalves.cost false J (unif ι) (fun i => err g i q₀) (3 / 2) ((Fintype.card ι : ℝ) • H) I m h γ (μ.prod (dirac 0)) w K =
      2 * Fintype.card J * K * (∫ o, ⟪w, avg (ref (J := J) g H m q₀ h γ) o K - m⟫ ^ 2 ∂paths μ ν) / ⟪w, I w⟫ := by
  have K1 : (K : ℝ) ≠ 0 := by exact_mod_cast K0.ne'
  have e : ∫ o, ⟪w, avg (ref (J := J) g H m q₀ h γ) o K - m⟫ ^ 2 ∂paths μ ν =
      ((K : ℝ)⁻¹) ^ 2 * ∫ o, (∑ j ∈ range K, ⟪w, (run (ref (J := J) g H m q₀ h γ) o.1 o.2 (j + 1)).1 - m⟫) ^ 2 ∂paths μ ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun o => ?_)
    change ⟪w, avg (ref (J := J) g H m q₀ h γ) o K - m⟫ ^ 2 = _
    rw [inner_avg _ _ _ _ K0, mul_pow]
  rw [BigCostLaw.cost_path hN hν μ w K0, e]
  change 2 * (Fintype.card J : ℝ) * ((∫ o, (∑ j ∈ range K, ⟪w, (run (ref (J := J) g H m q₀ h γ) o.1 o.2 (j + 1)).1 - m⟫) ^ 2 ∂paths μ ν) / K) / ⟪w, I w⟫ = _
  field_simp

section statements

variable (J) (g : ι → E → E) (m : E) (H : E →L[ℝ] E) (q₀ : E) (h γ : ℝ) (I : E →L[ℝ] E)

/-- **The number of `thm:cost-law` for the reference chain.** `I = (N H)⁻¹` is the covariance of its Gaussian target, and `c` is the limit of the cost of the average of `K` positions. (`CostHalves.Limit.unique` says that there is only
one limit.) The value `c false` belongs to the positions that the algorithm records, and `c true` to the midpoints. -/
def IsCost (c : Bool → E → ℝ) : Prop :=
  (∀ x, ((Fintype.card ι : ℝ) • H) (I x) = x) ∧ Limit J (unif ι) (fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) I m h γ c

/-- **The cost of the noise of single data along `w`**, the number `c_{Σ₁}(w)` of `thm:cost-law` for the covariance `Σ₁` of the errors of the scores of single data at `q₀`. -/
noncomputable abbrev noise (w : E) : ℝ := unit I (Cv (unif ι) fun i => err g i q₀) w

/-- **The part of the refresh** in the bounds of the cost law. -/
noncomputable abbrev fresh (w : E) : ℝ := lam J h γ * unit I (ContinuousLinearMap.id ℝ E) w

/-- **The bounds of the cost law** with the factor `f` of the noise and the share `l₀` of the refresh in the lower bound. The part of the refresh is of order one, so the cost is at most `f + C / N` times the cost of the noise. -/
def Bounds (f l₀ C : ℝ) (c : Bool → E → ℝ) : Prop :=
  ∀ mid, Within (Cv (unif ι) fun i => err g i q₀) ((Fintype.card ι : ℝ) • H) I (lam J h γ) f l₀ (c mid) ∧ ∀ w, w ≠ 0 → c mid w ≤ (f + C / Fintype.card ι) * noise g q₀ I w

/-- **The size of the cost.** The cost of the noise is of the order `N`, and the part of the refresh is bounded. -/
def Size (C : ℝ) : Prop :=
  ∀ w, w ≠ 0 → Fintype.card ι ≤ C * noise g q₀ I w ∧ noise g q₀ I w ≤ C * Fintype.card ι ∧ 0 ≤ fresh J h γ I w ∧ fresh J h γ I w ≤ C

variable {J}

/-- **The cost of the average of the first `K` positions** of the reference chain from the start `μ`. It differs from `c` by at most the factor `C N / K`. -/
def Conv (ν : Measure ((J → ι) × (J → ι))) [IsProbabilityMeasure ν] (μ : Measure (E × E)) (C : ℝ) (c : E → ℝ) : Prop :=
  ∀ w, w ≠ 0 → (∀ K : ℕ, MemLp (fun o => ⟪w, avg (ref (J := J) g H m q₀ h γ) o K - m⟫) 2 (paths μ ν)) ∧ ∀ K : ℕ, 0 < K →
    |2 * Fintype.card J * K * (∫ o, ⟪w, avg (ref (J := J) g H m q₀ h γ) o K - m⟫ ^ 2 ∂paths μ ν) / ⟪w, I w⟫ - c w| ≤ C * (Fintype.card ι / K) * c w

end statements

end RTS.BigCost
