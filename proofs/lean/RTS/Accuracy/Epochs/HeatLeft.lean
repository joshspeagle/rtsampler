import RTS.Accuracy.Epochs.HeatStationary
import RTS.Accuracy.Epochs.HeatShuffled
import RTS.Accuracy.Epochs.IndependentBatchesCase

/-!
# Heat of shuffled epochs, part 7: how much heat is left (paper: `prop:epoch-heat`)

The plain chain for the target `N(0, I)` runs with the mean errors of batches of `B` out of `N` data points, and nothing corrects for their
noise. Its variance along `u` settles at three different values.

* `free_limit`, exact gradient: `‖u‖² (1 - h²/4)`.
* `drawn_limit`, batches of independent draws: this value plus the heat `H = (σ₁²/B) ∑ R(l)²`.
* `shuffled_window`, `shuffled_average`: with a new uniformly random order of the data in every epoch the variance, averaged over the `m = N/B`
  steps of an epoch, settles at the first value plus `share · H`, where `share = (N - B)/(N - 1) (1 - A)` and `A` is the mean of the
  autocorrelation `r(|i - j|)` over pairs of different steps of an epoch. `shuffled_stationary` is the same for a stationary law.

`epoch_heat` puts these together, with the existence and uniqueness of the stationary law of the epochs (`stationary_law`). All limits hold from
every start with second moments and for all step sizes `h < 2`, for which the chain without noise is stable (`stable_iff`).
`epoch_heat_example` gives two data points for which all hypotheses hold and the heat is not zero.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.EpoHeat

open ChainStep StepSplitting EpoWord EpoLaw EpoRec EpoData EpoShuffle BatchVar BatchNoReplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Type*} [Fintype D]

/-- `H = (σ₁²/B) ∑ R(l)²`: the heat of batches of `B` independent draws. -/
noncomputable def heat (γ h : ℝ) (B : ℕ) (ξ : D → E) (u : E) : ℝ := var1 ξ u / B * ∑' l, resp γ h l ^ 2

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u : E} {μ : Measure (E × E)} [IsProbabilityMeasure μ] {γ h : ℝ}

/-! ### Independent batches -/

section independent

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {a : β → E} {ν : Measure β} [IsProbabilityMeasure ν]

/-- Epochs of one step are steps of the mini-batch chain. -/
theorem epo_one : epo a γ (fun b => ν.real {b}) (fun b (_ : Fin 1) => b) h =
    Pk (fun x : E => -x) (fun b _ => a b) ν (fun _ _ _ => 1) γ h := by
  have e : (fun b : β => List.ofFn fun _ : Fin 1 => b) = fun b => [b] := funext fun b => by simp
  rw [epo, e]
  exact EpoOne.epoch_one (Kh := fun _ _ _ => 1) (GrowKernel.kF_meas (msr a))

/-- **Independent errors of any law on a finite set**: the variance along `u` converges to `‖u‖² (1 - h²/4) + E (u.n)² ∑ R(l)²`. -/
theorem errors_limit (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2) (z : ∑ b, ν.real {b} * ⟪u, a b⟫ = 0) (S : Sec u μ) :
    Tendsto (fun t => Var[fun z : E × E => ⟪u, z.1⟫; (fun μ => Pk (fun x : E => -x) (fun b _ => a b) ν (fun _ _ _ => 1) γ h ∘ₘ μ)^[t] μ])
      atTop (𝓝 (‖u‖ ^ 2 * (1 - h ^ 2 / 4) + (∑ b, ν.real {b} * ⟪u, a b⟫ ^ 2) * ∑' l, resp γ h l ^ 2)) := by
  have hp : Wt fun b => ν.real {b} := EpoOne.wt_real
  have H : Errs (fun b => ν.real {b}) (fun b (_ : Fin 1) => b) a u (∑ b, ν.real {b} * ⟪u, a b⟫ ^ 2) 0 :=
    ⟨fun _ => z, fun _ => rfl, fun i j hij => (hij (Subsingleton.elim i j)).elim⟩
  have l := window_limit hγ h0 ((stable_iff hγ h0).mpr h2) hp H S one_pos
  have e : ∀ t, lawAt a γ (fun b => ν.real {b}) (fun b (_ : Fin 1) => b) h μ t =
      (fun μ => Pk (fun x : E => -x) (fun b _ => a b) ν (fun _ _ _ => 1) γ h ∘ₘ μ)^[t] μ := fun t => by
    rw [lawAt, Nat.mod_one, Nat.div_one, stg_zero hp, epo_one]
  simp only [e, Nat.cast_one, inv_one, one_mul, range_one, sum_singleton, add_zero, total, mul_zero, zero_div, zero_mul, sub_zero] at l
  exact l

/-- **Exact gradient**: the variance along `u` converges to `‖u‖² (1 - h²/4)`. -/
theorem free_limit (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2) (S : Sec u μ) :
    Tendsto (fun t => Var[fun z : E × E => ⟪u, z.1⟫; (fun μ => Pk (fun x : E => -x) (fun _ _ => 0) ν (fun _ _ _ => 1) γ h ∘ₘ μ)^[t] μ])
      atTop (𝓝 (‖u‖ ^ 2 * (1 - h ^ 2 / 4))) := by
  simpa using errors_limit (a := fun _ : β => (0 : E)) (ν := ν) hγ h0 h2 (by simp) S

end independent

/-! ### Batches from data -/

variable [DecidableEq D] {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K] [MeasurableSpace (K → D)] [MeasurableSingletonClass (K → D)]
  {m : ℕ} {ξ : D → E}

/-- **Batches of independent draws** heat by `H`. -/
theorem drawn_limit [Nonempty D] {ν : Measure (K → D)} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pr (un D) b) (hγ : 0 < γ) (h0 : 0 < h)
    (h2 : h < 2) (z : ∑ d, ξ d = 0) (S : Sec u μ) :
    Tendsto (fun t => Var[fun z : E × E => ⟪u, z.1⟫;
        (fun μ => Pk (fun x : E => -x) (fun b _ => av ξ b) ν (fun _ _ _ => 1) γ h ∘ₘ μ)^[t] μ])
      atTop (𝓝 (‖u‖ ^ 2 * (1 - h ^ 2 / 4) + heat γ h (Fintype.card K) ξ u)) := by
  have H := drawn_errs hν z u
  have l := errors_limit (a := av ξ) (ν := ν) hγ h0 h2 (H.mean 0) S
  rwa [H.var 0] at l

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DecidableEq D] [DecidableEq K] [MeasurableSpace (K → D)]
  [MeasurableSingletonClass (K → D)] in
/-- The limit for shuffled data in terms of the heat of independent batches. -/
theorem total_shuffled (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2) (hm : 2 ≤ m) (hD : Fintype.card D = m * Fintype.card K) :
    total γ h (‖u‖ ^ 2) (var1 ξ u / Fintype.card K * ((Fintype.card D - Fintype.card K) / (Fintype.card D - 1)))
      (var1 ξ u / (Fintype.card D - 1)) m =
      ‖u‖ ^ 2 * (1 - h ^ 2 / 4) + share γ h m (Fintype.card K) * heat γ h (Fintype.card K) ξ u := by
  have b0 : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have b1 : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hD' : (Fintype.card D : ℝ) = m * Fintype.card K := by exact_mod_cast hD
  have n1 : (m : ℝ) * Fintype.card K - 1 ≠ 0 := by nlinarith
  have e : var1 ξ u / Fintype.card K * ((Fintype.card D - Fintype.card K) / (Fintype.card D - 1)) =
      ((m : ℝ) - 1) * (var1 ξ u / (Fintype.card D - 1)) := by rw [hD']; field_simp
  rw [e, total, gains_eq ((stable_iff hγ h0).mpr h2) h0 hm, share, heat, hD']
  field_simp

section shuffled

variable (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2) (hm : 2 ≤ m) (hD : Fintype.card D = m * Fintype.card K) (z : ∑ d, ξ d = 0) (S : Sec u μ)
include hγ h0 h2 hm hD z S

/-- **Shuffled epochs**: the mean of the variance along `u` over `m` consecutive steps converges, and the share `share` of the heat of
independent batches is left. The case `t = m k` is the mean over the steps of epoch `k`. -/
theorem shuffled_window : Tendsto (fun t => (m : ℝ)⁻¹ * ∑ j ∈ range m, Var[fun z : E × E => ⟪u, z.1⟫; lawAt (av ξ) γ (pe m K D) blk h μ (t + j)])
    atTop (𝓝 (‖u‖ ^ 2 * (1 - h ^ 2 / 4) + share γ h m (Fintype.card K) * heat γ h (Fintype.card K) ξ u)) := by
  have B : 1 ≤ Fintype.card K := Fintype.card_pos
  have hN : 2 ≤ Fintype.card D := by rw [hD]; nlinarith
  rw [← total_shuffled (ξ := ξ) hγ h0 h2 hm hD]
  exact window_limit hγ h0 ((stable_iff hγ h0).mpr h2) (pe_wt hD) (shuffled_errs hD hN z u) S (by omega)

/-- **Shuffled epochs**: the time averages of the variance along `u` converge to the same value. -/
theorem shuffled_average : Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, Var[fun z : E × E => ⟪u, z.1⟫; lawAt (av ξ) γ (pe m K D) blk h μ t])
    atTop (𝓝 (‖u‖ ^ 2 * (1 - h ^ 2 / 4) + share γ h m (Fintype.card K) * heat γ h (Fintype.card K) ξ u)) := by
  have B : 1 ≤ Fintype.card K := Fintype.card_pos
  have hN : 2 ≤ Fintype.card D := by rw [hD]; nlinarith
  rw [← total_shuffled (ξ := ξ) hγ h0 h2 hm hD]
  exact average_limit hγ h0 ((stable_iff hγ h0).mpr h2) (pe_wt hD) (shuffled_errs hD hN z u) S (by omega)

/-- **Shuffled epochs in the stationary regime**: under a stationary law `μ` of the chain of epochs, the mean of the variance along `u` over the
`m` steps of an epoch equals this value. -/
theorem shuffled_stationary (hμ : epo (av ξ) γ (pe m K D) blk h ∘ₘ μ = μ) :
    (m : ℝ)⁻¹ * ∑ j ∈ range m, Var[fun z : E × E => ⟪u, z.1⟫; stg (av ξ) γ (pe m K D) blk h j μ] =
      ‖u‖ ^ 2 * (1 - h ^ 2 / 4) + share γ h m (Fintype.card K) * heat γ h (Fintype.card K) ξ u := by
  have B : 1 ≤ Fintype.card K := Fintype.card_pos
  have hN : 2 ≤ Fintype.card D := by rw [hD]; nlinarith
  rw [← total_shuffled (ξ := ξ) hγ h0 h2 hm hD]
  exact stationary_mean hγ h0 ((stable_iff hγ h0).mpr h2) (pe_wt hD) (shuffled_errs hD hN z u) S (by omega) hμ

end shuffled

/-- **How much heat a shuffled epoch leaves.** The target is `N(0, I)`, the `N = m B` data points have constant errors `ξ d` with sum zero,
`m ≥ 2`, and the step size is `h < 2`.

* From every start with second moments the variance along `u` converges to `‖u‖² (1 - h²/4)` with the exact gradient, and to this value plus the
  heat `H` with batches of `B` independent draws. With a new uniformly random order of the data in every epoch its time average converges to the
  first value plus `(N - B)/(N - 1) (1 - A) H`.
* The chain of these epochs has exactly one stationary law. It has second moments, and under it the mean of the variance along `u` over the `m`
  steps of an epoch is equal to the last value. -/
theorem epoch_heat {ν : Measure (K → D)} [IsProbabilityMeasure ν] (hν : ∀ b, ν.real {b} = pr (un D) b) (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2)
    (hm : 2 ≤ m) (hD : Fintype.card D = m * Fintype.card K) (z : ∑ d, ξ d = 0) :
    (∀ μ : Measure (E × E), IsProbabilityMeasure μ → MemLp id 2 μ → ∀ u : E,
      Tendsto (fun t => Var[fun z : E × E => ⟪u, z.1⟫; (fun μ => Pk (fun x : E => -x) (fun _ _ => 0) ν (fun _ _ _ => 1) γ h ∘ₘ μ)^[t] μ])
        atTop (𝓝 (‖u‖ ^ 2 * (1 - h ^ 2 / 4))) ∧
      Tendsto (fun t => Var[fun z : E × E => ⟪u, z.1⟫;
          (fun μ => Pk (fun x : E => -x) (fun b _ => av ξ b) ν (fun _ _ _ => 1) γ h ∘ₘ μ)^[t] μ])
        atTop (𝓝 (‖u‖ ^ 2 * (1 - h ^ 2 / 4) + heat γ h (Fintype.card K) ξ u)) ∧
      Tendsto (fun T : ℕ => (T : ℝ)⁻¹ * ∑ t ∈ range T, Var[fun z : E × E => ⟪u, z.1⟫; lawAt (av ξ) γ (pe m K D) blk h μ t])
        atTop (𝓝 (‖u‖ ^ 2 * (1 - h ^ 2 / 4) + share γ h m (Fintype.card K) * heat γ h (Fintype.card K) ξ u))) ∧
    ∃ μ : Measure (E × E), (IsProbabilityMeasure μ ∧ epo (av ξ) γ (pe m K D) blk h ∘ₘ μ = μ ∧ MemLp id 2 μ) ∧
      (∀ μ' : Measure (E × E), IsProbabilityMeasure μ' → epo (av ξ) γ (pe m K D) blk h ∘ₘ μ' = μ' → μ' = μ) ∧
      ∀ u : E, (m : ℝ)⁻¹ * ∑ j ∈ range m, Var[fun z : E × E => ⟪u, z.1⟫; stg (av ξ) γ (pe m K D) blk h j μ] =
        ‖u‖ ^ 2 * (1 - h ^ 2 / 4) + share γ h m (Fintype.card K) * heat γ h (Fintype.card K) ξ u := by
  have : Nonempty D := Fintype.card_pos_iff.mp (by rw [hD]; have : 0 < Fintype.card K := Fintype.card_pos; positivity)
  refine ⟨fun μ _ hμ u => ?_, ?_⟩
  · have S := sec_of_memLp hμ u
    exact ⟨free_limit hγ h0 h2 S, drawn_limit hν hγ h0 h2 z S, shuffled_average hγ h0 h2 hm hD z S⟩
  · obtain ⟨μ, ⟨pμ, sμ, hμ⟩, U⟩ := stationary_law (a := av ξ) (v := blk) hγ h0 h2 (pe_wt hD) (by omega : 0 < m)
    exact ⟨μ, ⟨pμ, sμ, hμ⟩, U, fun u => shuffled_stationary hγ h0 h2 hm hD z (sec_of_memLp hμ u) sμ⟩

/-- The hypotheses of `epoch_heat` hold together for two data points with the errors `1` and `-1`, batches of one point, two steps per epoch and
`γ = h = 1`, and the heat of independent batches is not zero. -/
theorem epoch_heat_example : ∃ (ν : Measure (Unit → Fin 2)) (ξ : Fin 2 → ℝ), IsProbabilityMeasure ν ∧ (∀ b, ν.real {b} = pr (un (Fin 2)) b) ∧
    ∑ d, ξ d = 0 ∧ Fintype.card (Fin 2) = 2 * Fintype.card Unit ∧ MemLp id 2 (dirac (0 : ℝ × ℝ)) ∧ 0 < heat 1 1 (Fintype.card Unit) ξ 1 := by
  have hN : ∑ d : Fin 2, un (Fin 2) d = 1 := un_sum (by simp)
  obtain ⟨ν, pν, hν⟩ := CutSharp.law_batch (μ := pr (J := Unit) (un (Fin 2))) (fun b => pr_nonneg (fun d => un_nonneg d) b) (pr_sum hN)
  refine ⟨ν, ![1, -1], pν, hν, by simp, by simp, memLp_dirac (by simp), ?_⟩
  have p := lag_pos ((stable_iff (γ := 1) (h := 1) one_pos one_pos).mpr (by norm_num)) one_pos
  have v : 0 < var1 (![1, -1] : Fin 2 → ℝ) (1 : ℝ) := by
    rw [var1, Fin.sum_univ_two]; simp
  unfold heat
  positivity

end RTS.EpoHeat
