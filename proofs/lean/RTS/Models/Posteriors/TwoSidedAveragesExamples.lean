import RTS.Models.ModelAlgorithm.ModelsTwoSidedAverages
import RTS.Models.ModelAlgorithm.LinearGrowthModels

/-!
# Examples for the two-sided error of averages (paper: `cor:models-examples`)

`MdlRunTwo.models` gives the stationary law, its bias and the error of averages from both sides for Algorithm 2 with the check. Here it
is applied to scores of at most exponential growth and to an example of the paper.

* `models_ge`: the theorem for scores of at most exponential growth.
* `logistic`: a hierarchical logistic regression in standardized coordinates.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlRunTwoEx

open MdlDefs ChainBounds GrowMain MdlNetBase MdlRunBatch MdlRunMain MdlRunRadius MdlRunGrow CutSharp BatchVar GrowGlm DerivNorm
open MdlRunTwo MdlRunLin
open GrowRegression (nlp one glm sco_eq pot_eq draws_eq)
open GrowGlmBias (pot_smooth pot_grad tar_force sco_force tar_inw sco_mean)

universe v

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

section general

variable {L : E → ℝ} {F : E → E} {ι J : Type*} [Fintype ι] [Fintype J] [DecidableEq J] {w : ι → ℝ} {g : ι → E → E}
  [MeasurableSpace (J → ι)] [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {γ κ K : ℝ}

/-- **The two-sided theorem for scores of at most exponential growth.** -/
theorem models_ge (P : Split L F w g) (eg : ∀ i, Ge (g i)) {ρ C : ℝ} (ρ0 : 0 < ρ) (low : ∀ x, ρ * ‖x‖ ^ 2 - C ≤ L x)
    (hN : 2 ≤ Fintype.card J) (hν : ∀ b, ν.real {b} = pp (pr w) b) (γ0 : 0 < γ) (κ0 : 0 < κ) (K0 : 0 < K) (z₀ : E × E) :
    WorksTwo.{v} L (fun x => ‖x‖ ^ 2) w g ν γ κ (radius K) z₀ := by
  choose A A0 hA using fun s => (eg s).2 1
  have A1 : ∀ s, A s ≤ ∑ s, A s := fun s => single_le_sum (fun i _ => A0 i) (mem_univ s)
  have B : ∀ s x, dn 1 (g s) x ≤ (∑ s, A s) * exp ((∑ s, A s) * ‖x‖) := fun s x =>
    ((le_abs_self _).trans (hA s x)).trans (mul_le_mul (A1 s) (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (A1 s) (norm_nonneg x)))
      (exp_pos _).le (sum_nonneg fun s _ => A0 s))
  refine MdlRunTwo.models (G := ∑ s, A s) P ρ0 low (sum_nonneg fun s _ => A0 s) (fun s x => ?_) (fun s x => ?_) hN hν γ0 κ0 K0 z₀
  · refine le_trans (le_of_eq ?_) ((le_dn (zero_le_one) (g s) x).trans (B s x))
    rw [norm_iteratedFDeriv_zero]
  · refine le_trans (le_of_eq ?_) ((le_dn le_rfl (g s) x).trans (B s x))
    rw [norm_iteratedFDeriv_one]

end general

section example_logistic

open MdlNetRun MdlHierField

variable {S K J : Type*} [Fintype S] [Fintype K] [Fintype J] (a : S → K → ℝ) (g : S → J) (y : S → ℝ) (t : ℝ) {r : ℝ}

/-- **Hierarchical logistic regression in standardized coordinates** with the explicit check, for every even batch size `B ≥ 4`. -/
theorem logistic (r0 : 0 < r) {I : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace (I → S)]
    [MeasurableSingletonClass ((I → S) × (I → S))] {ν : Measure ((I → S) × (I → S))} [IsProbabilityMeasure ν] {p : S → ℝ} (p0 : ∀ s, 0 < p s)
    (p1 : ∑ s, p s = 1) (hN : 2 ≤ Fintype.card I) (hν : ∀ b, ν.real {b} = pp (pr p) b) {γ κ C : ℝ} (γ0 : 0 < γ) (κ0 : 0 < κ) (C0 : 0 < C)
    (z₀ : Par K (J × K) K × Par K (J × K) K) :
    WorksTwo.{v} (fun x : Par K (J × K) K => 1 + ∑ s, lloss a g y t r s x + ‖x‖ ^ 2 / 2) (fun x => ‖x‖ ^ 2) p
      (score (fun x => ‖x‖ ^ 2 / 2) (lloss a g y t r) p) ν γ κ (radius C) z₀ := by
  obtain ⟨F, P⟩ := logistic_standard a g y t r0
  exact posterior P p0 p1 hN hν γ0 κ0 C0 z₀

end example_logistic

end RTS.MdlRunTwoEx
