import RTS.LargeData.WarmUp.WarmUpOneDirection

/-!
# Two opposite errors: the largest eigenvalues of the estimates

This file has the numbers for the example `two_directions_step` in `Paper/Thermostat/AutomaticStepExample.lean`, which belongs to
`thm:automatic` of the thermostat paper.

The errors of the scores are `e` and `-e` for a unit vector `e`, each with probability one half, and a batch has four draws. The estimate
from a half is `h²/2 · e eᵀ` if its two draws differ, and zero otherwise.

* `pm_top`: at the step one the largest eigenvalue of the estimate from a half is at most `1/2`, so no eigenvalue exceeds the cap for
  `h² ≤ 3`.
* `pm_both`: the mean of `λ̄` at the step one is `1/4`.
* `pm_spread`: the moment ratio of `λ̄` is `3/2`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.BatchVar RTS.WarmRule RTS.WarmBounds
open scoped RealInnerProductSpace

namespace RTS.SafeStep

/-- The two signs. -/
def sign (i : Bool) : ℝ := if i then 1 else -1

/-- The probabilities of the two errors. -/
noncomputable def fair : Bool → ℝ := fun _ => 1 / 2

/-- The same probabilities as a measure. -/
noncomputable def coin : Measure Bool := uniformOn Set.univ

instance : IsProbabilityMeasure coin := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

theorem coin_law (i : Bool) : coin.real {i} = fair i := by
  rw [coin, Measure.real, uniformOn_univ, Measure.count_singleton]; simp [fair]

theorem fair_sum : ∑ i, fair i = 1 := by simp [fair]

theorem sign_cases (i : Bool) : sign i = 1 ∨ sign i = -1 := by cases i <;> simp [sign]

theorem sign_mean : ∑ i, fair i * sign i = 0 := by simp [fair, sign]

theorem sign_second : ∑ i, fair i * sign i ^ 2 = 1 := by simp [fair, sign]

theorem sign_fourth : ∑ i, fair i * sign i ^ 4 = 1 * (∑ i, fair i * sign i ^ 2) ^ 2 := by
  rw [sign_second]; simp [fair, sign]; norm_num

/-- The eigenvalue of the estimate from a half is at most `1/2` at the step one. -/
theorem val_le (β : Fin 2 → Bool) : RevTSpread.val sign β ≤ 1 / 2 := by
  simp only [RevTSpread.val, av, Fin.sum_univ_two, Fintype.card_fin, smul_eq_mul]
  rcases sign_cases (β 0) with a | a <;> rcases sign_cases (β 1) with b | b <;> rw [a, b] <;> norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {e : E}

/-- The errors `e` and `-e`. -/
noncomputable def pm (e : E) : Bool → E := fun i => sign i • e

/-- The largest eigenvalue of the estimate from a half is at most `1/2` at the step one. -/
theorem pm_top (e1 : ‖e‖ = 1) (β : Fin 2 → Bool) : HalvesRule.top (pm e) β ≤ 1 / 2 :=
  (RevTSpread.top_eq (a := sign) (by simp) e1 β).le.trans (val_le β)

/-- The mean of `λ̄` at the step one. -/
theorem pm_both (e1 : ‖e‖ = 1) : ∑ c, pp (pr fair) c * HalvesRule.both (J := Fin 2) (pm e) c = 1 / 4 := by
  have a := RevTSpread.both_mean (J := Fin 2) (w := fair) (a := sign) (e := e) fair_sum sign_mean (by simp) e1
  have b := RevTSpread.val_mean (J := Fin 2) (w := fair) (a := sign) fair_sum sign_mean (by simp)
  rw [b, sign_second] at a
  refine Eq.trans a ?_
  simp; norm_num

/-- **The moment ratio of `λ̄` is `3/2`.** -/
theorem pm_spread (e1 : ‖e‖ = 1) : Spread (pp (pr fair)) (HalvesRule.both (J := Fin 2) (pm e)) (3 / 2) := by
  have a := RevTSpread.line (J := Fin 2) (w := fair) (a := sign) (e := e) fair_sum sign_mean (by simp) e1 (k := 1) sign_fourth
  unfold Spread
  refine le_of_eq (Eq.trans a ?_)
  simp only [Fintype.card_fin]
  congr 1
  norm_num

end RTS.SafeStep
