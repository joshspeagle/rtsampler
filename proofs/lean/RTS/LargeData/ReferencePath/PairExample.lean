import RTS.LargeData.ReferencePath.ComparisonAssumptionsExample
import RTS.LargeData.ReferencePath.StaysCloseToReference

/-!
# An example for the comparison of the two chains (paper: `thm:large-data`)

`BigMomEx.cmp_ex` is a one-dimensional example for the assumptions `Cmp`, for every width `e` between `0` and `1` and with constants that do not depend on `e`. The score is
`-y` near the mode and constant far away, so it differs from the score of the reference chain. `rate_ex` applies the main theorem `BigPath.rate` to the example. The data sets of
the theorem are treated in `BigDataCmp`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigPairEx

open BigDefs GrowRuns BigMomEx
open ChainStep (mid)

/-- One number `M` for all widths `e`: over `T / e ^ 2` steps the mean squares of the differences of the two chains of the example are at most `M e ^ 2`. -/
theorem rate_ex (T C₀ : ℝ) : ∃ M, 0 ≤ M ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ (ν : Measure Bool) [IsProbabilityMeasure ν], (∀ b, ν.real {b} = 1 / 2) →
    ∀ (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ], ∫⁻ z, ENNReal.ofReal ((‖mid (e ^ 2) z - 0‖ / e) ^ 4 + ‖z.2‖ ^ 4) ∂μ ≤ ENNReal.ofReal C₀ → ∀ k : ℕ, k * e ^ 2 ≤ T →
    ∫⁻ o, ENNReal.ofReal ((‖mid (e ^ 2) (run (F1 sc er da (e ^ 2) (1 - e ^ 2 / 2) √(1 - (1 - e ^ 2 / 2) ^ 2)) o.1 o.2 k) -
          mid (e ^ 2) (run (F0 (ContinuousLinearMap.id ℝ ℝ) er da 0 0 (e ^ 2) (1 - e ^ 2 / 2) √(1 - (1 - e ^ 2 / 2) ^ 2)) o.1 o.2 k)‖ / e) ^ 2 +
        ‖(run (F1 sc er da (e ^ 2) (1 - e ^ 2 / 2) √(1 - (1 - e ^ 2 / 2) ^ 2)) o.1 o.2 k).2 -
          (run (F0 (ContinuousLinearMap.id ℝ ℝ) er da 0 0 (e ^ 2) (1 - e ^ 2 / 2) √(1 - (1 - e ^ 2 / 2) ^ 2)) o.1 o.2 k).2‖ ^ 2) ∂paths μ ν ≤ ENNReal.ofReal (M * e ^ 2) := by
  obtain ⟨M, M0, hM⟩ := BigPath.rate (E := ℝ) (C := 2) (α := 1 / 2) (T := T) (C₀ := C₀) (by norm_num)
  exact ⟨M, M0, fun e e0 e1 ν _ hν μ _ start k hk => hM (cmp_ex e0 e1) ν hν μ start k hk⟩

end RTS.BigPairEx
