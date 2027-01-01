import RTS.Concentration.Coordinates.CoordinatesToLangevin

/-!
# The only stationary law of the limit linear chain (paper: `thm:limit`)

The hypotheses are those of `thm:concentration`: `σ² h = 2 γₙ`, and `(1 + T)^(-1/2)` is `1 - γᵣ h` up to `(3/2) (γᵣ h)²` for the limit `T` of `ν² D`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open RTS.Sampler RTS.NoisyStep RTS.LimitLinear RTS.LinChain RTS.LangevinLimit RTS.Langevin
open RTS.StepMoments RTS.CoordNoise RTS.CoordProb RTS.CoordPath RTS.CoordInput RTS.CoordMoment RTS.CoordStep RTS.CoordDrift RTS.CoordConcentration RTS.CoordChain RTS.CoordNoisy
open scoped NNReal

namespace RTS.LimitWhole

variable {γn γr : ℝ}

/-- `N(0, diag (R, 1))` is the only stationary law of the limit linear chain at a stable fixed point `(R, 0)`. -/
theorem stationary_iff {h σ T R : ℝ} (S : Scaled γn γr h σ T) (R0 : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0))
    (l : Measure (Fin 2 → ℝ)) [IsProbabilityMeasure l] : Stat (nx h σ T R 1) γ2 l ↔ l = LinearLaw.block ℝ (root R) := by
  refine stat_nx_iff (CoordStable.stable S.h0 R0 S.hσ S.hT fix) ?_ l
  rw [root_sq R0]
  exact LimitLinear.stationary S.h0 R0 S.hσ S.hT fix

end RTS.LimitWhole
