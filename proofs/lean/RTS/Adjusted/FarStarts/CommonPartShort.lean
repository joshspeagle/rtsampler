import RTS.Adjusted.FarStarts.KdkFarTrajectories
import RTS.Adjusted.FarStarts.RandomListInvariance
import RTS.Bias.RandomLength.NearShortLength
import RTS.Bias.ShortTrajectories.ShortNoisyDoeblin

/-!
# Lists of sub-moves with exact scores (paper: `prop:kdk-ergodic`)

`list_ex`: the numbers `ex`, `arcs` and `net` of a list of sub-moves, in terms of `darc`, `karc` and `dsum`.
`gn_clean`: the field `gn` without noise is the field `fld` of the score.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.KergShort

open Sampler FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasPath BiasDrift BiasGauss
  GapSteer
  GapNoisePath GapNoiseDoeblin MixtWord KergFar KergRev

universe u

section paths

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L : E → ℝ} {m b M Γ γ : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem list_ex (T : List Sub) (g q : ℝ) : ex (fun _ : Unit => g) (fun _ => q) (T.map fun s => (s, ())) = darc T +
    karc T * (2 * g + q) ∧
    arcs (T.map fun s => (s, ())) = darc T ∧ net (T.map fun s => (s, ())) = dsum T := by
  have := word_ex (fun _ : Unit => g) (fun _ => q) T zero_le_one ()
  simpa only [scale_one, one_mul] using this

theorem gn_clean (ζ : E) : gn (scr L) (fun _ => 0) 1 ζ = fld (scr L) := by
  funext x; unfold gn fld; rw [zero_smul, add_zero, one_mul]

end paths

end RTS.KergShort
