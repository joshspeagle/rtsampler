import RTS.Bias.ShortTrajectories.ShortTrajectoryBounds
import RTS.Bias.ShortTrajectories.ShortLengthsFromOne

/-!
# The radius of the ball that carries the common part (used for `thm:clean-general`)
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapErg

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasErgodic
  BiasPot BiasClean BiasGauss GapL2 GapSmall GapSteer GapInward

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The radius of the ball that carries the common part. -/
theorem radius {q K₁ lam : ℝ} (q1 : q < 1) (k1 : 0 < K₁) (l0 : 0 < lam) : ∃ R r : ℝ, 4 * (K₁ / (1 - q)) / (1 - q) + 1 ≤ R ∧ 2 ≤ r ∧
    ∀ z : E, wt lam z ≤ R → ‖z‖ ≤ r := by
  have p1 : 0 < 1 - q := by linarith
  have R1 : 1 ≤ 4 * (K₁ / (1 - q)) / (1 - q) + 1 := by
    have : 0 ≤ 4 * (K₁ / (1 - q)) / (1 - q) := by positivity
    linarith
  exact ⟨_, max 2 (log (4 * (K₁ / (1 - q)) / (1 - q) + 1) / lam), le_rfl, le_max_left _ _, fun z hz => (wt_ball l0 R1 hz).trans (le_max_right _ _)⟩

end RTS.GapErg
