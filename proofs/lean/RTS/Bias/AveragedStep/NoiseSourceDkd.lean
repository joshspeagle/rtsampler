import RTS.Bias.AveragedStep.AveragedStepOnFunctions
import RTS.Bias.AveragedStep.TemperedLeadingOrder
import RTS.Bias.AveragedStep.BackwardFlowEnergy

/-!
# The initial density of the averaged step (paper: `thm:averaged`)

`r0 L` is the density `ρ₀ = π`.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgG4

open Sampler AvgKickMean AvgStep AvgWord AvgSource AvgFourth AvgFriction AvgFlow ShadowThm FlowSteps FlowMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : E → ℝ}

local notation "nn" => (cod E : ℝ)

/-- The initial density `ρ₀ = π`, as a function on `E × E`. -/
noncomputable def r0 (L : E → ℝ) (p : E × E) : ℝ := exp (-L p.1)

end RTS.AvgG4
