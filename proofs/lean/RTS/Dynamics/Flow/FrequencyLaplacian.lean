import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Function.SpecialFunctions.Sinc
import RTS.Dynamics.Flow.FlowInvariance
import RTS.Dynamics.PolarGaussian.SphereMoments
import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# The target with the potential `L`
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal Laplacian

namespace RTS.FlowLaplace

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.SphereMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : E → ℝ}

variable [FiniteDimensional ℝ E]

variable [MeasurableSpace E] [BorelSpace E]

/-- The target `π = e^{-L} dx`. -/
noncomputable def piL (L : E → ℝ) : Measure E :=
  (volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x))

end RTS.FlowLaplace
