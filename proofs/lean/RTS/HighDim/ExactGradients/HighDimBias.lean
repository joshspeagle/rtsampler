import RTS.HighDim.ExactGradients.CleanStationaryLaws
import RTS.Bias.RadialTargets.CleanBiasGaussian
import RTS.Bias.SmallArcs.SmallArcChain
import RTS.Concentration.LimitMap.CleanFixedOrbit

/-!
# The refreshed chain as the clean chain of `BiasGauss` (paper: `res:largeD-bias`)
-/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusBias

open Sampler RadialChain RadiusChain RadiusExact RadiusPolar RadiusHyp

section fixed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

open GaussianStart (L0)
open ShadowDensity (fld)
open ShadowThm (scr)

/-- The chain of `RadiusChain` is the clean chain of `BiasGauss`. -/
theorem kernel_eq (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) (K : ℕ) : ends (ray E (S / K) K) =
    BiasGauss.Tk (L0 : E → ℝ) (DKD 1) S K := by
  have e : ∀ z : Phase E, ray E (S / K) K z = BiasTame.wend (L0 : E → ℝ) (DKD 1) S K z := fun z => by
    rw [ray, (FlowSteps.run_moves _ K z).1, BiasTame.wend, ← FlowSteps.DKD_scale, CleanSeries.fld_eq hD]; rfl
  rw [ends, BiasGauss.Tk, BiasKernel.ker]
  congr 1
  funext z
  rw [e z]; rfl

end fixed

end RTS.RadiusBias
