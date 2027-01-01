import RTS.Bias.RadialTargets.CleanBiasGaussian
import RTS.Bias.Shadow.GaussianEnergyVariance
import RTS.Concentration.UTurn.SquaredCoordinateFlow

/-!
# The flow on the Gaussian in the variables `|x|²` and `x·u` (paper: `thm:gauss-clean`)

`red_fl`: on `N(0, I_D)` the pair `red z = (|x|², x·u)` along the flow is the reduced flow `flowR` from `red z`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.CausticSol
open Sampler Existence FlowMap FlowSteps RadialChain GaussianStart ShadowThm ShadowMain ShadowWord ShadowGauss ShadowEnergy KdkGeneral
  BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPot BiasLimit BiasErgodic BiasGauss

/-! ### The reduced flow -/

universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem red_fl (S : ℝ) (z : Phase E) : red (fl (L0 : E → ℝ) S z) = flowR (cod E : ℝ)⁻¹ S (red z) := by
  rw [fl, fld_G, G_pull, red_flow]

end RTS.CausticSol
