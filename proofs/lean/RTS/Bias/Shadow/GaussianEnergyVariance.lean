import RTS.Bias.Shadow.GaussianStepsRate
import RTS.Basics.Metropolis.PairedMapsExactness

/-!
# The field of the Gaussian

`fld_G`, `G_pull`: on `N(0, I_D)` the field `c s` with `c = 1/(D-1)` is `G`, and `G` is `pull c`.
-/

open MeasureTheory Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShadowEnergy

section gauss
open RTS.Sampler RTS.FlowSteps RTS.FlowMap RTS.GaussianStart RTS.ShadowDensity RTS.ShadowThm RTS.ShadowGauss
open RTS.ShadowMain RTS.RadialChain RTS.FlowVarW RTS.KdkGeneral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem fld_G : fld (scr (L0 : E → ℝ)) = G E := by funext x; rw [fld, scr_L0, G]

theorem G_pull : G E = pull (cod E : ℝ)⁻¹ := by funext x; rw [G, pull]; module

end gauss

end RTS.ShadowEnergy
