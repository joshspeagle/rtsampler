import RTS.Dynamics.Flow.FrequencyLaplacian
import RTS.Dynamics.Flow.FlowReversalGaussian
import RTS.Dynamics.Flow.RadialTargetFlow

/-!
# The score of a radial target

`neg_grad`: the score of `L(x) = g(|x|²)` is the radial field `rs g'` of `FlowRadial`.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology Metric InnerProductSpace
open scoped RealInnerProductSpace ENNReal NNReal Laplacian

namespace RTS.FlowPaper

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.FlowRadial RTS.FlowLaplace
open RTS.GaussianStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem neg_grad {g g' : ℝ → ℝ} (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g')
    {L : E → ℝ} (hL : ∀ x, L x = g (‖x‖ ^ 2)) (x : E) : -(gradient L x) = rs g' x := by
  rw [show L = fun x => g (‖x‖ ^ 2) from funext hL, ((score_rs (E := E) dg hg').2 x).gradient, neg_neg]

end RTS.FlowPaper
