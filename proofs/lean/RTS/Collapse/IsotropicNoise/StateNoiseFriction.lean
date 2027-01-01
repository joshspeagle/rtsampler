import RTS.Bias.NoisyChain.TemperingEveryRecord
import RTS.Collapse.LimitProcess.LimitInvariantLaws
import RTS.Collapse.IsotropicNoise.IsotropicGenerator
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# The noise matrix of isotropic score noise whose level depends on the position (paper: `res:state-noise`(i))

The scores are `s(x) + g(x) ζ` with standard Gaussian `ζ`.

* `ll_smul_id`: the noise matrix `g(x) I` is locally Lipschitz if `g` is.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.BiasNoise

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity ShadowGauss BiasHarris BiasAbstract BiasKernel BiasLimit BiasTame BiasOne BiasRun BiasPath
  BiasSource BiasMain BiasPot BiasErgodic BiasExp BiasGauss BiasDrift GaussianStart

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {g : E → ℝ} {m b M Γ γ sb Ls a t : ℝ}

theorem ll_smul_id (hg : LocallyLipschitz g) : LocallyLipschitz fun x : E => g x • ContinuousLinearMap.id ℝ E := by
  have h1 : LocallyLipschitz fun r : ℝ => r • ContinuousLinearMap.id ℝ E :=
    (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ E)).lipschitz.locallyLipschitz
  exact h1.comp hg

end RTS.BiasNoise
