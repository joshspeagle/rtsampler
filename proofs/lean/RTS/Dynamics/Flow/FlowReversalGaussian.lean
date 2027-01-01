import RTS.Dynamics.Flow.FlowInvariance
import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments

/-!
# The score and the field of the flow on the Gaussian

`G x = -x/(D-1)` is the field of the flow for `π = N(0, I_D)`.
-/

open MeasureTheory Measure Real Set ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FlowVarW

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.GaussianStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The score of `N(0, I_D)` is `-x`. -/
theorem score_L0 : Score (L0 : E → ℝ) fun x => -x where
  lip := (contDiff_neg : ContDiff ℝ 1 fun x : E => -x).locallyLipschitz
  grad x := by
    have h1 : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
      (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    have h2 := (h1.mul_const (1 / 2 : ℝ)).add_const (Module.finrank ℝ E / 2 * log (2 * π))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (h2.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_fderiv ?_
    · simp only [L0]; ring
    · ext v
      simp [InnerProductSpace.toDual_apply_apply]

variable (E) in
/-- The field of the flow for `N(0, I_D)`. -/
noncomputable def G (x : E) : E := (cod E : ℝ)⁻¹ • -x

omit [MeasurableSpace E] [BorelSpace E] in
theorem lip_G : LocallyLipschitz (G E) := lip_smul _ score_L0.lip

end RTS.FlowVarW
