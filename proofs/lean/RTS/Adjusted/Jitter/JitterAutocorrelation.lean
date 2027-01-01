import RTS.Dynamics.GaussianEnergy.HmcEnergyLimit

/-!
# The autocorrelation of `x²` under random trajectory angles (paper: `prop:jitter`(ii))

`ρ₂ Λ w` is the autocorrelation of `x²` at lag one for a harmonic mode of relative frequency `w`, if the angle has the law `Λ`.
-/

open Real MeasureTheory ProbabilityTheory

namespace RTS.JitterLaw

variable (Λ : Measure ℝ) [IsProbabilityMeasure Λ] (w : ℝ)

noncomputable def ρ₂ : ℝ := ∫ ϑ, cos (w * ϑ) ^ 2 ∂Λ

end RTS.JitterLaw
