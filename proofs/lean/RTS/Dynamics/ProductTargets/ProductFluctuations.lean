import RTS.Dynamics.ProductTargets.CoupledAgainstLeapfrog

/-!
# The first coordinates of a sequence (paper: `thm:product`)
-/

open Real MeasureTheory ProbabilityTheory Finset

namespace RTS.Fluctuation

open LeapMap PairLaw PairMeans KickStep Coarse

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

section

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {Pr : Measure Ω} [IsProbabilityMeasure Pr] {Y : ℕ → Ω → Z}

/-- The first `n + 1` coordinates. -/
def X (Y : ℕ → Ω → Z) (n : ℕ) (ω : Ω) (i : Fin (n + 1)) : Z := Y i ω

end

end RTS.Fluctuation
