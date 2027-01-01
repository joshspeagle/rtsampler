import RTS.Dynamics.ProductTargets.CoordinateLeapfrogLaw

/-!
# Means of the velocity of a coordinate (paper: `thm:product`)

Under `N(0, 1)` the velocity has mean zero and mean square one.
-/

open Real MeasureTheory Measure ProbabilityTheory

namespace RTS.PairMeans

open LeapMap PairLaw

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

theorem gauss_two : ∫ v : ℝ, v ^ 2 ∂gaussianReal 0 1 = 1 ∧ ∫ v : ℝ, v ∂gaussianReal 0 1 = 0 := by
  refine ⟨?_, by simp⟩
  have := variance_eq_integral (X := fun v : ℝ => v) (μ := gaussianReal 0 1) (by fun_prop)
  simp only [integral_id_gaussianReal, sub_zero] at this
  rw [← this]
  exact variance_id_gaussianReal.trans (by simp)

end RTS.PairMeans
