import RTS.Basics.Gaussian.ReferenceSamplerLaws

/-!
# Linear functions are square integrable on the Gaussian (used for `thm:hmc`)
-/

open MeasureTheory ProbabilityTheory Real Finset

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace RTS.Resonance

open Reference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem memLp_std (e : E) : MemLp (fun x : E => ⟪e, x⟫) 2 (stdGaussian E) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner e

end RTS.Resonance
