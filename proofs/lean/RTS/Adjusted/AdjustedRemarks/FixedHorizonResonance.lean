import RTS.Adjusted.Jitter.JitterAutocorrelation

/-!
# Resonances of a fixed horizon (paper: running text of section 4 before `prop:jitter`)

A harmonic mode of relative frequency `w` moves through the angle `w ϑ` between two refreshes of the velocity. For a fixed angle
`ϑ` with `w ϑ = k π` the square `x²` never changes, and `x` does not change either if `k` is even (`resonance`).
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace RTS.TextAdjJitter

open JitterLaw

/-- A fixed horizon at a resonance `w ϑ = k π` freezes `x²`, and it freezes `x` as well when `k` is even. -/
theorem resonance {w ϑ : ℝ} {k : ℕ} (h : w * ϑ = k * π) (x v : ℝ) :
    (cos (w * ϑ) * x + sin (w * ϑ) * v) ^ 2 = x ^ 2 ∧ (Even k → cos (w * ϑ) * x + sin (w * ϑ) * v = x) ∧
      ρ₂ (Measure.dirac ϑ) w = 1 := by
  have s : sin (w * ϑ) = 0 := by rw [h]; exact sin_nat_mul_pi k
  have c : cos (w * ϑ) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq (w * ϑ)]
  refine ⟨by rw [s, zero_mul, add_zero, mul_pow, c, one_mul], fun hk => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := hk
    have : cos (w * ϑ) = 1 := by
      rw [h, show ((m + m : ℕ) : ℝ) * π = m * (2 * π) by push_cast; ring]; exact cos_nat_mul_two_pi m
    rw [s, this]; ring
  · rw [ρ₂, integral_dirac]; exact c

end RTS.TextAdjJitter
