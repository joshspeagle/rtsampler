import RTS.Optimality.StrongBatchNoise.StrongNoiseAlgorithm

/-!
# The cost in gradients of single data points (paper: `cor:strong-cost`)

A run of `k` steps with the batch size `B = 2 |J|` uses `k B` gradients of single data points. The error of one of them has the
covariance `σ₁² I` with `σ₁² = 2 B γn / h`. `square` is the arithmetic that leads from a bound for the root mean squared error
of the average over the time `T = k h` to a bound for `T` times the mean squared error.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnCost

open StepExpansion StepBias ChainStep ChainGenerator ChainBounds ExplGrad TavgAlgo GrowData StrnAlgo

universe w

/-- **The arithmetic.** The number `y` is the root mean squared error, `T` the time and `x` the order of the error. -/
theorem square {T y a D x r ε : ℝ} (T0 : 0 < T) (y0 : 0 ≤ y) (a0 : 0 ≤ a) (D0 : 0 ≤ D) (x0 : 0 ≤ x) (r0 : 0 < r) (r1 : r ≤ 1)
    (H : y ≤ √(a / T) + D * (1 / T + x)) (h1 : 1 ≤ r ^ 2 * T) (h2 : T * x ^ 2 ≤ r ^ 2)
    (hr : r * (4 * √a * D + 4 * D ^ 2) ≤ ε) : T * y ^ 2 ≤ a + ε := by
  obtain ⟨t, ht⟩ : ∃ t, t = √T := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact sqrt_pos.mpr T0
  have t2 : t ^ 2 = T := by rw [ht]; exact sq_sqrt T0.le
  have e1 : t * √(a / T) = √a := by rw [sqrt_div a0, ← ht]; field_simp
  have e2 : t * (1 / T) ≤ r := by
    have a1 : t * (1 / T) = 1 / t := by rw [← t2]; field_simp
    rw [a1, div_le_iff₀ t0]
    have : 1 ≤ (r * t) ^ 2 := by rw [mul_pow, t2]; exact h1
    exact (one_le_sq_iff₀ (by positivity)).mp this
  have e3 : t * x ≤ r := by
    refine (pow_le_pow_iff_left₀ (by positivity) r0.le two_ne_zero).mp ?_
    rw [mul_pow, t2]; exact h2
  have b : t * y ≤ √a + 2 * D * r := by
    calc t * y ≤ t * (√(a / T) + D * (1 / T + x)) := by gcongr
      _ = t * √(a / T) + D * (t * (1 / T) + t * x) := by ring
      _ ≤ √a + D * (r + r) := by rw [e1]; gcongr
      _ = _ := by ring
  have s : √a ^ 2 = a := sq_sqrt a0
  have q : 0 ≤ √a := sqrt_nonneg a
  calc T * y ^ 2 = (t * y) ^ 2 := by rw [mul_pow, t2]
    _ ≤ (√a + 2 * D * r) ^ 2 := by gcongr
    _ = a + r * (4 * √a * D + 4 * D ^ 2 * r) := by rw [add_sq, s]; ring
    _ ≤ a + r * (4 * √a * D + 4 * D ^ 2) := by
        have : 4 * D ^ 2 * r ≤ 4 * D ^ 2 := mul_le_of_le_one_right (by positivity) r1
        gcongr
    _ ≤ a + ε := by gcongr

end RTS.StrnCost
