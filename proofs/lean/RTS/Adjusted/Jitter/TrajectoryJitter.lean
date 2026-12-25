import Mathlib

/-!
# Trajectory jitter (paper: `prop:jitter`, `eq:jitter-discrete`)
-/

open Real Finset

namespace RTS

theorem sum_cos_mul (φ : ℝ) (n : ℕ) :
    2 * sin (φ / 2) * ∑ k ∈ range n, cos ((k + 1 : ℝ) * φ) =
      sin ((n + 1 / 2 : ℝ) * φ) - sin (φ / 2) := by
  induction n with
  | zero => simp; ring_nf
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have h1 : sin (((n + 1 : ℕ) + 1 / 2 : ℝ) * φ) =
        sin ((n + 1 : ℝ) * φ) * cos (φ / 2) + cos ((n + 1 : ℝ) * φ) * sin (φ / 2) := by
      rw [← sin_add]; congr 1; push_cast; ring
    have h2 : sin ((n + 1 / 2 : ℝ) * φ) =
        sin ((n + 1 : ℝ) * φ) * cos (φ / 2) - cos ((n + 1 : ℝ) * φ) * sin (φ / 2) := by
      rw [← sin_sub]; congr 1; ring
    rw [h1, h2]; ring

/-- `eq:jitter-discrete`: the mean of `cos (k φ)` over `k = 1, …, 2 K`. -/
theorem jitter_discrete {φ : ℝ} {K : ℕ} (hK : 0 < K) (hφ : sin (φ / 2) ≠ 0) :
    (∑ k ∈ range (2 * K), cos ((k + 1 : ℝ) * φ)) / (2 * K) =
      sin (K * φ) * cos ((2 * K + 1) * φ / 2) / (2 * K * sin (φ / 2)) := by
  have hK' : (K : ℝ) ≠ 0 := by positivity
  have h := sum_cos_mul φ (2 * K)
  have e : sin (((2 * K : ℕ) + 1 / 2 : ℝ) * φ) - sin (φ / 2) =
      2 * (sin (K * φ) * cos ((2 * K + 1) * φ / 2)) := by
    rw [sin_sub_sin]
    rw [show ((((2 * K : ℕ) + 1 / 2 : ℝ) * φ) - φ / 2) / 2 = K * φ by push_cast; ring,
      show ((((2 * K : ℕ) + 1 / 2 : ℝ) * φ) + φ / 2) / 2 = (2 * K + 1) * φ / 2 by push_cast; ring]
    ring
  rw [e] at h
  rw [div_eq_div_iff (by positivity) (mul_ne_zero (by positivity) hφ)]
  linear_combination (K : ℝ) * h

end RTS
