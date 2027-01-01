import Mathlib

/-!
# The number of steps that the reference chain needs (paper: the text after `thm:large-data`)

`RateFromCutMean.rate` (paper: `prop:gauss-rate`) bounds the mean squared distance of two copies of the chain by a multiple of `(1 - r) ^ k`, with a rate `r` that depends on the step `h`,
the friction `γ`, the smallest eigenvalue of the Hessian and a number `z ≤ 3/2` for the size of the noise. For the posterior of `N` data with `h = β / N` and the Hessian `N H`, the
number `1 / r` is `N (2.1875 / (γ β) + (95 / 128) z / (β² l))` up to a term that does not grow with `N`, where `l` is the smallest eigenvalue of `H`.
-/

open Real

namespace RTS.BigDataRate

/-- **The time scale of the reference chain.** The hypotheses on `c`, `Q` and `r` are those of `RateFromCutMean.rate` at the step `β / N` and with the lower bound `N l` of the Hessian. -/
theorem time {γ β l z N c Q r : ℝ} (γ0 : 0 < γ) (β0 : 0 < β) (l0 : 0 < l) (z0 : 0 ≤ z) (hN : γ * β ≤ N) (hc : c = exp (-γ * (β / N)))
    (hQ : Q = (1 - c) * (1 - c + 19 / 32 * z) / ((β / N) ^ 2 * (N * l))) (hr : r = (1 - c ^ 2) / (4.375 + 2.5 * Q)) :
    N * (2.1875 / (γ * β) + 95 / 128 * z / (β ^ 2 * l)) ≤ 1 / r ∧
      1 / r ≤ N * (2.1875 / (γ * β) + 95 / 128 * z / (β ^ 2 * l)) + (4.375 + 1.25 * (γ / (β * l)) * (2 + 19 / 32 * z)) := by
  have gb : 0 < γ * β := mul_pos γ0 β0
  have N0 : 0 < N := gb.trans_le hN
  obtain ⟨t, ht⟩ : ∃ t, t = γ * β / N := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have t1 : t ≤ 1 := by rw [ht, div_le_one N0]; exact hN
  have ct : c = exp (-t) := by rw [hc, ht]; congr 1; ring
  have c0 : 0 < c := by rw [ct]; exact exp_pos _
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - c := ⟨_, rfl⟩
  have u1 : u < 1 := by linarith
  have ut : u ≤ t := by have := add_one_le_exp (-t); rw [← ct] at this; linarith
  have u0 : 0 < u := by
    have : c < 1 := by rw [ct]; exact exp_lt_one_iff.mpr (by linarith)
    linarith
  -- the loss of the refresh in one step
  obtain ⟨w, hw⟩ : ∃ w, w = 1 - c ^ 2 := ⟨_, rfl⟩
  have wu : w = u * (2 - u) := by rw [hw, hu]; ring
  have w0 : 0 < w := by rw [wu]; exact mul_pos u0 (by linarith)
  have c2 : c ^ 2 = exp (-(2 * t)) := by rw [ct, ← exp_nat_mul]; congr 1; push_cast; ring
  have w2 : w ≤ 2 * t := by have := add_one_le_exp (-(2 * t)); rw [← c2] at this; linarith
  have w3 : 1 / w ≤ 1 + 1 / (2 * t) := by
    have a := add_one_le_exp (2 * t)
    have b : c ^ 2 * exp (2 * t) = 1 := by rw [c2, ← exp_add, neg_add_cancel, exp_zero]
    have d : c ^ 2 * (2 * t + 1) ≤ 1 := (mul_le_mul_of_nonneg_left a (sq_nonneg c)).trans_eq b
    rw [div_le_iff₀ w0, show (1 + 1 / (2 * t)) * w = (2 * t + 1) * w / (2 * t) by field_simp, le_div_iff₀ (by positivity), hw]
    linarith
  -- the inverse of the rate is a sum of two terms
  obtain ⟨A, hA⟩ : ∃ A, A = N / (β ^ 2 * l) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  obtain ⟨b, hb⟩ : ∃ b, b = 19 / 32 * z := ⟨_, rfl⟩
  have b0 : 0 ≤ b := by rw [hb]; positivity
  have u2 : 0 < 2 - u := by linarith
  have eQ : Q = w * (A * (u + b) / (2 - u)) := by rw [hQ, ← hu, ← hb, hA, wu]; field_simp
  have er : 1 / r = 4.375 * (1 / w) + 2.5 * (A * (u + b) / (2 - u)) := by rw [hr, ← hw, eQ, one_div_div]; field_simp
  have e1 : N * (2.1875 / (γ * β) + 95 / 128 * z / (β ^ 2 * l)) = 4.375 * (1 / (2 * t)) + 1.25 * (A * b) := by rw [ht, hA, hb]; field_simp; ring
  have e2 : A * t = γ / (β * l) := by rw [hA, ht]; field_simp
  have up : A * (u + b) / (2 - u) ≤ A * (u + b) * ((1 + u) / 2) := by
    rw [div_le_iff₀ u2]
    have : 1 ≤ (1 + u) / 2 * (2 - u) := by nlinarith
    calc A * (u + b) = A * (u + b) * 1 := (mul_one _).symm
      _ ≤ A * (u + b) * ((1 + u) / 2 * (2 - u)) := by gcongr
      _ = _ := by ring
  have low : A * b / 2 ≤ A * (u + b) / (2 - u) := by
    gcongr <;> linarith
  rw [er, e1, ← hb, ← e2]
  constructor
  · have k : 1 / (2 * t) ≤ 1 / w := one_div_le_one_div_of_le w0 w2
    linarith
  · have k : A * (u + b) * ((1 + u) / 2) ≤ A * b / 2 + A * t * (2 + b) / 2 := by
      have a1 : u * (1 + u + b) ≤ t * (2 + b) := by gcongr; linarith
      have a2 := mul_le_mul_of_nonneg_left a1 A0.le
      linarith
    linarith

end RTS.BigDataRate
