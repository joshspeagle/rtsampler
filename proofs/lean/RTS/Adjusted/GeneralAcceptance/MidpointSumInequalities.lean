import RTS.Adjusted.GeneralAcceptance.AcceptanceDefs

/-!
# Inequalities between real numbers for the sum over the midpoints (paper: `thm:acceptance`, step 5 of the proof)

In all statements `d = D - 1`, `a = |s(x)|` is the size of the score at the start of the step, `b = |s(y)|` its size at the midpoint
`y = x + r u`, so `b ≤ a + M r`, and `M r²` is at most `√D / 320`.

* `size_le`: the terms with `M b/√d` and `(b/√d)³` in the estimate at a fixed midpoint are at most `M^{3/2}` times an exponential function of `a²/(2 M D)`.
* `far`: at a bad midpoint, where this estimate is not available, `a²` is at least `0.9 d^{3/2}/(5 r²)`.
* `tail_num`: the bound for the probability of this event.
-/

open Real

namespace RTS.AccMainReal

/-- `√D ≤ 1.4143 √d` and `√D ≤ 1.4143 d` for `D = d + 1`, `d ≥ 1`. -/
theorem root_le {d : ℝ} (d1 : 1 ≤ d) : √(d + 1) ≤ 1.4143 * √d ∧ √(d + 1) ≤ 1.4143 * d := by
  have d0 : 0 ≤ d := by linarith
  have h : √(d + 1) ≤ 1.4143 * √d := by
    rw [sqrt_le_left (by positivity), mul_pow, sq_sqrt d0]; nlinarith
  refine ⟨h, h.trans ?_⟩
  have : √d ≤ d := by rw [sqrt_le_left d0]; nlinarith
  linarith

section

variable {d M r a b : ℝ} (d1 : 1 ≤ d) (M0 : 0 < M) (r0 : 0 ≤ r) (small : 320 * (M * r ^ 2) ≤ √(d + 1)) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
  (hb : b ≤ a + M * r)
include d1 M0 r0 small a0 b0 hb

/-- The square of the size of the score at the midpoint, relative to `d`. -/
theorem mid_sq : (b / √d) ^ 2 ≤ M * (4.2 * (a ^ 2 / (d + 1) / (2 * M)) + 0.093) := by
  have d0 : 0 < d := by linarith
  have h1 : b ^ 2 ≤ 21 / 20 * a ^ 2 + 21 * (M * r) ^ 2 := by
    have : b ^ 2 ≤ (a + M * r) ^ 2 := by gcongr
    nlinarith [sq_nonneg (a - 20 * (M * r))]
  have h2 : (M * r) ^ 2 ≤ M * (1.4143 * d / 320) := by
    have := (root_le d1).2
    have e : (M * r) ^ 2 = M * (M * r ^ 2) := by ring
    rw [e]; gcongr; linarith
  obtain ⟨p, hp⟩ : ∃ p, p = a ^ 2 / (d + 1) / (2 * M) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by rw [hp]; positivity
  have h3 : a ^ 2 = p * (d + 1) * (2 * M) := by rw [hp]; field_simp
  rw [← hp, div_pow, sq_sqrt d0.le, div_le_iff₀ d0]
  have h4 : a ^ 2 ≤ 4 * M * p * d := by rw [h3]; nlinarith [mul_nonneg M0.le p0]
  nlinarith [mul_pos M0 d0]

/-- **The size of the estimate at the midpoint in terms of the score at the start.** -/
theorem size_le : 23 / 4 * M * (b / √d) + 5 / 3 * (b / √d) ^ 3 ≤ √M ^ 3 * (5.8 + 13.2 * (exp (a ^ 2 / (d + 1) / (2 * M)) - 1)) := by
  have h := mid_sq d1 M0 r0 small a0 b0 hb
  obtain ⟨p, hp⟩ : ∃ p, p = a ^ 2 / (d + 1) / (2 * M) := ⟨_, rfl⟩
  have p0 : 0 ≤ p := by rw [hp]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = b / √d := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨m, hm⟩ : ∃ m, m = √M := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; exact sqrt_pos.mpr M0
  have mm : M = m ^ 2 := by rw [hm, sq_sqrt M0.le]
  rw [← hp, ← hq] at h
  rw [← hp, ← hq, ← hm, mm]
  have ex : 1 + p + p ^ 2 / 2 + p ^ 3 / 6 ≤ exp p := by
    have := sum_le_exp_of_nonneg p0 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    norm_num at this
    linarith
  obtain ⟨v, hv⟩ : ∃ v, v = 4.2 * p + 0.093 := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  rw [← hv, mm] at h
  have g1 : m ^ 2 * q ≤ m ^ 3 * ((2.89 + v) / 3.4) := by
    have t : m * (2 * 1.7 * m * q) ≤ m * (2.89 * m ^ 2 + m ^ 2 * v) := by
      gcongr; nlinarith [sq_nonneg (q - 1.7 * m)]
    rw [mul_div_assoc', le_div_iff₀ (by norm_num)]
    linarith
  have g2 : q ^ 3 * (3.4 * m) ≤ m ^ 4 * (v ^ 2 + 2.89 * v) := by
    have t1 : q ^ 3 * (3.4 * m) ≤ (q ^ 2) ^ 2 + 2.89 * m ^ 2 * q ^ 2 := by nlinarith [sq_nonneg (q ^ 2 - 1.7 * m * q)]
    have t2 : (q ^ 2) ^ 2 ≤ (m ^ 2 * v) ^ 2 := by gcongr
    have t3 : 2.89 * m ^ 2 * q ^ 2 ≤ 2.89 * m ^ 2 * (m ^ 2 * v) := by gcongr
    nlinarith
  have g3 : q ^ 3 ≤ m ^ 3 * ((v ^ 2 + 2.89 * v) / 3.4) := by
    have : q ^ 3 * (3.4 * m) ≤ m ^ 3 * ((v ^ 2 + 2.89 * v) / 3.4) * (3.4 * m) := g2.trans (le_of_eq (by ring))
    exact le_of_mul_le_mul_right this (by positivity)
  have g4 : 23 / 4 * ((2.89 + v) / 3.4) + 5 / 3 * ((v ^ 2 + 2.89 * v) / 3.4) ≤ 5.8 + 13.2 * (exp p - 1) := by
    have k : 0 ≤ 2.2 * p ^ 3 - 2.0471 * p ^ 2 - 0.2359 * p + 0.619 := by
      nlinarith [mul_nonneg p0 (sq_nonneg (p - 0.68)), sq_nonneg (p - 0.66)]
    have p2 := sq_nonneg p
    have e : 23 / 4 * ((2.89 + v) / 3.4) + 5 / 3 * ((v ^ 2 + 2.89 * v) / 3.4) ≤ 5.181 + 13.4359 * p + 8.6471 * p ^ 2 := by
      rw [hv]; norm_num; nlinarith
    linarith
  calc 23 / 4 * m ^ 2 * q + 5 / 3 * q ^ 3 = 23 / 4 * (m ^ 2 * q) + 5 / 3 * q ^ 3 := by ring
    _ ≤ 23 / 4 * (m ^ 3 * ((2.89 + v) / 3.4)) + 5 / 3 * (m ^ 3 * ((v ^ 2 + 2.89 * v) / 3.4)) := by gcongr
    _ = m ^ 3 * (23 / 4 * ((2.89 + v) / 3.4) + 5 / 3 * ((v ^ 2 + 2.89 * v) / 3.4)) := by ring
    _ ≤ _ := by gcongr

/-- **A bad midpoint has a large score at the start.** -/
theorem far (bad : ¬(r * b / d ≤ 1 / 2 ∧ (5 * (r ^ 2 * (M + b ^ 2 / d))) ^ 2 ≤ d)) : 9 / 10 * (d * √d) ≤ 5 * r ^ 2 * a ^ 2 := by
  have d0 : 0 < d := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = √d := ⟨_, rfl⟩
  have w1 : 1 ≤ w := by rw [hw]; exact one_le_sqrt.mpr d1
  have dw : d = w ^ 2 := by rw [hw, sq_sqrt d0.le]
  have rt := root_le d1
  rw [← hw] at rt ⊢
  have key : 0.977 * (d * w) ≤ 5 * r ^ 2 * b ^ 2 := by
    by_cases h1 : r * b / d ≤ 1 / 2
    · have h2 : √d < 5 * (r ^ 2 * (M + b ^ 2 / d)) := by
        by_contra h
        exact bad ⟨h1, by
          have := pow_le_pow_left₀ (by positivity) (not_lt.mp h) 2
          rwa [sq_sqrt d0.le] at this⟩
      rw [← hw] at h2
      have h3 : w * d < 5 * (r ^ 2 * (M * d + b ^ 2)) := by
        have := mul_lt_mul_of_pos_right h2 d0
        have e : 5 * (r ^ 2 * (M + b ^ 2 / d)) * d = 5 * (r ^ 2 * (M * d + b ^ 2)) := by field_simp
        rwa [e] at this
      have h4 : 5 * (M * r ^ 2) * d ≤ 1.4143 * w / 64 * d := by gcongr; linarith
      nlinarith [mul_pos d0 (by linarith : 0 < w)]
    · rw [not_le, lt_div_iff₀ d0] at h1
      have h2 : (1 / 2 * d) ^ 2 ≤ (r * b) ^ 2 := by gcongr
      have h4 : d * w ≤ d * d := by gcongr; rw [dw]; nlinarith
      nlinarith [mul_pos d0 (by linarith : 0 < w)]
  have sq : b ^ 2 ≤ 21 / 20 * a ^ 2 + 21 * (M * r) ^ 2 := by
    have : b ^ 2 ≤ (a + M * r) ^ 2 := by gcongr
    nlinarith [sq_nonneg (a - 20 * (M * r))]
  have k1 : 5 * r ^ 2 * b ^ 2 ≤ 5 * r ^ 2 * (21 / 20 * a ^ 2 + 21 * (M * r) ^ 2) := by gcongr
  have k2 : 5 * r ^ 2 * (M * r) ^ 2 ≤ d * w / 8000 := by
    have t1 : (M * r ^ 2) ^ 2 ≤ (1.4143 * w / 320) ^ 2 := by gcongr; linarith
    have t2 : 5 * r ^ 2 * (M * r) ^ 2 = 5 * (M * r ^ 2) ^ 2 := by ring
    have t3 : w ^ 2 ≤ d * w := by rw [dw]; nlinarith [sq_nonneg w]
    nlinarith
  nlinarith [mul_pos d0 (by linarith : 0 < w)]

end

/-- `e^{-z} ≤ e^{-9} (9/z)³ ≤ 0.09/z³` for `z ≥ 9`. -/
theorem exp_neg_le {z : ℝ} (hz : 9 ≤ z) : exp (-z) ≤ 0.09 / z ^ 3 := by
  have z0 : 0 < z := by linarith
  have h1 : z / 9 ≤ exp ((z - 9) / 3) := le_trans (by linarith) (add_one_le_exp ((z - 9) / 3))
  have h2 : (z / 9) ^ 3 ≤ exp (z - 9) := by
    refine (pow_le_pow_left₀ (by positivity) h1 3).trans (le_of_eq ?_)
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  have h3 : (8100 : ℝ) ≤ exp 9 := by
    have h := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 9
    rw [← exp_nat_mul] at h
    norm_num at h ⊢; linarith
  have h4 : 8100 * (z / 9) ^ 3 ≤ exp z := by
    have : exp z = exp 9 * exp (z - 9) := by rw [← exp_add]; ring_nf
    rw [this]; gcongr
  rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
  refine le_trans (le_of_eq ?_) h4
  field_simp; norm_num

/-- **The bound for the probability of a bad midpoint.** -/
theorem tail_num {d M r : ℝ} (d1 : 1 ≤ d) (M0 : 0 < M) (r0 : 0 < r) (small : 320 * (M * r ^ 2) ≤ √(d + 1)) :
    exp ((d + 1) / 2 * log 2 - 9 / 40 * (d * √d / (5 * (M * r ^ 2)))) ≤ 0.42 * √M ^ 3 * r ^ 3 / d := by
  have d0 : 0 < d := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = √d := ⟨_, rfl⟩
  have w1 : 1 ≤ w := by rw [hw]; exact one_le_sqrt.mpr d1
  have w0 : 0 < w := by linarith
  have dw : d = w ^ 2 := by rw [hw, sq_sqrt d0.le]
  have rt := root_le d1
  obtain ⟨m, hm⟩ : ∃ m, m = √M * r := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; have := sqrt_pos.mpr M0; positivity
  have mm : M * r ^ 2 = m ^ 2 := by rw [hm, mul_pow, sq_sqrt M0.le]
  rw [← hw] at rt ⊢
  rw [mm] at small ⊢
  have s1 : m ^ 2 ≤ 0.00442 * w := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = d * w / (5 * m ^ 2) := ⟨_, rfl⟩
  have X1 : 45 * d ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    nlinarith
  have X0 : 0 < X := by linarith
  rw [← hX]
  have l2 : log 2 ≤ 0.6932 := by have := log_two_lt_d9; linarith
  have l0 : 0 < log 2 := log_pos (by norm_num)
  have e1 : (d + 1) / 2 * log 2 - 9 / 40 * X ≤ -(X / 5) := by
    have : (d + 1) / 2 * log 2 ≤ d * 0.6932 := by
      calc (d + 1) / 2 * log 2 ≤ d * log 2 := by gcongr; linarith
        _ ≤ _ := by gcongr
    linarith
  refine (exp_le_exp.mpr e1).trans ((exp_neg_le (by linarith)).trans ?_)
  have e4 : 0.09 / (X / 5) ^ 3 = 1406.25 * m ^ 6 / (d * w) ^ 3 := by rw [hX]; field_simp; norm_num
  have e5 : 0.42 * √M ^ 3 * r ^ 3 / d = 0.42 * m ^ 3 / d := by rw [hm]; ring
  rw [e4, e5, div_le_div_iff₀ (by positivity) d0]
  have f2 : m ≤ 0.0665 * w := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith
  have f3 : m ^ 3 ≤ 0.00442 * w * (0.0665 * w) := by
    calc m ^ 3 = m ^ 2 * m := by ring
      _ ≤ _ := by gcongr
  have f4 : w ^ 4 ≤ w ^ 9 := pow_le_pow_right₀ w1 (by norm_num)
  calc 1406.25 * m ^ 6 * d = 1406.25 * m ^ 3 * m ^ 3 * d := by ring
    _ ≤ 1406.25 * m ^ 3 * (0.00442 * w * (0.0665 * w)) * d := by gcongr
    _ = 1406.25 * (0.00442 * 0.0665) * m ^ 3 * w ^ 4 := by rw [dw]; ring
    _ ≤ 0.42 * m ^ 3 * w ^ 9 := by gcongr; norm_num
    _ = 0.42 * m ^ 3 * (d * w) ^ 3 := by rw [dw]; ring

end RTS.AccMainReal
