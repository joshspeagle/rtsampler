import Mathlib

/-!
# The exact kick in its midpoint variables (paper: `thm:product`)

With `τ = tanh (δ/2)` and `b = tanh β` for the mid rapidity `β`, the kick multiplies the velocity by
`(1 - bτ)/(1 + bτ)`, adds `2τ/(1 + bτ)` along the score, and contributes `2 artanh (bτ)` to the energy error.
-/

open Real

namespace RTS.KickMid

/-- `tanh` of half the rapidity. -/
theorem tanh_half (δ : ℝ) : cosh δ = (1 + tanh (δ / 2) ^ 2) / (1 - tanh (δ / 2) ^ 2) ∧
    sinh δ = 2 * tanh (δ / 2) / (1 - tanh (δ / 2) ^ 2) ∧ 0 < 1 - tanh (δ / 2) ^ 2 := by
  have h := cosh_pos (δ / 2)
  have e := cosh_sq (δ / 2)
  have d : 1 - tanh (δ / 2) ^ 2 = 1 / cosh (δ / 2) ^ 2 := by
    rw [tanh_eq_sinh_div_cosh]; field_simp; linarith
  have c : cosh δ = cosh (δ / 2) ^ 2 + sinh (δ / 2) ^ 2 := by rw [← cosh_two_mul]; ring_nf
  have s : sinh δ = 2 * sinh (δ / 2) * cosh (δ / 2) := by rw [← sinh_two_mul]; ring_nf
  refine ⟨?_, ?_, by rw [d]; positivity⟩
  · rw [d, c, tanh_eq_sinh_div_cosh]; field_simp
  · rw [d, s, tanh_eq_sinh_div_cosh]; field_simp

/-- The kick with cosine `a` against the axis, in the variables `τ` and `b`. -/
theorem kick_mid {τ b : ℝ} (hτ : |τ| < 1) (hb : |b| ≤ 1) :
    let c := (1 + τ ^ 2) / (1 - τ ^ 2)
    let s := 2 * τ / (1 - τ ^ 2)
    let a := (b - τ) / (1 - b * τ)
    0 < 1 - b * τ ∧ 0 < 1 + b * τ ∧ c + a * s = (1 + b * τ) / (1 - b * τ) ∧
      (s + a * (c - 1)) / (c + a * s) = 2 * τ / (1 + b * τ) := by
  have h : |b * τ| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans_lt hτ
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  have h3 : 0 < 1 - τ ^ 2 := by nlinarith [(sq_lt_one_iff_abs_lt_one τ).mpr hτ]
  have p1 : 0 < 1 - b * τ := by linarith
  have p2 : 0 < 1 + b * τ := by linarith
  have e : (1 + τ ^ 2) / (1 - τ ^ 2) + (b - τ) / (1 - b * τ) * (2 * τ / (1 - τ ^ 2)) =
      (1 + b * τ) / (1 - b * τ) := by
    have n1 := p1.ne'
    have n3 := h3.ne'
    rw [div_mul_div_comm, div_add_div _ _ n3 (mul_ne_zero n1 n3), div_eq_div_iff (mul_ne_zero n3 (mul_ne_zero n1 n3)) n1]
    ring
  refine ⟨p1, p2, e, ?_⟩
  have n1 := p1.ne'
  have n2 := p2.ne'
  have n3 := h3.ne'
  have f : 2 * τ / (1 - τ ^ 2) + (b - τ) / (1 - b * τ) * ((1 + τ ^ 2) / (1 - τ ^ 2) - 1) =
      2 * τ / (1 - b * τ) := by
    rw [div_sub_one n3, div_mul_div_comm, div_add_div _ _ n3 (mul_ne_zero n1 n3),
      div_eq_div_iff (mul_ne_zero n3 (mul_ne_zero n1 n3)) n1]
    ring
  rw [e, f, div_div_div_cancel_right₀ n1]

/-- The inverse change of variable: `b = (a + τ)/(1 + a τ)`. -/
theorem mid_of {τ a : ℝ} (hτ : |τ| < 1) (ha : |a| ≤ 1) :
    let b := (a + τ) / (1 + a * τ)
    |b| ≤ 1 ∧ a = (b - τ) / (1 - b * τ) := by
  have h : |a * τ| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans_lt hτ
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  obtain ⟨a1, a2⟩ := abs_le.mp ha
  obtain ⟨t1, t2⟩ := abs_lt.mp hτ
  have h3 : 0 < 1 - τ ^ 2 := by nlinarith [(sq_lt_one_iff_abs_lt_one τ).mpr hτ]
  have p : 0 < 1 + a * τ := by linarith
  refine ⟨?_, ?_⟩
  · rw [abs_div, abs_of_pos p, div_le_one p, abs_le]
    constructor <;> nlinarith
  · have q : 1 - (a + τ) / (1 + a * τ) * τ = (1 - τ ^ 2) / (1 + a * τ) := by field_simp; ring
    rw [q]; field_simp; ring

/-- `|log((1+y)/(1-y)) - 2y - (2/3) y³| ≤ y⁴` for small `y`. -/
theorem log_quot {y : ℝ} (hy : |y| ≤ 1 / 2) :
    |log ((1 + y) / (1 - y)) - 2 * y - 2 / 3 * y ^ 3| ≤ 4 * |y| ^ 5 := by
  have y1 : |y| < 1 := by linarith
  obtain ⟨l, u⟩ := abs_lt.mp y1
  have a := abs_log_sub_add_sum_range_le y1 4
  have b := abs_log_sub_add_sum_range_le (x := -y) (by rwa [abs_neg]) 4
  rw [log_div (by linarith) (by linarith)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, abs_neg] at a b
  have d : |y| ^ (4 + 1) / (1 - |y|) ≤ 2 * |y| ^ 5 := by
    rw [div_le_iff₀ (by linarith)]
    have := pow_nonneg (abs_nonneg y) 5
    calc |y| ^ (4 + 1) = |y| ^ 5 * 1 := by ring
      _ ≤ |y| ^ 5 * (2 * (1 - |y|)) := by gcongr; linarith
      _ = _ := by ring
  rw [show 1 - -y = 1 + y by ring] at b
  have a' := abs_le.mp (a.trans d)
  have b' := abs_le.mp (b.trans d)
  norm_num at a' b'
  rw [abs_le]
  constructor <;> nlinarith [a'.1, a'.2, b'.1, b'.2]

/-- `δ = 2 artanh τ` against `2 τ + (2/3) τ³`. -/
theorem delta_of (δ : ℝ) (h : |tanh (δ / 2)| ≤ 1 / 2) :
    |δ - 2 * tanh (δ / 2) - 2 / 3 * tanh (δ / 2) ^ 3| ≤ 4 * |tanh (δ / 2)| ^ 5 := by
  have e : log ((1 + tanh (δ / 2)) / (1 - tanh (δ / 2))) = δ := by
    have c := cosh_pos (δ / 2)
    have : (1 + tanh (δ / 2)) / (1 - tanh (δ / 2)) = exp δ := by
      have e1 : 1 + tanh (δ / 2) = exp (δ / 2) / cosh (δ / 2) := by
        rw [tanh_eq_sinh_div_cosh, ← cosh_add_sinh]; field_simp
      have e2 : 1 - tanh (δ / 2) = exp (-(δ / 2)) / cosh (δ / 2) := by
        rw [tanh_eq_sinh_div_cosh, ← cosh_sub_sinh]; field_simp
      rw [e1, e2, div_div_div_cancel_right₀ c.ne', ← exp_sub]; ring_nf
    rw [this, log_exp]
  have := log_quot h
  rwa [e] at this

/-- **The coupling part of the energy error.** `2 artanh (bτ) - δ b (1-τ²)/(1-b²τ²) = (4/3) b τ³ (1-b²)`
up to `40 |b| |τ|⁵`. -/
theorem coupling {δ b : ℝ} (h : |tanh (δ / 2)| ≤ 1 / 2) (hb : |b| ≤ 1) :
    let τ := tanh (δ / 2)
    |log ((1 + b * τ) / (1 - b * τ)) - δ * (b * (1 - τ ^ 2) / (1 - b ^ 2 * τ ^ 2)) -
      4 / 3 * b * τ ^ 3 * (1 - b ^ 2)| ≤ 40 * (|b| * |τ| ^ 5) := by
  intro τ
  have hτ : |τ| ≤ 1 / 2 := h
  have y : |b * τ| ≤ 1 / 2 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans hτ
  have a := log_quot y
  have d := delta_of δ h
  change |δ - 2 * τ - 2 / 3 * τ ^ 3| ≤ 4 * |τ| ^ 5 at d
  have t2 : τ ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg τ]
  have b2 : b ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  have bt : b ^ 2 * τ ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg τ, sq_nonneg b]
  have D : 0 < 1 - b ^ 2 * τ ^ 2 := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - τ ^ 2) / (1 - b ^ 2 * τ ^ 2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) D.le
  have r1 : r ≤ 1 := by rw [hr, div_le_one D]; nlinarith [sq_nonneg τ]
  -- the rational part
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * (b * τ) + 2 / 3 * (b * τ) ^ 3 - (2 * τ + 2 / 3 * τ ^ 3) * (b * r) -
      4 / 3 * b * τ ^ 3 * (1 - b ^ 2) := ⟨_, rfl⟩
  have eR : R = b * τ ^ 5 * ((2 / 3 + 4 / 3 * b ^ 2 - 2 * b ^ 4) / (1 - b ^ 2 * τ ^ 2)) := by
    rw [hR, hr]; field_simp; ring
  have bR : |R| ≤ 8 * (|b| * |τ| ^ 5) := by
    rw [eR, abs_mul, abs_mul, abs_pow]
    have : |(2 / 3 + 4 / 3 * b ^ 2 - 2 * b ^ 4) / (1 - b ^ 2 * τ ^ 2)| ≤ 8 := by
      rw [abs_div, abs_of_pos D, div_le_iff₀ D, abs_le]
      have b4 : b ^ 4 ≤ 1 := by nlinarith [sq_nonneg (b ^ 2), sq_nonneg b]
      have b40 : 0 ≤ b ^ 4 := by positivity
      constructor <;> nlinarith [sq_nonneg b]
    calc _ ≤ |b| * |τ| ^ 5 * 8 := by gcongr
      _ = _ := by ring
  have e : log ((1 + b * τ) / (1 - b * τ)) - δ * (b * (1 - τ ^ 2) / (1 - b ^ 2 * τ ^ 2)) -
      4 / 3 * b * τ ^ 3 * (1 - b ^ 2) = (log ((1 + b * τ) / (1 - b * τ)) - 2 * (b * τ) - 2 / 3 * (b * τ) ^ 3) -
        (δ - 2 * τ - 2 / 3 * τ ^ 3) * (b * r) + R := by rw [hR, hr]; ring
  rw [e]
  have p1 : |b * τ| ^ 5 ≤ |b| * |τ| ^ 5 := by
    rw [abs_mul, mul_pow]
    gcongr
    calc |b| ^ 5 = |b| ^ 4 * |b| := by ring
      _ ≤ 1 * |b| := by gcongr; exact pow_le_one₀ (abs_nonneg _) hb
      _ = |b| := one_mul _
  have p2 : |(δ - 2 * τ - 2 / 3 * τ ^ 3) * (b * r)| ≤ 4 * |τ| ^ 5 * |b| := by
    rw [abs_mul, abs_mul, abs_of_nonneg r0]
    gcongr
    exact mul_le_of_le_one_right (abs_nonneg _) r1
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) bR).trans ?_)
  have := mul_nonneg (abs_nonneg b) (pow_nonneg (abs_nonneg τ) 5)
  nlinarith

end RTS.KickMid
