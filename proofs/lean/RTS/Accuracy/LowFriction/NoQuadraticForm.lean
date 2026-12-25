import RTS.Accuracy.LowFriction.LowFrictionSharp

/-!
# No quadratic form works at frictions up to `√M - √m` (paper: `prop:low-friction`(v) and the text after it)

`ExplSharp.sharp` assumes `m cosh² (γ h / 2) ≤ M`. For `γ ≤ √M - √m` this holds at every step with `h² M ≤ 4` (`cosh_cond`). If `h² M > 4`, then the
step at the curvature `M` has an eigenvalue below `-1` (`four`). So at these frictions no positive definite form works at any step (`no_form`).
-/

open Real

namespace RTS.RevPNoForm

open ExplCircle ExplSharp

theorem cosh_lin {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : (1 - x) * cosh x ≤ 1 := by
  have a : cosh x ≤ exp (x ^ 2 / 2) := cosh_le_exp_half_sq x
  have b : 1 - x ≤ exp (-(x ^ 2 / 2)) := by
    have := one_sub_le_exp_neg (x ^ 2 / 2)
    nlinarith [mul_nonneg x0 (sub_nonneg.mpr x1)]
  calc _ ≤ exp (-(x ^ 2 / 2)) * exp (x ^ 2 / 2) := mul_le_mul b a (cosh_pos x).le (exp_pos _).le
    _ = 1 := by rw [← exp_add]; simp

/-- The condition of `ExplSharp.sharp` at low frictions. -/
theorem cosh_cond {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (M0 : 0 < M) (hγ : γ ≤ √M - √m) (h4 : h ^ 2 * M ≤ 4) :
    m * cosh (γ * h / 2) ^ 2 ≤ M := by
  obtain ⟨r, hr⟩ : ∃ r, r = √m := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = √M := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr m0
  have R0 : 0 < R := by rw [hR]; exact sqrt_pos.mpr M0
  have r2 : r ^ 2 = m := by rw [hr]; exact sq_sqrt m0.le
  have R2 : R ^ 2 = M := by rw [hR]; exact sq_sqrt M0.le
  rw [← hr, ← hR] at hγ
  have hR2 : h * R ≤ 2 := by
    have : (h * R) ^ 2 ≤ 2 ^ 2 := by rw [mul_pow, R2]; linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp this
  obtain ⟨x, hx⟩ : ∃ x, x = γ * h / 2 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have k : r ≤ R * (1 - x) := by
    have : R * x ≤ γ := by
      calc _ = γ * (h * R) / 2 := by rw [hx]; ring
        _ ≤ γ * 2 / 2 := by gcongr
        _ = γ := by ring
    linarith
  have x1 : x < 1 := by
    have : 0 < R * (1 - x) := r0.trans_le k
    linarith [pos_of_mul_pos_right this R0.le]
  have a : r * cosh x ≤ R := by
    calc _ ≤ R * (1 - x) * cosh x := mul_le_mul_of_nonneg_right k (cosh_pos x).le
      _ = R * ((1 - x) * cosh x) := by ring
      _ ≤ R * 1 := mul_le_mul_of_nonneg_left (cosh_lin x0.le x1.le) R0.le
      _ = R := mul_one R
  rw [← hx, ← r2, ← R2, ← mul_pow]
  exact pow_le_pow_left₀ (mul_pos r0 (cosh_pos x)).le a 2

/-- If a positive definite form does not increase at the curvature `l`, then `h² l ≤ 4`. -/
theorem four {γ h l P Q R : ℝ} (h0 : 0 < h) (l0 : 0 < l)
    (pos : ∀ d f : ℝ, d ≠ 0 ∨ f ≠ 0 → 0 < P * d ^ 2 + 2 * Q * d * f + R * f ^ 2)
    (dec : ∀ d f : ℝ, P * (d + h * (1 + exp (-γ * h)) / 2 * (f - h * l * d)) ^ 2 +
          2 * Q * (d + h * (1 + exp (-γ * h)) / 2 * (f - h * l * d)) * (exp (-γ * h) * (f - h * l * d)) +
          R * (exp (-γ * h) * (f - h * l * d)) ^ 2 ≤ P * d ^ 2 + 2 * Q * d * f + R * f ^ 2) : h ^ 2 * l ≤ 4 := by
  by_contra H
  push Not at H
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-γ * h) := ⟨_, rfl⟩
  have c0 : 0 < c := hc ▸ exp_pos _
  rw [← hc] at dec
  obtain ⟨T, hT⟩ : ∃ T, T = (1 + c) * (1 - h ^ 2 * l / 2) := ⟨_, rfl⟩
  have T1 : T < -(1 + c) := by
    have : 0 < (1 + c) * (h ^ 2 * l - 4) := mul_pos (by linarith) (by linarith)
    rw [hT]; linarith
  have D0 : (1 - c) ^ 2 < T ^ 2 - 4 * c := by
    have : 0 < (-T - (1 + c)) * (-T + (1 + c)) := mul_pos (by linarith) (by linarith)
    linarith
  obtain ⟨S, hS⟩ : ∃ S, S = √(T ^ 2 - 4 * c) := ⟨_, rfl⟩
  have S2 : S ^ 2 = T ^ 2 - 4 * c := by rw [hS]; exact sq_sqrt (by linarith [sq_nonneg (1 - c)])
  have S1 : 1 - c < S := by rw [hS]; exact lt_sqrt_of_sq_lt D0
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (T - S) / 2 := ⟨_, rfl⟩
  have μ1 : μ < -1 := by rw [hμ]; linarith
  have root : μ ^ 2 - T * μ + c = 0 := by rw [hμ]; linear_combination S2 / 4
  have k := dec (c - μ) (c * h * l)
  have p := pos (c - μ) (c * h * l) (.inr (by positivity))
  have e2 : c * (c * h * l - h * l * (c - μ)) = μ * (c * h * l) := by ring
  have e1 : (c - μ) + h * (1 + c) / 2 * (c * h * l - h * l * (c - μ)) = μ * (c - μ) := by
    rw [hT] at root; linear_combination root
  rw [e1, e2] at k
  have q : 0 < (μ ^ 2 - 1) * (P * (c - μ) ^ 2 + 2 * Q * (c - μ) * (c * h * l) + R * (c * h * l) ^ 2) := by
    refine mul_pos ?_ p
    have : 0 < (-μ - 1) * (-μ + 1) := mul_pos (by linarith) (by linarith)
    linarith
  linarith

/-- The gap is negative at every step for `γ ≤ √M - √m`, also if `γ = √M - √m`. -/
theorem gap_neg {γ h m M : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (M0 : 0 < M) (hγ : γ ≤ √M - √m) : gap γ h m M < 0 := by
  obtain ⟨g, hg⟩ : ∃ g, g = √(m * M) := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; positivity
  have δ : (√M - √m) ^ 2 = m + M - 2 * g := by
    rw [hg, sqrt_mul m0.le]
    linear_combination sq_sqrt m0.le + sq_sqrt M0.le
  obtain ⟨x, hx⟩ : ∃ x, x = γ * h / 2 := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; positivity
  have t0 : 0 ≤ tanh x := by rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr x0.le) (cosh_pos x).le
  have t1 : tanh x ≤ x := by
    have th := RateSharp.tanh_bound (x := x) x0.le
    rw [tanh_q, div_le_iff₀ (by positivity)]; exact th
  have t2 : tanh x ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ t0 t1 2
  have k : 2 * g / cosh x < 2 * g := div_lt_self (by positivity) (one_lt_cosh.mpr x0.ne')
  have k2 : 2 * g / cosh x * h ^ 2 < 2 * g * h ^ 2 := mul_lt_mul_of_pos_right k (by positivity)
  have e : 4 * x ^ 2 = γ ^ 2 * h ^ 2 := by rw [hx]; ring
  have e2 : (m + M - 2 * g / cosh x) * h ^ 2 = (m + M) * h ^ 2 - 2 * g / cosh x * h ^ 2 := by ring
  have a : γ ^ 2 ≤ m + M - 2 * g := by rw [← δ]; exact pow_le_pow_left₀ γ0.le hγ 2
  have a2 : γ ^ 2 * h ^ 2 ≤ (m + M - 2 * g) * h ^ 2 := mul_le_mul_of_nonneg_right a (by positivity)
  rw [gap, ← hx, ← hg, e2]; linarith

/-- **At frictions up to `√M - √m` no quadratic form works, at any step.** `d` is the difference of the midpoints and `f` the difference of the
velocities of two copies with exact gradients and the same refresh vector, for the targets `L = l x² / 2` on `ℝ` with `l = m` and `l = M`. -/
theorem no_form {γ h m M P Q R : ℝ} (γ0 : 0 < γ) (h0 : 0 < h) (m0 : 0 < m) (M0 : 0 < M) (hγ : γ ≤ √M - √m)
    (pos : ∀ d f : ℝ, d ≠ 0 ∨ f ≠ 0 → 0 < P * d ^ 2 + 2 * Q * d * f + R * f ^ 2) :
    ¬ ∀ l ∈ ({m, M} : Set ℝ), ∀ d f : ℝ,
      P * (d + h * (1 + exp (-γ * h)) / 2 * (f - h * l * d)) ^ 2 +
          2 * Q * (d + h * (1 + exp (-γ * h)) / 2 * (f - h * l * d)) * (exp (-γ * h) * (f - h * l * d)) +
          R * (exp (-γ * h) * (f - h * l * d)) ^ 2 ≤ P * d ^ 2 + 2 * Q * d * f + R * f ^ 2 := fun dec =>
  absurd (sharp γ0 h0 m0 (cosh_cond γ0 h0 m0 M0 hγ (four h0 M0 pos (dec M (by simp)))) pos dec) (not_le.mpr (gap_neg γ0 h0 m0 M0 hγ))

end RTS.RevPNoForm
