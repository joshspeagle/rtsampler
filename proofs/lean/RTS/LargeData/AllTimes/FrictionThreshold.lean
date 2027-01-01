import RTS.LargeData.AllTimes.LongLangevinDefinitions

/-!
# The friction condition in numbers (paper: text after `thm:strong`, and `eq:s-friction`)

The condition is `γ ≥ thr m M = min{3 √M max{(κ - 1)^{1/3}, κ - 1}, 2 M/√m}` with `κ = M/m`.

* `thr_eq`: the form of the main paper, `√M min{3 max{(κ - 1)^{1/3}, κ - 1}, 2 √κ}`.
* `thr_of_ratio`: for `κ ≥ 1.6` the second number is the smaller one, and the condition is `γ ≥ 2 √(κ M)`.
* `unit_friction`: for `γ = 1` and `m = 1` the condition is `(κ - 1) κ^{3/2} ≤ 1/27`. It holds for `κ ≤ 1.035` and fails for `κ ≥ 1.0352`. The largest
  `κ` that is allowed lies between these two numbers.
-/

open Real

namespace RTS.FrictionThreshold

open LngDefs

variable {m M κ : ℝ}

theorem second_eq (m0 : 0 < m) (M0 : 0 ≤ M) : 2 * M / √m = √M * (2 * √(M / m)) := by
  rw [sqrt_div M0, div_eq_iff (sqrt_pos.mpr m0).ne']
  have := sq_sqrt M0
  have h := (sqrt_pos.mpr m0).ne'
  field_simp; linarith

/-- **The threshold in the form of the main paper.** -/
theorem thr_eq (m0 : 0 < m) (M0 : 0 ≤ M) :
    thr m M = √M * min (3 * max ((M / m - 1) ^ (1 / 3 : ℝ)) (M / m - 1)) (2 * √(M / m)) := by
  rw [thr, thrL, second_eq m0 M0, mul_min_of_nonneg _ _ (sqrt_nonneg M)]; ring_nf

/-- The cube of the third root. -/
theorem root_cube {x : ℝ} (h : 0 ≤ x) : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by rw [← rpow_natCast, ← rpow_mul h]; norm_num

/-- **For `κ ≥ 1.6` the second number in the friction condition is the smaller one**, and the condition is `γ ≥ 2 √(κ M)`. -/
theorem thr_of_ratio (m0 : 0 < m) (h : 1.6 ≤ M / m) : 2 * M / √m < thrL m M ∧ thr m M = 2 * √(M / m * M) := by
  have M0 : 0 < M := by rw [le_div_iff₀ m0] at h; exact lt_of_lt_of_le (by positivity) h
  have key : 2 * √(M / m) < 3 * max ((M / m - 1) ^ (1 / 3 : ℝ)) (M / m - 1) := by
    generalize M / m = κ at h ⊢
    have r0 := sqrt_nonneg κ
    have r2 := sq_sqrt (by linarith : 0 ≤ κ)
    rcases le_total κ 2 with h2 | h2
    · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      have y0 : 0 ≤ (κ - 1) ^ (1 / 3 : ℝ) := rpow_nonneg (by linarith) _
      have y3 := root_cube (by linarith : 0 ≤ κ - 1)
      refine lt_of_pow_lt_pow_left₀ 6 (by positivity) ?_
      calc (2 * √κ) ^ 6 = 64 * (√κ ^ 2) ^ 3 := by ring
        _ = 64 * κ ^ 3 := by rw [r2]
        _ < 729 * (κ - 1) ^ 2 := by 
            have p := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h2)
            nlinarith [mul_nonneg p (by linarith : 0 ≤ κ)]
        _ = 729 * (((κ - 1) ^ (1 / 3 : ℝ)) ^ 3) ^ 2 := by rw [y3]
        _ = _ := by ring
    · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
      nlinarith
  have lt : 2 * M / √m < thrL m M := by
    rw [second_eq m0 M0.le, thrL, mul_comm 3 √M, mul_assoc]
    exact mul_lt_mul_of_pos_left key (sqrt_pos.mpr M0)
  refine ⟨lt, ?_⟩
  rw [thr, min_eq_right lt.le, second_eq m0 M0.le, sqrt_mul (by positivity)]; ring

/-- **The friction condition at `γ = 1` and `m = 1`**, where the widest direction of a normal target has the variance one. The condition is
`(κ - 1) κ^{3/2} ≤ 1/27`. It holds for `1 ≤ κ ≤ 1.035`, and it implies `κ < 1.0352`. -/
theorem unit_friction (h : 1 ≤ κ) :
    (thr 1 κ ≤ 1 ↔ (κ - 1) * κ ^ (3 / 2 : ℝ) ≤ 1 / 27) ∧ (κ ≤ 1.035 → thr 1 κ ≤ 1) ∧ (thr 1 κ ≤ 1 → κ < 1.0352) := by
  have r1 : 1 ≤ √κ := one_le_sqrt.mpr h
  have r2 := sq_sqrt (by linarith : 0 ≤ κ)
  have r3 : κ ^ (3 / 2 : ℝ) = √κ ^ 3 := by rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
  have iff : thr 1 κ ≤ 1 ↔ (κ - 1) * κ ^ (3 / 2 : ℝ) ≤ 1 / 27 := by
    have y0 : 0 ≤ (κ - 1) ^ (1 / 3 : ℝ) := rpow_nonneg (by linarith) _
    have y3 := root_cube (by linarith : 0 ≤ κ - 1)
    rw [thr, min_le_iff, thrL, sqrt_one, div_one, div_one, r3]
    generalize (κ - 1) ^ (1 / 3 : ℝ) = y at y0 y3 ⊢
    have cube : (κ - 1) * √κ ^ 3 ≤ 1 / 27 ↔ 3 * √κ * y ≤ 1 := by
      rw [← pow_le_one_iff_of_nonneg (by positivity : 0 ≤ 3 * √κ * y) (three_ne_zero), ← y3]
      constructor <;> intro k <;> nlinarith
    rw [cube]
    constructor
    · rintro (k | k)
      · exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans k
      · linarith
    · intro k
      have y1 : y ≤ 1 := by nlinarith
      left
      rwa [max_eq_left]
      rw [← y3]; exact pow_le_of_le_one y0 y1 three_ne_zero
  have sq : ((κ - 1) * κ ^ (3 / 2 : ℝ)) ^ 2 = (κ - 1) ^ 2 * κ ^ 3 := by 
    rw [r3]; calc _ = (κ - 1) ^ 2 * (√κ ^ 2) ^ 3 := by ring
      _ = _ := by rw [r2]
  refine ⟨iff, fun k => iff.mpr ?_, fun k => ?_⟩
  · refine le_of_sq_le_sq ?_ (by norm_num)
    rw [sq]
    calc (κ - 1) ^ 2 * κ ^ 3 ≤ (1.035 - 1) ^ 2 * 1.035 ^ 3 := by gcongr
      _ ≤ _ := by norm_num
  · by_contra c
    push Not at c
    have k1 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (iff.mp k) 2
    rw [sq] at k1
    have : (1.0352 - 1) ^ 2 * 1.0352 ^ 3 ≤ (κ - 1) ^ 2 * κ ^ 3 := by gcongr
    norm_num at this k1
    linarith

end RTS.FrictionThreshold
