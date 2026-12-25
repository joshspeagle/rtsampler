import Mathlib

/-!
# The second moment of a sum from the covariances of its terms (paper: `cor:ld-cost`)

`T i n` is the mean of the product of the terms `i` and `i + n` of a random sequence, and `A n` is the same number for the stationary sequence. If the covariances `A n` decrease
like `q ^ n` and the start is forgotten like `q ^ i`, the second moment of the sum of the first `k` terms is `k` times one number, up to an error that does not depend on `k`.

* `sum_bound`: this statement with the error `4 c / (1 - q)²`.
* `gap_sq`: `1 / (1 - √(1 - r))² ≤ 4 / r²`.
* `rate_unique`: the number is the only possible rate.
-/

open Finset Real Filter Topology

namespace RTS.BigCostSum

/-- **The second moment of a sum.** `V k` is the second moment of the sum of the first `k` terms, written as a recursion. The bound of the error does not depend on `k`. -/
theorem sum_bound {T : ℕ → ℕ → ℝ} {A V : ℕ → ℝ} {c q : ℝ} (c0 : 0 ≤ c) (q0 : 0 ≤ q) (q1 : q < 1) (hA : ∀ n, |A n| ≤ c * q ^ n)
    (hT : ∀ i n, |T i n - A n| ≤ c * q ^ (i + n)) (V0 : V 0 = 0) (hV : ∀ k, V (k + 1) = V k + (T k 0 + 2 * ∑ i ∈ range k, T i (k - i))) (k : ℕ) :
    |V k - k * (A 0 + 2 * ∑' n, A (n + 1))| ≤ 4 * c / (1 - q) ^ 2 := by
  have p0 : 0 < 1 - q := by linarith
  have geo : Summable fun n : ℕ => c * q ^ n := (summable_geometric_of_lt_one q0 q1).mul_left c
  have sA : Summable A := Summable.of_norm_bounded geo hA
  have sA1 : Summable fun n => A (n + 1) := (summable_nat_add_iff 1).mpr sA
  obtain ⟨R, hR⟩ : ∃ R, R = A 0 + 2 * ∑' n, A (n + 1) := ⟨_, rfl⟩
  rw [← hR]
  -- one step
  have step : ∀ k : ℕ, |V (k + 1) - V k - R| ≤ c * q ^ k * ((1 + q) / (1 - q) + 2 * k) := fun k => by
    have e1 : ∑ i ∈ range k, A (k - i) = ∑ n ∈ range k, A (n + 1) := by
      rw [← sum_range_reflect (fun n => A (n + 1)) k]
      refine sum_congr rfl fun i hi => ?_
      have := mem_range.mp hi
      congr 1; omega
    have e2 : ∑' n, A (n + 1) = ∑ n ∈ range k, A (n + 1) + ∑' n, A (n + k + 1) := (sA1.sum_add_tsum_nat_add k).symm
    have b1 : |∑ i ∈ range k, (T i (k - i) - A (k - i))| ≤ k * (c * q ^ k) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i ∈ range k, |T i (k - i) - A (k - i)| ≤ ∑ _i ∈ range k, c * q ^ k := sum_le_sum fun i hi => by
            have h := hT i (k - i)
            rwa [Nat.add_sub_cancel' (mem_range.mp hi).le] at h
        _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
    have b2 : |∑' n, A (n + k + 1)| ≤ c * q ^ (k + 1) / (1 - q) := by
      have s : HasSum (fun n : ℕ => c * q ^ (k + 1) * q ^ n) (c * q ^ (k + 1) * (1 - q)⁻¹) := (hasSum_geometric_of_lt_one q0 q1).mul_left _
      have := tsum_of_norm_bounded (f := fun n => A (n + k + 1)) s fun n => by
        rw [norm_eq_abs]
        refine (hA (n + k + 1)).trans (le_of_eq ?_)
        rw [add_assoc, pow_add]; ring
      rwa [norm_eq_abs, ← div_eq_mul_inv] at this
    have b3 := hT k 0
    rw [add_zero] at b3
    have e3 : V (k + 1) - V k - R = (T k 0 - A 0) + 2 * ∑ i ∈ range k, (T i (k - i) - A (k - i)) - 2 * ∑' n, A (n + k + 1) := by
      rw [hV, hR, e2, sum_sub_distrib, e1]; ring
    have e4 : c * q ^ k * ((1 + q) / (1 - q) + 2 * k) = c * q ^ k + 2 * (k * (c * q ^ k)) + 2 * (c * q ^ (k + 1) / (1 - q)) := by
      field_simp; ring
    rw [e3, e4]
    have t1 := abs_le.mp b1
    have t2 := abs_le.mp b2
    have t3 := abs_le.mp b3
    rw [abs_le]; constructor <;> linarith
  -- the errors of the steps have a finite sum
  have ind : ∀ k : ℕ, |V k - k * R| + c * q ^ k * ((1 + 3 * q) / (1 - q) ^ 2 + 2 * k / (1 - q)) ≤ c * ((1 + 3 * q) / (1 - q) ^ 2) := fun k => by
    induction k with
    | zero => simp [V0]
    | succ k ih =>
      have e : c * q ^ k * ((1 + 3 * q) / (1 - q) ^ 2 + 2 * k / (1 - q)) - c * q ^ (k + 1) * ((1 + 3 * q) / (1 - q) ^ 2 + 2 * (k + 1 : ℕ) / (1 - q)) =
          c * q ^ k * ((1 + q) / (1 - q) + 2 * k) := by push_cast; field_simp; ring
      have t : |V (k + 1) - (k + 1 : ℕ) * R| ≤ |V k - k * R| + |V (k + 1) - V k - R| := by
        have : V (k + 1) - (k + 1 : ℕ) * R = (V k - k * R) + (V (k + 1) - V k - R) := by push_cast; ring
        rw [this]; exact abs_add_le _ _
      linarith [step k]
  have rest : 0 ≤ c * q ^ k * ((1 + 3 * q) / (1 - q) ^ 2 + 2 * k / (1 - q)) := by positivity
  have last : c * ((1 + 3 * q) / (1 - q) ^ 2) ≤ 4 * c / (1 - q) ^ 2 := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    have := mul_le_mul_of_nonneg_left q1.le c0
    linarith
  linarith [ind k]

/-- The decay `q = √(1 - r)` of the covariances for the rate `r` of the mean squares. -/
theorem gap_sq {r : ℝ} (r0 : 0 < r) (r1 : r ≤ 1) : 0 ≤ √(1 - r) ∧ √(1 - r) < 1 ∧ √(1 - r) ^ 2 = 1 - r ∧ 1 / (1 - √(1 - r)) ^ 2 ≤ 4 / r ^ 2 := by
  have e : √(1 - r) ^ 2 = 1 - r := sq_sqrt (by linarith)
  have a : 0 ≤ √(1 - r) := sqrt_nonneg _
  have b : √(1 - r) < 1 := by nlinarith
  refine ⟨a, b, e, ?_⟩
  have c : r / 2 ≤ 1 - √(1 - r) := by nlinarith
  rw [div_le_div_iff₀ (by have : 0 < 1 - √(1 - r) := by linarith
                          positivity) (by positivity)]
  nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ r / 2) c]

/-- **The rate is unique.** If `V k` is close to `k R` up to a bounded error, and `V k / k` tends to `R'`, then `R = R'`. -/
theorem rate_unique {V : ℕ → ℝ} {R R' C C' : ℝ} (h : ∀ k : ℕ, |V k - k * R| ≤ C) (h' : ∀ k : ℕ, 0 < k → |V k / k - R'| ≤ C' / √k) : R = R' := by
  have t1 : Tendsto (fun k : ℕ => V k / k) atTop (𝓝 R) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun k => norm_nonneg _) ?_ (tendsto_const_div_atTop_nhds_zero_nat C)
    filter_upwards [eventually_gt_atTop 0] with k hk
    have k0 : (0 : ℝ) < k := by exact_mod_cast hk
    rw [norm_eq_abs, le_div_iff₀ k0, ← abs_of_pos k0, ← abs_mul, abs_of_pos k0]
    refine le_of_eq_of_le ?_ (h k)
    congr 1; field_simp
  have t2 : Tendsto (fun k : ℕ => V k / k) atTop (𝓝 R') := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun k => norm_nonneg _) ?_ (g := fun k : ℕ => C' / √k) ?_
    · filter_upwards [eventually_gt_atTop 0] with k hk
      exact h' k hk
    · exact (tendsto_const_nhds (x := C')).div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  exact tendsto_nhds_unique t1 t2

end RTS.BigCostSum
