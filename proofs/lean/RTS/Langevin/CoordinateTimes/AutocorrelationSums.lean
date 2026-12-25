import RTS.Concentration.Coordinates.LimitChainToLangevin

/-!
# Sums of autocorrelations (paper: `thm:chain-times`)

Elementary facts about sequences `r` with `|r_k| ≤ C θ^k`, `θ < 1`, and `r_0 = 1`. `tsum_close` compares the sums of two such
sequences whose first terms are close. `double_sum` writes `∑_{i,j<K} c_{ij}` for a symmetric array `c_{i,i+k} = V r_k` as `V`
times the sum of the partial sums `P_m = 1 + 2 ∑_{k=1}^m r_k`, `m < K`, and `cesaro` compares the mean of the `P_m` with their
limit `1 + 2 ∑_{k≥1} r_k`. `var_mean` is the consequence for the variance of the mean of `K` records.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset

set_option linter.unusedSectionVars false

namespace RTS.IatMean

open LangevinLimit

variable {r r' : ℕ → ℝ} {C θ : ℝ}

theorem summable_of (h1 : θ < 1) (h0 : 0 ≤ θ) (hr : ∀ k, |r k| ≤ C * θ ^ k) : Summable r :=
  .of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_left C) hr

theorem shift_bound (hr : ∀ k, |r k| ≤ C * θ ^ k) (k : ℕ) : |r (k + 1)| ≤ C * θ * θ ^ k :=
  (hr (k + 1)).trans_eq (by ring)

/-- The remainder of the series. -/
theorem rest (h1 : θ < 1) (h0 : 0 ≤ θ) (hr : ∀ k, |r k| ≤ C * θ ^ k) (n : ℕ) :
    |∑ k ∈ range n, r k - ∑' k, r k| ≤ C * θ ^ n / (1 - θ) :=
  norm_sub_le_of_geometric_bound_of_hasSum h1 hr (summable_of h1 h0 hr).hasSum n

/-- **Sums of two sequences with the same geometric bound** are close if finitely many terms are close. -/
theorem tsum_close (h1 : θ < 1) (h0 : 0 ≤ θ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ r r' : ℕ → ℝ, (∀ k, |r k| ≤ C * θ ^ k) → (∀ k, |r' k| ≤ C * θ ^ k) → (∀ k < n, |r k - r' k| ≤ δ) →
      |∑' k, r k - ∑' k, r' k| ≤ ε := by
  have t1 : 0 < 1 - θ := by linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε * (1 - θ) / (4 * (C + 1)) by positivity) h1
  refine ⟨n, ε / (2 * (n + 1)), by positivity, fun r r' hr hr' cl => ?_⟩
  have a := rest h1 h0 hr n
  have b := rest h1 h0 hr' n
  have c : |∑ k ∈ range n, r k - ∑ k ∈ range n, r' k| ≤ ε / 2 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k hk => cl k (mem_range.mp hk)).trans ?_)
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have e : C * θ ^ n / (1 - θ) ≤ ε / 4 := by
    rw [div_le_iff₀ t1]
    calc C * θ ^ n ≤ (C + 1) * (ε * (1 - θ) / (4 * (C + 1))) := mul_le_mul (by linarith) hn.le (by positivity) (by positivity)
      _ = _ := by field_simp
  have d : ∑' k, r k - ∑' k, r' k = -(∑ k ∈ range n, r k - ∑' k, r k) + (∑ k ∈ range n, r k - ∑ k ∈ range n, r' k) +
      (∑ k ∈ range n, r' k - ∑' k, r' k) := by ring
  rw [d]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_neg]
  linarith

/-- The integrated autocorrelation times of two sequences. -/
theorem iat_close (h1 : θ < 1) (h0 : 0 ≤ θ) (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ∃ δ : ℝ, 0 < δ ∧
    ∀ r r' : ℕ → ℝ, (∀ k, |r k| ≤ C * θ ^ k) → (∀ k, |r' k| ≤ C * θ ^ k) → (∀ k < n, |r k - r' k| ≤ δ) →
      |iat r - iat r'| ≤ ε := by
  obtain ⟨n, δ, δ0, H⟩ := tsum_close h1 h0 (mul_nonneg hC h0) (show 0 < ε / 2 by positivity)
  refine ⟨n + 1, δ, δ0, fun r r' hr hr' cl => ?_⟩
  have k := H _ _ (shift_bound hr) (shift_bound hr') fun k hk => cl (k + 1) (by omega)
  have e : iat r - iat r' = 2 * (∑' k, r (k + 1) - ∑' k, r' (k + 1)) := by unfold iat; ring
  rw [e, abs_mul, abs_two]
  linarith

/-- **The double sum of a symmetric stationary array.** -/
theorem double_sum {c : ℕ → ℕ → ℝ} {V : ℝ} (sym : ∀ i j, c i j = c j i) (st : ∀ i k, c i (i + k) = V * r k)
    (r0 : r 0 = 1) (K : ℕ) :
    ∑ i ∈ range K, ∑ j ∈ range K, c i j = V * ∑ m ∈ range K, (1 + 2 * ∑ k ∈ range m, r (k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have e1 : ∑ i ∈ range K, c i K = V * ∑ k ∈ range K, r (k + 1) := by
      rw [mul_sum, ← sum_range_reflect (fun k => V * r (k + 1)) K]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.mp hi
      have : K = i + (K - 1 - i + 1) := by omega
      conv_lhs => rw [this]
      rw [st]
    have e2 : ∑ j ∈ range K, c K j = V * ∑ k ∈ range K, r (k + 1) := by
      rw [← e1]; exact sum_congr rfl fun j _ => sym _ _
    have e3 : c K K = V := by have := st K 0; rwa [add_zero, r0, mul_one] at this
    have e4 : ∑ i ∈ range (K + 1), ∑ j ∈ range (K + 1), c i j =
        ∑ i ∈ range K, ∑ j ∈ range K, c i j + ∑ i ∈ range K, c i K + (∑ j ∈ range K, c K j + c K K) := by
      rw [sum_range_succ, sum_range_succ (fun j => c K j)]
      simp only [sum_range_succ (fun j => c _ j), sum_add_distrib]
    rw [e4, ih, e1, e2, e3, sum_range_succ (fun m => 1 + 2 * ∑ k ∈ range m, r (k + 1))]
    ring

/-- **The mean of the partial sums** is close to the integrated autocorrelation time. -/
theorem cesaro (h1 : θ < 1) (h0 : 0 ≤ θ) (hC : 0 ≤ C) (hr : ∀ k, |r k| ≤ C * θ ^ k) {K : ℕ} (hK : K ≠ 0) :
    |(∑ m ∈ range K, (1 + 2 * ∑ k ∈ range m, r (k + 1))) / K - iat r| ≤ 2 * C / (1 - θ) ^ 2 / K := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  have t1 : 0 < 1 - θ := by linarith
  have e : (∑ m ∈ range K, (1 + 2 * ∑ k ∈ range m, r (k + 1))) / K - iat r =
      (∑ m ∈ range K, 2 * (∑ k ∈ range m, r (k + 1) - ∑' k, r (k + 1))) / K := by
    rw [div_sub' K0.ne']
    congr 1
    rw [← mul_sum, sum_sub_distrib, sum_add_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, ← mul_sum]
    unfold iat; ring
  rw [e, abs_div, abs_of_pos K0]
  refine div_le_div_of_nonneg_right ?_ K0.le
  have g : ∑ m ∈ range K, θ ^ m ≤ 1 / (1 - θ) := by
    rw [one_div, ← tsum_geometric_of_lt_one h0 h1]
    exact (summable_geometric_of_lt_one h0 h1).sum_le_tsum _ fun _ _ => by positivity
  calc _ ≤ ∑ m ∈ range K, 2 * C / (1 - θ) * θ ^ m := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
        have a := rest h1 h0 (shift_bound hr) m
        rw [abs_mul, abs_two]
        refine (mul_le_mul_of_nonneg_left a zero_le_two).trans ?_
        have p : 0 ≤ C * θ ^ m / (1 - θ) := by positivity
        calc 2 * (C * θ * θ ^ m / (1 - θ)) = 2 * (C * θ ^ m / (1 - θ)) * θ := by ring
          _ ≤ 2 * (C * θ ^ m / (1 - θ)) * 1 := by gcongr
          _ = _ := by ring
    _ = 2 * C / (1 - θ) * ∑ m ∈ range K, θ ^ m := by rw [mul_sum]
    _ ≤ 2 * C / (1 - θ) * (1 / (1 - θ)) := mul_le_mul_of_nonneg_left g (by positivity)
    _ = _ := by field_simp

/-- **The variance of the mean of `K` records**: `K Var(mean) / V` is close to the integrated autocorrelation time. -/
theorem var_mean {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q] {X : ℕ → Ξ → ℝ}
    (hX : ∀ i, MemLp (X i) 2 Q)
    {V : ℝ} (hV : 0 < V) (st : ∀ i k, cov[X i, X (i + k); Q] = V * r k) (r0 : r 0 = 1) (h1 : θ < 1) (h0 : 0 ≤ θ) (hC : 0 ≤ C)
    (hr : ∀ k, |r k| ≤ C * θ ^ k) {K : ℕ} (hK : K ≠ 0) :
    |K * Var[fun p => (K : ℝ)⁻¹ * ∑ i ∈ range K, X i p; Q] / V - iat r| ≤ 2 * C / (1 - θ) ^ 2 / K := by
  have K0 : (K : ℝ) ≠ 0 := by exact_mod_cast hK
  have e : K * Var[fun p => (K : ℝ)⁻¹ * ∑ i ∈ range K, X i p; Q] / V =
      (∑ m ∈ range K, (1 + 2 * ∑ k ∈ range m, r (k + 1))) / K := by
    have f : (fun p => ∑ i ∈ range K, X i p) = ∑ i ∈ range K, X i := by funext p; rw [Finset.sum_apply]
    rw [variance_const_mul, f, variance_sum' fun i _ => hX i, double_sum (fun i j => covariance_comm (X i) (X j)) st r0]
    field_simp
  rw [e]
  exact cesaro h1 h0 hC hr hK

end RTS.IatMean
