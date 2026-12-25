import Mathlib

/-!
# Effective samples from the squared jump (paper: `lem:ess`)

`P` is a self-adjoint contraction on a Hilbert space `H` (the centered functions in `L²(π)` for a
reversible chain) and `c k = ⟪f, P^k f⟫` is the autocovariance of `f`. The proof replaces the
spectral measure of the paper by the resolvent `(1 - r P)⁻¹ f` and Abel summation.
-/

open Filter Topology Finset

local notation "⟪" x ", " y "⟫" => inner ℝ x y

namespace RTS.SquaredJump

/-- Abel summation: the generating function of partial sums. -/
theorem abel {b : ℕ → ℝ} {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (hb : Summable fun n => ‖r ^ n * b n‖) :
    (Summable fun n => ‖r ^ n * ∑ k ∈ range (n + 1), b k‖) ∧
      ∑' n, r ^ n * ∑ k ∈ range (n + 1), b k = (∑' n, r ^ n * b n) / (1 - r) := by
  have hg : Summable fun n : ℕ => ‖r ^ n‖ := by
    simpa [abs_of_nonneg h0] using summable_geometric_of_lt_one h0 h1
  have e : ∀ n, ∑ k ∈ range (n + 1), r ^ k * b k * r ^ (n - k) =
      r ^ n * ∑ k ∈ range (n + 1), b k := fun n => by
    rw [mul_sum]
    refine sum_congr rfl fun k hk => ?_
    have : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [mul_right_comm, ← pow_add, Nat.add_sub_cancel' this]
  constructor
  · simpa only [e] using summable_norm_sum_mul_range_of_summable_norm hb hg
  · have := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hb hg
    simp only [e] at this
    rw [← this, tsum_geometric_of_lt_one h0 h1, div_eq_mul_inv]

/-- `Var (f(X₀) + ⋯ + f(X_{n-1}))` for a stationary chain with autocovariances `c`. -/
def varSum (c : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range n, ∑ j ∈ range n, c ((i - j) + (j - i))

/-- The increments of `varSum`. -/
def incr (c : ℕ → ℝ) (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), (2 * c k - if k = 0 then c 0 else 0)

theorem varSum_eq (c : ℕ → ℝ) (n : ℕ) : varSum c n = ∑ m ∈ range n, incr c m := by
  induction n with
  | zero => simp [varSum]
  | succ n ih =>
    have h1 : varSum c (n + 1) = varSum c n + (2 * ∑ i ∈ range n, c (n - i) + c 0) := by
      unfold varSum
      rw [sum_range_succ, sum_range_succ (fun j => c ((n - j) + (j - n)))]
      simp only [sum_range_succ (fun j => c ((_ - j) + (j - _))) n]
      rw [sum_add_distrib]
      have a : ∑ i ∈ range n, c (i - n + (n - i)) = ∑ i ∈ range n, c (n - i) :=
        sum_congr rfl fun i hi => by
          rw [Nat.sub_eq_zero_of_le (mem_range.mp hi).le, zero_add]
      have b : ∑ i ∈ range n, c (n - i + (i - n)) = ∑ i ∈ range n, c (n - i) :=
        sum_congr rfl fun i hi => by
          rw [Nat.sub_eq_zero_of_le (mem_range.mp hi).le, add_zero]
      rw [a, b]; simp; ring
    have h2 : incr c n = 2 * ∑ i ∈ range n, c (n - i) + c 0 := by
      unfold incr
      rw [sum_sub_distrib, sum_ite_eq' (range (n + 1)) 0 (fun _ => c 0), ← mul_sum,
        sum_range_succ', ← sum_range_reflect (fun k => c (k + 1))]
      have : ∑ j ∈ range n, c (n - 1 - j + 1) = ∑ i ∈ range n, c (n - i) :=
        sum_congr rfl fun i hi => by
          have := mem_range.mp hi
          congr 1; omega
      rw [this]; simp; ring
    rw [h1, ih, sum_range_succ, h2]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {P : H →L[ℝ] H} {f : H}

omit [CompleteSpace H] in
theorem norm_pow_le (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (n : ℕ) (x : H) : ‖(P ^ n) x‖ ≤ ‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ']; exact (hP _).trans ih

/-- The resolvent bound `⟪f, (1 - r P)⁻¹ f⟫ ≥ ‖f‖⁴ / ⟪f, (1 - r P) f⟫`. -/
theorem resolvent_bound (hsym : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) {r : ℝ}
    (h0 : 0 ≤ r) (h1 : r < 1) (hf : f ≠ 0) :
    (Summable fun n => ‖r ^ n * ⟪f, (P ^ n) f⟫‖) ∧
      (‖f‖ ^ 2) ^ 2 / (‖f‖ ^ 2 - r * ⟪f, P f⟫) ≤ ∑' n, r ^ n * ⟪f, (P ^ n) f⟫ := by
  have hpos : ∀ x : H, (1 - r) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - r * ⟪x, P x⟫ := fun x => by
    have : ⟪x, P x⟫ ≤ ‖x‖ ^ 2 := (real_inner_le_norm _ _).trans (by
      rw [sq]; exact mul_le_mul_of_nonneg_left (hP x) (norm_nonneg _))
    nlinarith
  have hs : Summable fun n => r ^ n • (P ^ n) f := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one h0 h1).mul_right ‖f‖) fun n => ?_
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h0 n)]
    exact mul_le_mul_of_nonneg_left (norm_pow_le hP n f) (pow_nonneg h0 n)
  set g := ∑' n, r ^ n • (P ^ n) f with hg
  have hgf : g - r • P g = f := by
    have e1 : g = f + ∑' n, r ^ (n + 1) • (P ^ (n + 1)) f := by
      rw [hg, hs.tsum_eq_zero_add]; simp
    have e2 : r • P g = ∑' n, r ^ (n + 1) • (P ^ (n + 1)) f := by
      rw [hg, P.map_tsum hs, ← (hs.mapL P).tsum_const_smul]
      refine tsum_congr fun n => ?_
      rw [map_smul, smul_smul, ← pow_succ', pow_succ' P]; rfl
    rw [e2]; nth_rewrite 1 [e1]; abel
  have hG : ∑' n, r ^ n * ⟪f, (P ^ n) f⟫ = ⟪f, g⟫ := by
    have := (innerSL ℝ f).map_tsum hs
    simpa [inner_smul_right] using this.symm
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one h0 h1).mul_right (‖f‖ * ‖f‖))
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg h0 n)]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (pow_nonneg h0 n)
    exact mul_le_mul_of_nonneg_left (norm_pow_le hP n f) (norm_nonneg _)
  rw [hG]
  set v := ‖f‖ ^ 2
  set a := v - r * ⟪f, P f⟫
  have hv : 0 < v := by positivity
  have ha : 0 < a := lt_of_lt_of_le (mul_pos (by linarith) hv) (hpos f)
  have q := (mul_nonneg (by linarith : 0 ≤ 1 - r) (sq_nonneg _)).trans (hpos (g - (v / a) • f))
  have hgg : ‖g‖ ^ 2 - r * ⟪g, P g⟫ = ⟪f, g⟫ := by
    conv_rhs => rw [← hgf]
    rw [inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, hsym]; simp
  have hfg : ⟪f, g⟫ - r * ⟪f, P g⟫ = v := by
    have := congrArg (fun y => ⟪f, y⟫) hgf
    simpa [inner_sub_right, inner_smul_right] using this
  have hx : ‖g - (v / a) • f‖ ^ 2 - r * ⟪g - (v / a) • f, P (g - (v / a) • f)⟫ =
      ⟪f, g⟫ - 2 * (v / a) * v + (v / a) ^ 2 * a := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    have s1 : ⟪g, P f⟫ = ⟪f, P g⟫ := by rw [← hsym, real_inner_comm]
    rw [s1, real_inner_comm f g, real_inner_self_eq_norm_sq f, real_inner_self_eq_norm_sq g]
    have : r * ⟪f, P f⟫ = v - a := by simp only [a]; ring
    linear_combination hgg - 2 * (v / a) * hfg - (v / a) ^ 2 * this
  rw [hx] at q
  have : (v / a) ^ 2 * a = v ^ 2 / a := by field_simp
  have e : 2 * (v / a) * v = 2 * (v ^ 2 / a) := by ring
  rw [this, e] at q
  linarith

/-- `lem:ess`: with `v = Var f` and `J = E (f(X₁) - f(X₀))² = 2 (v - ⟪f, P f⟫) > 0`, the asymptotic
variance is at least `v (4 v - J) / J`. -/
theorem asymptotic_variance_ge (hsym : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (hf : f ≠ 0) {J avar : ℝ} (hJ : J = 2 * (‖f‖ ^ 2 - ⟪f, P f⟫)) (hJ0 : 0 < J)
    (hA : Tendsto (fun n : ℕ => varSum (fun k => ⟪f, (P ^ k) f⟫) n / n) atTop (𝓝 avar)) :
    ‖f‖ ^ 2 * (4 * ‖f‖ ^ 2 - J) / J ≤ avar := by
  set c : ℕ → ℝ := fun k => ⟪f, (P ^ k) f⟫ with hc
  set v := ‖f‖ ^ 2 with hv
  have c0 : c 0 = v := by simp [hc, hv]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- a linear upper bound for the variance of the sums
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hA.eventually (gt_mem_nhds (by linarith : avar < avar + ε)))
  obtain ⟨C, C0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ n : ℕ, varSum c (n + 1) ≤ (avar + ε) * (n + 1) + C := by
    refine ⟨∑ n ∈ range (N + 1), |varSum c (n + 1) - (avar + ε) * (n + 1)|,
      sum_nonneg fun _ _ => abs_nonneg _, fun n => ?_⟩
    rcases le_or_gt N n with h | h
    · have h2 := (hN (n + 1) (by omega)).le
      rw [div_le_iff₀ (by positivity)] at h2
      push_cast at h2
      have : 0 ≤ ∑ n ∈ range (N + 1), |varSum c (n + 1) - (avar + ε) * (n + 1)| :=
        sum_nonneg fun _ _ => abs_nonneg _
      linarith
    · have := single_le_sum (f := fun n : ℕ => |varSum c (n + 1) - (avar + ε) * (n + 1)|)
        (fun _ _ => abs_nonneg _) (mem_range.mpr (by omega : n < N + 1))
      have h3 := le_abs_self (varSum c (n + 1) - (avar + ε) * (n + 1))
      linarith
  have key : ∀ r : ℝ, 0 ≤ r → r < 1 →
      2 * (v ^ 2 / (v - r * ⟪f, P f⟫)) - v ≤ avar + ε + C * (1 - r) := fun r h0 h1 => by
    obtain ⟨s1, b1⟩ := resolvent_bound hsym hP h0 h1 hf
    have hz : HasSum (fun n : ℕ => r ^ n * if n = 0 then c 0 else 0) (c 0) := by
      convert hasSum_ite_eq (0 : ℕ) (c 0) using 1
      funext n; split_ifs with h <;> simp [h]
    have s2 : Summable fun n => ‖r ^ n * (2 * c n - if n = 0 then c 0 else 0)‖ := by
      refine ((s1.of_norm.mul_left 2).sub hz.summable).norm.congr fun n => ?_
      congr 1; simp only [hc]; ring
    have t2 : ∑' n, r ^ n * (2 * c n - if n = 0 then c 0 else 0) =
        2 * (∑' n, r ^ n * c n) - c 0 := by
      rw [← tsum_mul_left, ← hz.tsum_eq, ← (s1.of_norm.mul_left 2).tsum_sub hz.summable]
      refine tsum_congr fun n => ?_
      rw [hz.tsum_eq]; ring
    obtain ⟨s3, t3⟩ := abel h0 h1 s2
    obtain ⟨s4, t4⟩ := abel (b := incr c) h0 h1 s3
    have one : Summable fun n : ℕ => ‖r ^ n * (1 : ℝ)‖ := by
      simpa [abs_of_nonneg h0] using summable_geometric_of_lt_one h0 h1
    obtain ⟨s5, t5⟩ := abel (b := fun _ => 1) h0 h1 one
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one, tsum_geometric_of_lt_one h0 h1] at s5 t5
    have hle : ∑' n, r ^ n * ∑ k ∈ range (n + 1), incr c k ≤
        ∑' n : ℕ, ((avar + ε) * (r ^ n * ((n + 1 : ℕ) : ℝ)) + C * r ^ n) := by
      refine s4.of_norm.tsum_le_tsum (fun n => ?_)
        ((s5.of_norm.mul_left _).add ((summable_geometric_of_lt_one h0 h1).mul_left C))
      rw [← varSum_eq]
      have := mul_le_mul_of_nonneg_left (hC n) (pow_nonneg h0 n)
      push_cast; linarith
    rw [(s5.of_norm.mul_left _).tsum_add ((summable_geometric_of_lt_one h0 h1).mul_left C),
      tsum_mul_left, tsum_mul_left, t5, tsum_geometric_of_lt_one h0 h1, t4] at hle
    change (∑' n, r ^ n * ∑ k ∈ range (n + 1), (2 * c k - if k = 0 then c 0 else 0)) / _ ≤ _ at hle
    rw [t3, t2, c0] at hle
    have r1 : 0 < 1 - r := by linarith
    have hle' : 2 * (∑' n, r ^ n * c n) - v ≤ avar + ε + C * (1 - r) := by
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg (1 - r))
      field_simp at this
      linarith
    linarith
  -- let r tend to one
  have hJv : v - 1 * ⟪f, P f⟫ = J / 2 := by rw [hJ]; ring
  have hne : v - 1 * ⟪f, P f⟫ ≠ 0 := by rw [hJv]; positivity
  have hid : Tendsto (fun r : ℝ => r) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have l1 : Tendsto (fun r : ℝ => 2 * (v ^ 2 / (v - r * ⟪f, P f⟫)) - v) (𝓝[<] 1)
      (𝓝 (2 * (v ^ 2 / (v - 1 * ⟪f, P f⟫)) - v)) :=
    ((tendsto_const_nhds.div (tendsto_const_nhds.sub (hid.mul_const _)) hne).const_mul 2).sub_const v
  have l2 : Tendsto (fun r : ℝ => avar + ε + C * (1 - r)) (𝓝[<] 1) (𝓝 (avar + ε + C * (1 - 1))) :=
    ((tendsto_const_nhds.sub hid).const_mul C).const_add _
  have := le_of_tendsto_of_tendsto l1 l2 (by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact key r hr.1.le hr.2)
  rw [hJv] at this
  have e : v * (4 * v - J) / J = 2 * (v ^ 2 / (J / 2)) - v := by field_simp; ring
  rw [e]; linarith

end RTS.SquaredJump
