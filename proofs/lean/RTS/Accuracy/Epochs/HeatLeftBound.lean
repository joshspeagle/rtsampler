import RTS.Accuracy.Epochs.HeatResponse

/-!
# The heat that shuffling leaves, at every step size (paper: `prop:epochs`)

`share_le`: at every step size `h < 2` the share of the heat that is left is at most `(N/(N - 1)) (τ² - h²) / 12`, where `τ = m h` is the
duration of an epoch and `N = m B`.

**The reason.** Let `r` be the autocorrelation function of the position when the chain is driven by uncorrelated errors. Two positions that
are `d` steps apart differ by the sum of `d` increments, so `1 - r(d) ≤ d² (1 - r(1))` (`autoc_ge`). The increment in one step has at most
the size `h` times the velocity, which gives `1 - r(1) ≤ h²/2` (`autoc_one`). The mean of `1 - r(|i - j|)` over the pairs of steps of an epoch
is then at most `h² m (m + 1) / 12`.
-/

open Matrix Finset

namespace RTS.EpoHeatBound

open EpoHeat RefreshExpansion

variable {γ h : ℝ}

/-- The response of the velocity to a unit error. -/
noncomputable def vel (γ h : ℝ) (l : ℕ) : ℝ := respL γ h ![0, 1] l

theorem resp_succ (l : ℕ) : resp γ h (l + 1) = (1 - h ^ 2 / 2) * resp γ h l + h * (1 - h ^ 2 / 4) * vel γ h l := by
  rw [← respL_pos, ← respL_mul, ← respL_pos, vel]
  simp [respL, stepM, dotProduct, vecMul, Fin.sum_univ_two]

theorem vel_succ (l : ℕ) : vel γ h (l + 1) = -(ca γ h * h) * resp γ h l + ca γ h * (1 - h ^ 2 / 2) * vel γ h l := by
  rw [vel, ← respL_mul, ← respL_pos, vel]
  simp [respL, stepM, dotProduct, vecMul, Fin.sum_univ_two]

theorem summable_mul (hs : Stable γ h) (L L' : Fin 2 → ℝ) : Summable fun l => respL γ h L l * respL γ h L' l := by
  obtain ⟨r, r1, r0, C, C0, hC⟩ := respL_bound hs L
  obtain ⟨r', r1', r0', C', C0', hC'⟩ := respL_bound hs L'
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one r0.le r1).mul_left (C * C')) fun l => ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc _ ≤ (C * r ^ l) * (C' * r' ^ l) := mul_le_mul (hC l) (hC' _) (abs_nonneg _) (by positivity)
    _ ≤ (C * r ^ l) * (C' * 1) := by gcongr; exact pow_le_one₀ r0'.le r1'.le
    _ = _ := by ring

/-- **The increment in one step**: `1 - r(1) ≤ h²/2`. -/
theorem autoc_one (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2) : 1 - autoc γ h 1 ≤ h ^ 2 / 2 := by
  have hs := (stable_iff hγ h0).mpr h2
  have c0 := ca_pos γ h
  have xx : Summable fun l => resp γ h l * resp γ h l := by simpa only [respL_pos] using summable_mul hs ![1, 0] ![1, 0]
  have xv : Summable fun l => resp γ h l * vel γ h l := by
    have := summable_mul hs ![1, 0] ![0, 1]
    simp only [respL_pos] at this; exact this
  have vv : Summable fun l => vel γ h l * vel γ h l := summable_mul hs ![0, 1] ![0, 1]
  obtain ⟨a, ha⟩ : ∃ a, a = ∑' l, resp γ h l * resp γ h l := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∑' l, resp γ h l * vel γ h l := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ∑' l, vel γ h l * vel γ h l := ⟨_, rfl⟩
  have x0 : resp γ h 0 = h ^ 2 / 2 := resp_zero
  have v0 : vel γ h 0 = ca γ h * h := by simp [vel, respL_zero]
  -- the equations of the second moments
  have ea : a = (h ^ 2 / 2) ^ 2 + ((1 - h ^ 2 / 2) ^ 2 * a + 2 * (1 - h ^ 2 / 2) * (h * (1 - h ^ 2 / 4)) * b + (h * (1 - h ^ 2 / 4)) ^ 2 * d) := by
    have t := ((xx.mul_left ((1 - h ^ 2 / 2) ^ 2)).add (xv.mul_left (2 * (1 - h ^ 2 / 2) * (h * (1 - h ^ 2 / 4))))).tsum_add
      (vv.mul_left ((h * (1 - h ^ 2 / 4)) ^ 2))
    rw [(xx.mul_left _).tsum_add (xv.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left, ← ha, ← hb, ← hd] at t
    rw [← t]; nth_rw 1 [ha]
    rw [xx.tsum_eq_zero_add, x0, ← sq]
    congr 1; exact tsum_congr fun l => by rw [resp_succ]; ring
  have eb : b = h ^ 2 / 2 * (ca γ h * h) + (-(1 - h ^ 2 / 2) * (ca γ h * h) * a +
      (ca γ h * (1 - h ^ 2 / 2) ^ 2 - ca γ h * h * (h * (1 - h ^ 2 / 4))) * b + h * (1 - h ^ 2 / 4) * (ca γ h * (1 - h ^ 2 / 2)) * d) := by
    have t := ((xx.mul_left (-(1 - h ^ 2 / 2) * (ca γ h * h))).add (xv.mul_left (ca γ h * (1 - h ^ 2 / 2) ^ 2 -
      ca γ h * h * (h * (1 - h ^ 2 / 4))))).tsum_add (vv.mul_left (h * (1 - h ^ 2 / 4) * (ca γ h * (1 - h ^ 2 / 2))))
    rw [(xx.mul_left _).tsum_add (xv.mul_left _), tsum_mul_left, tsum_mul_left, tsum_mul_left, ← ha, ← hb, ← hd] at t
    rw [← t]; nth_rw 1 [hb]
    rw [xv.tsum_eq_zero_add, x0, v0]
    congr 1; exact tsum_congr fun l => by rw [resp_succ, vel_succ]; ring
  -- the covariance of position and velocity is positive
  have b0 : 0 < b := by
    have e : h * (4 - h ^ 2) * ((1 + ca γ h) * b) = h * (ca γ h * h ^ 3) := by
      linear_combination 2 * ca γ h * (h ^ 2 - 2) * ea + h * (4 - h ^ 2) * eb
    have p : 0 < 4 - h ^ 2 := by nlinarith
    have q : 0 < (1 + ca γ h) * b := by
      refine pos_of_mul_pos_right (a := h * (4 - h ^ 2)) ?_ (by positivity)
      rw [e]; positivity
    exact pos_of_mul_pos_right q (by linarith)
  have l1 : lag γ h 1 = (1 - h ^ 2 / 2) * a + h * (1 - h ^ 2 / 4) * b := by
    rw [ha, hb, ← tsum_mul_left, ← tsum_mul_left, ← (xx.mul_left _).tsum_add (xv.mul_left _), lag]
    exact tsum_congr fun l => by rw [resp_succ]; ring
  have a1 := autoc_mul hs h0 1
  have a0 := lag_pos hs h0
  have sa : ∑' l, resp γ h l ^ 2 = a := by rw [ha]; exact tsum_congr fun l => sq _
  rw [sa] at a1 a0
  rw [l1] at a1
  have p : 0 ≤ h * (1 - h ^ 2 / 4) * b := by have : 0 < 1 - h ^ 2 / 4 := by nlinarith
                                             positivity
  have : a * (1 - autoc γ h 1) ≤ a * (h ^ 2 / 2) := by nlinarith
  exact le_of_mul_le_mul_left this a0

/-- The response to an error in the step `i`, seen `l` steps after the step `0`. -/
noncomputable def late (γ h : ℝ) (i l : ℕ) : ℝ := if i ≤ l then resp γ h (l - i) else 0

theorem late_mul (hs : Stable γ h) (i d : ℕ) : HasSum (fun l => late γ h (i + d) l * late γ h i l) (lag γ h d) := by
  have z : ∑ l ∈ range (i + d), late γ h (i + d) l * late γ h i l = 0 := sum_eq_zero fun l hl => by
    rw [late, ite_eq_right (by have := mem_range.mp hl; omega), zero_mul]
  have := (hasSum_nat_add_iff (f := fun l => late γ h (i + d) l * late γ h i l) (g := lag γ h d) (i + d)).mp ?_
  · rwa [z, add_zero] at this
  · have e : ∀ n, late γ h (i + d) (n + (i + d)) * late γ h i (n + (i + d)) = resp γ h n * resp γ h (n + d) := fun n => by
      rw [late, late, ite_eq_left (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, show n + (i + d) - i = n + d by omega]
    simp only [e]
    exact (summable_lag hs d).hasSum

/-- **Increments add up**: `1 - r(d) ≤ d² (1 - r(1))`. -/
theorem autoc_ge (hs : Stable γ h) (h0 : 0 < h) (d : ℕ) : 1 - autoc γ h d ≤ (d : ℝ) ^ 2 * (1 - autoc γ h 1) := by
  have G := lag_pos hs h0
  have sq2 : ∀ i e, HasSum (fun l => (late γ h (i + e) l - late γ h i l) ^ 2) (2 * (lag γ h 0 - lag γ h e)) := fun i e => by
    have t := ((late_mul hs (i + e) 0).add (late_mul hs i 0)).sub ((late_mul hs i e).mul_left 2)
    have f : ∀ l, (late γ h (i + e) l - late γ h i l) ^ 2 = late γ h (i + e + 0) l * late γ h (i + e) l +
        late γ h (i + 0) l * late γ h i l - 2 * (late γ h (i + e) l * late γ h i l) := fun l => by simp only [add_zero]; ring
    simp only [f]
    rw [show 2 * (lag γ h 0 - lag γ h e) = lag γ h 0 + lag γ h 0 - 2 * lag γ h e by ring]
    exact t
  have key : 2 * (lag γ h 0 - lag γ h d) ≤ d * ∑ i ∈ range d, 2 * (lag γ h 0 - lag γ h 1) := by
    have a := sq2 0 d
    have b := (hasSum_sum fun i (_ : i ∈ range d) => sq2 i 1).mul_left (d : ℝ)
    refine hasSum_le (fun l => ?_) a b
    have tel : late γ h (0 + d) l - late γ h 0 l = ∑ i ∈ range d, (late γ h (i + 1) l - late γ h i l) := by
      rw [zero_add, sum_range_sub fun i => late γ h i l]
    rw [tel]
    simpa using sq_sum_le_card_mul_sum_sq (s := range d) (f := fun i => late γ h (i + 1) l - late γ h i l)
  rw [sum_const, card_range, nsmul_eq_mul, ← autoc_mul hs h0 1, ← autoc_mul hs h0 d, lag_zero] at key
  generalize ∑' l, resp γ h l ^ 2 = g at key G
  have : g * (1 - autoc γ h d) ≤ g * ((d : ℝ) ^ 2 * (1 - autoc γ h 1)) := by nlinarith
  exact le_of_mul_le_mul_left this G

theorem sum_sq_dist (m : ℕ) : ∑ i ∈ range m, ∑ j ∈ range m, ((i : ℝ) - j) ^ 2 = m ^ 2 * (m ^ 2 - 1) / 6 := by
  have one : ∀ m : ℕ, ∑ i ∈ range m, (i : ℝ) = m * (m - 1) / 2 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have two : ∀ m : ℕ, ∑ i ∈ range m, (i : ℝ) ^ 2 = m * (m - 1) * (2 * m - 1) / 6 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; push_cast; ring
  have e : ∀ i : ℕ, ∑ j ∈ range m, ((i : ℝ) - j) ^ 2 = m * i ^ 2 - 2 * i * (m * (m - 1) / 2) + m * (m - 1) * (2 * m - 1) / 6 := fun i => by
    rw [← one, ← two, mul_sum, ← nsmul_eq_mul, ← card_range m, ← sum_const, card_range, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum, one, two, sum_const, card_range, nsmul_eq_mul]
  ring

/-- **The heat that is left, at every step size**: at most `(N/(N - 1)) (τ² - h²) / 12` with `τ = m h` and `N = m B`. -/
theorem share_le (hγ : 0 < γ) (h0 : 0 < h) (h2 : h < 2) {m B : ℕ} (hm : 2 ≤ m) (hB : 1 ≤ B) :
    share γ h m B ≤ (m * B : ℝ) / (m * B - 1) * (((m * h) ^ 2 - h ^ 2) / 12) := by
  have hs := (stable_iff hγ h0).mpr h2
  have m2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have B1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have N1 : 0 < (m * B : ℝ) - 1 := by nlinarith
  have mm : 0 < (m : ℝ) * (m - 1) := by nlinarith
  have pt : ∀ i j : ℕ, (if i = j then (0 : ℝ) else 1) - (if i = j then 0 else autoc γ h (Nat.dist i j)) ≤ h ^ 2 / 2 * ((i : ℝ) - j) ^ 2 :=
    fun i j => by
      split_ifs with c
      · rw [c]; simp
      · refine (autoc_ge hs h0 _).trans ?_
        have e : ((Nat.dist i j : ℕ) : ℝ) ^ 2 = ((i : ℝ) - j) ^ 2 := by
          rcases le_total i j with k | k
          · rw [Nat.dist_eq_sub_of_le k, Nat.cast_sub k]; ring
          · rw [Nat.dist_eq_sub_of_le_right k, Nat.cast_sub k]
        rw [e, mul_comm]
        exact mul_le_mul_of_nonneg_right (autoc_one hγ h0 h2) (sq_nonneg _)
  have ones : ∑ i ∈ range m, ∑ j ∈ range m, (if i = j then (0 : ℝ) else 1) = m * (m - 1) := by
    have : ∀ i ∈ range m, ∑ j ∈ range m, (if i = j then (0 : ℝ) else 1) = m - 1 := fun i hi => by
      have e : ∀ j, (if i = j then (0 : ℝ) else 1) = 1 - if i = j then 1 else 0 := fun j => by split_ifs <;> simp
      simp only [e, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one, sum_ite_eq, hi, if_true]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  have s : (m : ℝ) * (m - 1) * (1 - overlap γ h m) ≤ h ^ 2 / 2 * (m ^ 2 * (m ^ 2 - 1) / 6) := by
    have o : (m : ℝ) * (m - 1) * overlap γ h m = ∑ i ∈ range m, ∑ j ∈ range m, if i = j then 0 else autoc γ h (Nat.dist i j) := by
      rw [overlap, mul_div_cancel₀ _ mm.ne']
    rw [mul_sub, mul_one, o, ← ones, ← sum_sq_dist, mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun j _ => pt i j
  have k : 1 - overlap γ h m ≤ h ^ 2 * (m * (m + 1)) / 12 := by
    refine le_of_mul_le_mul_left (s.trans_eq ?_) mm; ring
  rw [share]
  calc _ ≤ ((m * B : ℝ) - B) / (m * B - 1) * (h ^ 2 * (m * (m + 1)) / 12) := by
        refine mul_le_mul_of_nonneg_left k (div_nonneg ?_ N1.le); nlinarith
    _ = _ := by ring

end RTS.EpoHeatBound
