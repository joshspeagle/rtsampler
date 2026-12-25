import RTS.LargeData.ReferencePath.LargeDataDefs

/-!
# A data set near the mode (paper: `thm:large-data`)

`BigDefs.Data` bounds the gradients of a data set only in a ball around the mode. The comparison of two chains needs bounds at every position. So the
gradients are evaluated at the projection of the position onto a ball of radius `ρ ≤ r`, which changes nothing inside of this ball.

* `proj`: the projection onto the ball. It has the Lipschitz constant one.
* `val`, `score_lip`, `err_le`, `err_lip`: size and change of the gradients, of the score and of the errors in the ball.
* `err_low`: the second moments of the errors have a lower bound in the ball if `4 κ ρ ≤ √ς`.

`BigDataCmp` uses these bounds for the gradients at the projection, at every position.
-/

open Finset Real
open scoped RealInnerProductSpace

namespace RTS.BigDataBall

open BigDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The projection -/

/-- The projection onto the ball of radius `ρ` around `m`. -/
noncomputable def proj (m : E) (ρ : ℝ) (x : E) : E := m + (ρ / max ρ ‖x - m‖) • (x - m)

theorem proj_sub (m : E) (ρ : ℝ) (x : E) : proj m ρ x - m = (ρ / max ρ ‖x - m‖) • (x - m) := by unfold proj; abel

theorem proj_eq {m : E} {ρ : ℝ} (ρ0 : 0 < ρ) {x : E} (h : ‖x - m‖ ≤ ρ) : proj m ρ x = x := by
  rw [proj, max_eq_left h, div_self ρ0.ne', one_smul]; abel

theorem proj_mem {m : E} {ρ : ℝ} (ρ0 : 0 < ρ) (x : E) : ‖proj m ρ x - m‖ ≤ ρ := by
  have a : 0 < max ρ ‖x - m‖ := lt_max_of_lt_left ρ0
  rw [proj_sub, norm_smul, norm_eq_abs, abs_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ a]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) ρ0.le

theorem proj_cont {m : E} {ρ : ℝ} (ρ0 : 0 < ρ) : Continuous (proj m ρ) := by
  have a : Continuous fun x : E => x - m := continuous_id.sub continuous_const
  have b : Continuous fun x : E => max ρ ‖x - m‖ := continuous_const.max a.norm
  exact continuous_const.add ((continuous_const.div b fun x => (lt_max_of_lt_left ρ0).ne').smul a)

/-- The vector from the projection to the position makes an obtuse angle with every vector from the projection into the ball. -/
theorem proj_angle {m : E} {ρ : ℝ} (ρ0 : 0 < ρ) (x : E) {z : E} (hz : ‖z - m‖ ≤ ρ) : ⟪x - proj m ρ x, z - proj m ρ x⟫ ≤ 0 := by
  rcases le_or_gt ‖x - m‖ ρ with h | h
  · rw [proj_eq ρ0 h, sub_self, inner_zero_left]
  · have a0 : 0 < ‖x - m‖ := ρ0.trans h
    have e0 : max ρ ‖x - m‖ = ‖x - m‖ := max_eq_right h.le
    have e1 : x - proj m ρ x = (1 - ρ / ‖x - m‖) • (x - m) := by rw [proj, e0]; module
    have e2 : z - proj m ρ x = (z - m) - (ρ / ‖x - m‖) • (x - m) := by rw [proj, e0]; module
    have t : 0 ≤ 1 - ρ / ‖x - m‖ := by rw [sub_nonneg, div_le_one a0]; exact h.le
    rw [e1, e2, real_inner_smul_left, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    refine mul_nonpos_of_nonneg_of_nonpos t ?_
    have c := (real_inner_le_norm (x - m) (z - m)).trans (mul_le_mul_of_nonneg_left hz a0.le)
    have : ρ / ‖x - m‖ * ‖x - m‖ ^ 2 = ‖x - m‖ * ρ := by field_simp
    linarith

/-- **The projection does not increase distances.** -/
theorem proj_lip {m : E} {ρ : ℝ} (ρ0 : 0 < ρ) (x y : E) : ‖proj m ρ x - proj m ρ y‖ ≤ ‖x - y‖ := by
  obtain ⟨d, hd⟩ : ∃ d, d = proj m ρ x - proj m ρ y := ⟨_, rfl⟩
  have a := proj_angle (m := m) ρ0 x (proj_mem ρ0 y)
  have b := proj_angle (m := m) ρ0 y (proj_mem ρ0 x)
  have e : ⟪x - y, d⟫ = ‖d‖ ^ 2 - ⟪x - proj m ρ x, proj m ρ y - proj m ρ x⟫ - ⟪y - proj m ρ y, proj m ρ x - proj m ρ y⟫ := by
    have e1 : x - y = d + (x - proj m ρ x) - (y - proj m ρ y) := by rw [hd]; abel
    have e2 : proj m ρ y - proj m ρ x = -d := by rw [hd]; abel
    rw [e1, e2, ← hd, inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq, inner_neg_right]; ring
  have c := real_inner_le_norm (x - y) d
  rw [← hd]
  rcases (norm_nonneg d).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h
    rw [← sq]; linarith

/-! ### The gradients in the ball -/

variable {ι : Type*} [Fintype ι] {g : ι → E → E} {m : E} {H : E →L[ℝ] E} {κ l ς r : ℝ}

theorem val (D : Data g m H κ l ς r) (i : ι) {x : E} (hx : ‖x - m‖ ≤ r) : ‖g i x‖ ≤ κ * (1 + r) := by
  have κ0 : 0 ≤ κ := zero_le_one.trans D.κ1
  have a := D.lip i x m hx (by rw [sub_self, norm_zero]; exact D.r0.le)
  have b := norm_add_le (g i x - g i m) (g i m)
  rw [sub_add_cancel] at b
  have c : κ * ‖x - m‖ ≤ κ * r := by gcongr
  linarith [D.size i]

theorem score_lip (D : Data g m H κ l ς r) {x y : E} (hx : ‖x - m‖ ≤ r) (hy : ‖y - m‖ ≤ r) :
    ‖score g x - score g y‖ ≤ Fintype.card ι * (κ * ‖x - y‖) := by
  have e : score g x - score g y = -∑ i, (g i x - g i y) := by simp only [score, sum_sub_distrib]; abel
  rw [e, norm_neg]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => D.lip i x y hx hy).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]

theorem score_mode (D : Data g m H κ l ς r) : score g m = 0 := by rw [score, D.mode, neg_zero]

theorem err_mode (D : Data g m H κ l ς r) (i : ι) : err g i m = -(Fintype.card ι : ℝ) • g i m := by rw [err, score_mode D, sub_zero]

theorem err_le (D : Data g m H κ l ς r) (i : ι) {x : E} (hx : ‖x - m‖ ≤ r) : ‖err g i x‖ ≤ 2 * Fintype.card ι * (κ * (1 + r)) := by
  have N0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have a : ‖score g x‖ ≤ Fintype.card ι * (κ * (1 + r)) := by
    rw [score, norm_neg]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => val D i hx).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]
  have b : ‖-(Fintype.card ι : ℝ) • g i x‖ ≤ Fintype.card ι * (κ * (1 + r)) := by
    rw [norm_smul, norm_neg, norm_of_nonneg N0]; exact mul_le_mul_of_nonneg_left (val D i hx) N0
  have c := norm_sub_le (-(Fintype.card ι : ℝ) • g i x) (score g x)
  rw [err]; linarith

theorem err_lip (D : Data g m H κ l ς r) (i : ι) {x y : E} (hx : ‖x - m‖ ≤ r) (hy : ‖y - m‖ ≤ r) :
    ‖err g i x - err g i y‖ ≤ 2 * Fintype.card ι * κ * ‖x - y‖ := by
  have N0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have e : err g i x - err g i y = -(Fintype.card ι : ℝ) • (g i x - g i y) - (score g x - score g y) := by unfold err; module
  have b : ‖-(Fintype.card ι : ℝ) • (g i x - g i y)‖ ≤ Fintype.card ι * (κ * ‖x - y‖) := by
    rw [norm_smul, norm_neg, norm_of_nonneg N0]; exact mul_le_mul_of_nonneg_left (D.lip i x y hx hy) N0
  have c := norm_sub_le (-(Fintype.card ι : ℝ) • (g i x - g i y)) (score g x - score g y)
  rw [e]; linarith [score_lip D hx hy]

/-- The errors have the mean zero. -/
theorem err_mean (N0 : 0 < Fintype.card ι) (g : ι → E → E) (y : E) : ∑ i, unif ι i • err g i y = 0 := by
  have N1 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  have k : ∀ i, unif ι i • err g i y = -g i y - (Fintype.card ι : ℝ)⁻¹ • score g y := fun i => by
    rw [unif, err, smul_sub, smul_smul, mul_neg, inv_mul_cancel₀ N1, neg_one_smul]
  simp only [k]
  rw [sum_sub_distrib, sum_neg_distrib, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ N1, one_smul, score, sub_self]

theorem unif_nonneg (i : ι) : 0 ≤ unif ι i := by unfold unif; positivity

theorem unif_sum (N0 : 0 < Fintype.card ι) : ∑ i, unif ι i = 1 := by
  have N1 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast N0.ne'
  simp only [unif]; rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ N1]

/-- **The noise does not vanish near the mode.** -/
theorem err_low (D : Data g m H κ l ς r) (N0 : 0 < Fintype.card ι) {ρ : ℝ} (ρr : ρ ≤ r) (ρς : 16 * (κ * ρ) ^ 2 ≤ ς) {y : E} (hy : ‖y - m‖ ≤ ρ) (v : E) :
    (Fintype.card ι : ℝ) ^ 2 * (ς / 4 * ‖v‖ ^ 2) ≤ ∑ i, unif ι i * ⟪err g i y, v⟫ ^ 2 := by
  have N1 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast N0
  have κ0 : 0 ≤ κ := zero_le_one.trans D.κ1
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card ι := ⟨_, rfl⟩
  have one : ∀ i, N⁻¹ * (N ^ 2 / 2 * ⟪g i m, v⟫ ^ 2 - (2 * N * (κ * ρ) * ‖v‖) ^ 2) ≤ unif ι i * ⟪err g i y, v⟫ ^ 2 := fun i => by
    have a : ⟪err g i y, v⟫ = -N * ⟪g i m, v⟫ + ⟪err g i y - err g i m, v⟫ := by
      rw [inner_sub_left, err_mode D, real_inner_smul_left, ← hN]; ring
    have b : ⟪err g i y - err g i m, v⟫ ^ 2 ≤ (2 * N * (κ * ρ) * ‖v‖) ^ 2 := by
      rw [← sq_abs]
      have c := err_lip D i (hy.trans ρr) (show ‖m - m‖ ≤ r by rw [sub_self, norm_zero]; exact D.r0.le)
      rw [← hN] at c
      have : |⟪err g i y - err g i m, v⟫| ≤ 2 * N * (κ * ρ) * ‖v‖ := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (c.trans ?_) (norm_nonneg v))
        have : κ * ‖y - m‖ ≤ κ * ρ := by gcongr
        rw [mul_assoc]; rw [hN]; gcongr
      gcongr
    rw [unif, ← hN]
    refine mul_le_mul_of_nonneg_left ?_ (by rw [hN]; positivity)
    rw [a]
    nlinarith [sq_nonneg (-N * ⟪g i m, v⟫ + 2 * ⟪err g i y - err g i m, v⟫)]
  refine le_trans ?_ (sum_le_sum fun i _ => one i)
  rw [← mul_sum, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, ← hN]
  have f := D.fisher v
  rw [← hN] at f N1
  have k : N ^ 2 / 2 * (N * (ς * ‖v‖ ^ 2)) ≤ N ^ 2 / 2 * ∑ i, ⟪g i m, v⟫ ^ 2 := by gcongr
  have q : 16 * (κ * ρ) ^ 2 * ‖v‖ ^ 2 ≤ ς * ‖v‖ ^ 2 := by gcongr
  calc N ^ 2 * (ς / 4 * ‖v‖ ^ 2) = N⁻¹ * (N ^ 2 / 2 * (N * (ς * ‖v‖ ^ 2)) - N ^ 3 / 4 * (ς * ‖v‖ ^ 2)) := by field_simp; ring
    _ ≤ N⁻¹ * (N ^ 2 / 2 * (N * (ς * ‖v‖ ^ 2)) - N ^ 3 / 4 * (16 * (κ * ρ) ^ 2 * ‖v‖ ^ 2)) := by gcongr
    _ ≤ N⁻¹ * (N ^ 2 / 2 * ∑ i, ⟪g i m, v⟫ ^ 2 - N ^ 3 / 4 * (16 * (κ * ρ) ^ 2 * ‖v‖ ^ 2)) := by gcongr
    _ = _ := by ring

end RTS.BigDataBall
