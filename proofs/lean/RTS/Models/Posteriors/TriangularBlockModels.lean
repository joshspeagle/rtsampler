import RTS.Models.Posteriors.TriangularDescentField

/-!
# Potentials with a triangular block structure are models

`model` is the abstract theorem behind the results on networks (`MdlNet.model`) and on hierarchical models with half-normal priors on the
scales (`MdlHierHalf.model`). The proof looks at the block `x_k` closest to the output with `|x_k| ≥ δ s_k`. Its term in `⟪x, F x⟫` is at
least a multiple of `s_l`, the smallest of the scales.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNetField

open MdlDefs MdlNetBase MdlNetBlock

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : ℕ → E →L[ℝ] E} {l : ℕ} {ε : ℝ}

/-- The term of the block `k` if this block is large and the blocks after it are small. -/
theorem term_big {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) {k : ℕ} (hk : k < l) (x : E) (hb : δ * sc x k ≤ ‖P k x‖)
    (hs : ∀ j ∈ Ioc k l, ‖P j x‖ ≤ sc x j) : δ ^ 2 / 2 ^ (l + 1) * sc x l ≤ wgt P l x k * ‖P k x‖ ^ 2 := by
  have s1 := one_le_sc x k
  have sl := sc_pos x l
  have pp : 0 < ∏ j ∈ Ioc k l, sc x j := prod_pos fun j _ => sc_pos x j
  have h1 : ∏ j ∈ Ioc k l, den P x j ≤ 2 ^ l * ∏ j ∈ Ioc k l, sc x j := by
    have h2 : ∏ j ∈ Ioc k l, den P x j ≤ ∏ j ∈ Ioc k l, (2 * sc x j) :=
      prod_le_prod₀ (fun j _ => (den_pos x j).le) fun j hj => by unfold den; linarith [hs j hj]
    rw [prod_mul_distrib, prod_const, Nat.card_Ioc] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) pp.le)
  have y0 : δ ≤ ‖P k x‖ := le_trans (by nlinarith) hb
  have h3 : δ * den P x k ≤ 2 * ‖P k x‖ := by
    unfold den
    nlinarith [norm_nonneg (P k x)]
  have h4 := sc_prod x hk.le
  have dk := den_pos (P := P) x k
  have dp := prod_den_pos (P := P) x (Ioc k l)
  rw [wgt, div_mul_eq_mul_div (sc x k), le_div_iff₀ (mul_pos dk dp), h4]
  have h5 : δ * den P x k * ∏ j ∈ Ioc k l, den P x j ≤ 2 * ‖P k x‖ * (2 ^ l * ∏ j ∈ Ioc k l, sc x j) :=
    mul_le_mul h3 h1 dp.le (by positivity)
  calc δ ^ 2 / 2 ^ (l + 1) * sc x l * (den P x k * ∏ j ∈ Ioc k l, den P x j)
      = δ / 2 ^ (l + 1) * sc x l * (δ * den P x k * ∏ j ∈ Ioc k l, den P x j) := by ring
    _ ≤ δ / 2 ^ (l + 1) * sc x l * (2 * ‖P k x‖ * (2 ^ l * ∏ j ∈ Ioc k l, sc x j)) :=
        mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = δ * (‖P k x‖ * ((∏ j ∈ Ioc k l, sc x j) * sc x l)) := by rw [pow_succ]; field_simp
    _ ≤ ‖P k x‖ * (‖P k x‖ * ((∏ j ∈ Ioc k l, sc x j) * sc x l)) := mul_le_mul_of_nonneg_right y0 (by positivity)
    _ = (∏ j ∈ Ioc k l, sc x j) * sc x l * ‖P k x‖ ^ 2 := by ring

/-- Outside the unit ball one of the blocks is large. -/
theorem exists_big (hP : Blocks P l) (x : E) (hx : 1 ≤ ‖x‖) : ∃ k ∈ range (l + 1), 1 / (2 * (l + 1) : ℝ) * sc x k ≤ ‖P k x‖ := by
  by_contra hc
  push Not at hc
  have l0 : (0 : ℝ) < l + 1 := by positivity
  have h1 : ∀ k ∈ range (l + 1), ‖P k x‖ ^ 2 ≤ (1 / (2 * (l + 1) : ℝ)) ^ 2 * (1 + ‖x‖ ^ 2) := fun k hk => by
    rw [← sc_zero_sq, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hc k hk).le.trans (mul_le_mul_of_nonneg_left (sc_le x k) (by positivity))) 2
  have h2 := sum_le_sum h1
  rw [← hP.norm_sq x, sum_const, card_range, nsmul_eq_mul] at h2
  have h3 : ((l + 1 : ℕ) : ℝ) * ((1 / (2 * (l + 1) : ℝ)) ^ 2 * (1 + ‖x‖ ^ 2)) = 1 / (4 * (l + 1)) * (1 + ‖x‖ ^ 2) := by
    push_cast; field_simp; ring
  have h4 : 1 / (4 * (l + 1) : ℝ) ≤ 1 / 4 := by
    apply one_div_le_one_div_of_le <;> [norm_num; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]]
  rw [h3] at h2
  have h5 : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ hx
  nlinarith [mul_le_mul_of_nonneg_right h4 (show 0 ≤ 1 + ‖x‖ ^ 2 by positivity)]

/-- **`⟪x, F x⟫` tends to infinity.** Outside the unit ball it is at least a multiple of the scale `s_l`. -/
theorem lower (hP : Blocks P l) (ε0 : 0 < ε) (ε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, 1 ≤ ‖x‖ → c * sc x l ≤ ⟪x, fld P l ε x⟫ := by
  have δ0 : (0 : ℝ) < 1 / (2 * (l + 1)) := by positivity
  have δ1 : 1 / (2 * (l + 1) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  refine ⟨ε * ((1 / (2 * (l + 1) : ℝ)) ^ 2 / 2 ^ (l + 1)), by positivity, fun x hx => ?_⟩
  set δ : ℝ := 1 / (2 * (l + 1) : ℝ) with hδ
  have s1 := one_le_sc x l
  have nn : ∀ k, 0 ≤ wgt P l x k * ‖P k x‖ ^ 2 := fun k => mul_nonneg (wgt_nonneg x k) (sq_nonneg _)
  classical
  set T := (range (l + 1)).filter fun k => δ * sc x k ≤ ‖P k x‖ with hT
  have hne : T.Nonempty := by
    obtain ⟨k, hk, h⟩ := exists_big hP x hx
    exact ⟨k, mem_filter.2 ⟨hk, h⟩⟩
  obtain ⟨k, hkT, hmax⟩ := T.exists_max_image id hne
  obtain ⟨hk, hb⟩ := mem_filter.1 hkT
  have hkl : k ≤ l := by have := mem_range.1 hk; omega
  rw [hP.inner_fld]
  rcases hkl.lt_or_eq with h | rfl
  · have hs : ∀ j ∈ Ioc k l, ‖P j x‖ ≤ sc x j := fun j hj => by
      obtain ⟨h1, h2⟩ := mem_Ioc.1 hj
      by_contra h3
      rw [not_le] at h3
      have h4 : j ∈ T := mem_filter.2 ⟨mem_range.2 (by omega), le_trans (by nlinarith [sc_pos x j]) h3.le⟩
      exact absurd (hmax j h4) (not_le.2 h1)
    have h1 := term_big δ0 δ1 h x hb hs
    have h2 := single_le_sum (f := fun k => wgt P l x k * ‖P k x‖ ^ 2) (fun k _ => nn k) (mem_range.2 h)
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) ε0.le
    rw [← mul_assoc] at h3
    linarith [sq_nonneg ‖P l x‖]
  · have h1 : (δ * sc x k) ^ 2 ≤ ‖P k x‖ ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
    have h2 : ε * (δ ^ 2 / 2 ^ (k + 1)) ≤ δ ^ 2 := by
      have h3 : δ ^ 2 / 2 ^ (k + 1) ≤ δ ^ 2 := div_le_self (sq_nonneg δ) (one_le_pow₀ one_le_two)
      have h4 : 0 ≤ δ ^ 2 / 2 ^ (k + 1) := by positivity
      nlinarith
    have h5 : ε * (δ ^ 2 / 2 ^ (k + 1)) * sc x k ≤ (δ * sc x k) ^ 2 := by
      rw [mul_pow, sq (sc x k), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h2.trans (le_mul_of_one_le_right (sq_nonneg δ) s1)) (by positivity)
    have h6 : 0 ≤ ε * ∑ j ∈ range k, wgt P k x j * ‖P j x‖ ^ 2 := mul_nonneg ε0.le (sum_nonneg fun j _ => nn j)
    linarith

theorem grow (hP : Blocks P l) (ε0 : 0 < ε) (ε1 : ε ≤ 1) : ∀ K, ∃ R, ∀ x, ⟪x, fld P l ε x⟫ ≤ K → ‖x‖ ≤ R := by
  obtain ⟨c, c0, hc⟩ := lower hP ε0 ε1
  intro K
  obtain ⟨R, hR⟩ := sc_sub (E := E) l (K / c)
  refine ⟨max 1 R, fun x hx => ?_⟩
  rcases le_total ‖x‖ 1 with h | h
  · exact h.trans (le_max_left _ _)
  · exact (hR x (by rw [le_div_iff₀ c0, mul_comm]; exact (hc x h).trans hx)).trans (le_max_right _ _)

/-- **The block theorem.** `Φ` is the data part of the potential and `R` the prior. Along the output block `P l x` the data part increases
by at least `A x - C`. Along the block `P k x` it decreases by at most `C (1 + A x) ∏_{k < j ≤ l} (1 + |P j x|)`. The prior increases by at
least `ρ |P k x|² - C` along every block. Then `Φ + R` is a model with the field `fld P l ε`, for every small `ε`. -/
theorem model [FiniteDimensional ℝ E] (hP : Blocks P l) {Φ R A : E → ℝ} {ρ C : ℝ} (ρ0 : 0 < ρ) (C0 : 0 ≤ C)
    (sm : Sm (fun x => Φ x + R x) fun x => Φ x + R x) (one : ∀ x, 1 ≤ Φ x + R x) (dΦ : Differentiable ℝ Φ)
    (dR : Differentiable ℝ R) (low : ∀ x, ρ * ‖x‖ ^ 2 ≤ Φ x + R x + C) (A0 : ∀ x, 0 ≤ A x)
    (top : ∀ x, A x ≤ fderiv ℝ Φ x (P l x) + C)
    (inner : ∀ k < l, ∀ x, -(C * (1 + A x) * ∏ j ∈ Ioc k l, (1 + ‖P j x‖)) ≤ fderiv ℝ Φ x (P k x))
    (prior : ∀ k ≤ l, ∀ x, ρ * ‖P k x‖ ^ 2 ≤ fderiv ℝ R x (P k x) + C) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (ε2 : ε * (l * C) ≤ 1) :
    Model (fun x => Φ x + R x) (fld P l ε) := by
  refine model_of sm one (C := 2 * C + 2) ρ0 (fun x => (low x).trans (by linarith)) (fld_lip hP) (hP.fld_size ε0.le ε1)
    (grow hP ε0 ε1) fun x => ?_
  have e : fderiv ℝ (fun x => Φ x + R x) x (fld P l ε x) = fderiv ℝ Φ x (P l x) + fderiv ℝ R x (P l x) +
      ε * ∑ k ∈ range l, wgt P l x k * (fderiv ℝ Φ x (P k x) + fderiv ℝ R x (P k x)) := by
    rw [fderiv_fun_add (dΦ x) (dR x), fld]
    change fderiv ℝ Φ x _ + fderiv ℝ R x _ = _
    simp only [map_add, map_smul, map_sum, smul_eq_mul, mul_add, sum_add_distrib]
    ring
  have h1 : ∀ k ∈ range l, ρ * (wgt P l x k * ‖P k x‖ ^ 2) - C * (2 + A x) ≤
      wgt P l x k * (fderiv ℝ Φ x (P k x) + fderiv ℝ R x (P k x)) := fun k hk => by
    have hk' := mem_range.1 hk
    have w0 := wgt_nonneg (P := P) (l := l) x k
    have w1 := wgt_le_one (P := P) (l := l) x k
    have a1 := mul_le_mul_of_nonneg_left (inner k hk' x) w0
    have a2 := mul_le_mul_of_nonneg_left (prior k hk'.le x) w0
    have a3 := mul_le_mul_of_nonneg_left (wgt_prod (P := P) (l := l) x k) (mul_nonneg C0 (by linarith [A0 x] : 0 ≤ 1 + A x))
    have a4 : wgt P l x k * C ≤ C := mul_le_of_le_one_left C0 w1
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left (sum_le_sum h1) ε0.le
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right ε2 (by linarith [A0 x] : 0 ≤ 2 + A x)
  rw [e, hP.inner_fld]
  linarith [top x, prior l le_rfl x]

end RTS.MdlNetField
