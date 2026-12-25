import RTS.Models.Posteriors.ModelTools

/-!
# A descent field for potentials with a triangular block structure

The vector `x` consists of blocks `x_0, …, x_l`, where `x_l` is the output layer of a network and `x_0` its first layer. The data part
`Φ` of the potential increases along `x_l`, and along `x_k` it decreases at most by a multiple of `(1 + A) ∏_{k < j ≤ l} (1 + |x_j|)`,
where `A` is the gain along `x_l`. The scales `s_0 = (1 + |x|²)^{1/2}` and `s_{k+1} = s_k^{1/2}` belong to the blocks, and the field is
`F x = x_l + ε ∑_{k < l} s_k / ((s_k + |x_k|) ∏_{k < j ≤ l} (s_j + |x_j|)) x_k`.
* `fld_lip`: the field is Lipschitz, because every division by `s_j + |x_j|` turns the bound `s_{j-1} = s_j²` into the bound `s_j`.
* `grow`: the function `⟪x, F x⟫` tends to infinity.
* `model`: the potential with a Gaussian prior is a model in the sense of `MdlDefs.Model`.
-/

open Real Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNetBlock

open MdlDefs MdlNetBase

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The maps `P 0, …, P l` split every vector into orthogonal blocks. -/
structure Blocks (P : ℕ → E →L[ℝ] E) (l : ℕ) : Prop where
  sum : ∀ x, ∑ k ∈ range (l + 1), P k x = x
  orth : ∀ j k, j ≠ k → ∀ x y, ⟪P j x, P k y⟫ = 0

/-- The scales `s_0 = (1 + |x|²)^{1/2}` and `s_{k+1} = s_k^{1/2}`. -/
noncomputable def sc (x : E) : ℕ → ℝ
  | 0 => √(1 + ‖x‖ ^ 2)
  | k + 1 => √(sc x k)

/-- The denominators `s_k + |x_k|`. -/
noncomputable def den (P : ℕ → E →L[ℝ] E) (x : E) (k : ℕ) : ℝ := sc x k + ‖P k x‖

/-- The weight `s_k / ((s_k + |x_k|) ∏_{k < j ≤ l} (s_j + |x_j|))` of the block `k < l`. -/
noncomputable def wgt (P : ℕ → E →L[ℝ] E) (l : ℕ) (x : E) (k : ℕ) : ℝ := sc x k / (den P x k * ∏ j ∈ Ioc k l, den P x j)

/-- **The field**: the output block, and the other blocks with small weights. -/
noncomputable def fld (P : ℕ → E →L[ℝ] E) (l : ℕ) (ε : ℝ) (x : E) : E := P l x + ε • ∑ k ∈ range l, wgt P l x k • P k x

variable {P : ℕ → E →L[ℝ] E} {l : ℕ} {ε : ℝ}

section scales

omit [InnerProductSpace ℝ E] in
theorem one_le_sc (x : E) (k : ℕ) : 1 ≤ sc x k := by
  induction k with
  | zero => exact one_le_sqrt.2 (by nlinarith [sq_nonneg ‖x‖])
  | succ k ih => exact one_le_sqrt.2 ih

omit [InnerProductSpace ℝ E] in
theorem sc_pos (x : E) (k : ℕ) : 0 < sc x k := zero_lt_one.trans_le (one_le_sc x k)

omit [InnerProductSpace ℝ E] in
theorem sc_sq (x : E) (k : ℕ) : sc x (k + 1) ^ 2 = sc x k := sq_sqrt (sc_pos x k).le

omit [InnerProductSpace ℝ E] in
theorem sc_zero_sq (x : E) : sc x 0 ^ 2 = 1 + ‖x‖ ^ 2 := sq_sqrt (by positivity)

omit [InnerProductSpace ℝ E] in
theorem sc_le (x : E) (k : ℕ) : sc x k ≤ sc x 0 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (by nlinarith [sc_sq x k, one_le_sc x (k + 1)] : sc x (k + 1) ≤ sc x k).trans ih

omit [InnerProductSpace ℝ E] in
theorem sc_lip (x y : E) (k : ℕ) : |sc x k - sc y k| ≤ ‖x - y‖ := by
  induction k with
  | zero =>
    have h1 := sc_zero_sq x
    have h2 := sc_zero_sq y
    have p1 := sc_pos x 0
    have p2 := sc_pos y 0
    have h3 : ‖x‖ ≤ sc x 0 := le_sqrt_of_sq_le (by linarith)
    have h4 : ‖y‖ ≤ sc y 0 := le_sqrt_of_sq_le (by linarith)
    refine le_trans ?_ (abs_norm_sub_norm_le x y)
    have h5 : |sc x 0 - sc y 0| * (sc x 0 + sc y 0) = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
      rw [← abs_of_pos (show 0 < sc x 0 + sc y 0 by positivity), ← abs_mul,
        ← abs_of_nonneg (show 0 ≤ ‖x‖ + ‖y‖ by positivity), ← abs_mul]
      congr 1
      nlinarith
    have h6 : |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) ≤ |‖x‖ - ‖y‖| * (sc x 0 + sc y 0) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    exact le_of_mul_le_mul_right (h5.trans_le h6) (by positivity)
  | succ k ih =>
    have h1 := one_le_sc x (k + 1)
    have h2 := one_le_sc y (k + 1)
    refine le_trans ?_ ih
    rw [← sc_sq x k, ← sc_sq y k, sq_sub_sq, abs_mul, abs_of_pos (by linarith : 0 < sc x (k + 1) + sc y (k + 1))]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith)

omit [InnerProductSpace ℝ E] in
/-- Sets on which a scale is bounded are bounded. -/
theorem sc_sub (k : ℕ) : ∀ K : ℝ, ∃ R, ∀ x : E, sc x k ≤ K → ‖x‖ ≤ R := by
  induction k with
  | zero => exact fun K => ⟨K, fun x hx => (le_sqrt_of_sq_le (by linarith : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2)).trans hx⟩
  | succ k ih =>
    intro K
    obtain ⟨R, hR⟩ := ih (K ^ 2)
    exact ⟨R, fun x hx => hR x (by rw [← sc_sq]; exact pow_le_pow_left₀ (sc_pos x _).le hx 2)⟩

omit [InnerProductSpace ℝ E] in
/-- `s_k = s_{k+1} ⋯ s_n · s_n`. -/
theorem sc_prod (x : E) {k n : ℕ} (h : k ≤ n) : sc x k = (∏ j ∈ Ioc k n, sc x j) * sc x n := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [prod_Ioc_succ_top hn, ih]
    rw [← sc_sq x n]
    ring

theorem sc_le_den (x : E) (k : ℕ) : sc x k ≤ den P x k := le_add_of_nonneg_right (norm_nonneg _)

theorem den_pos (x : E) (k : ℕ) : 0 < den P x k := (sc_pos x k).trans_le (sc_le_den x k)

theorem one_le_den (x : E) (k : ℕ) : 1 ≤ den P x k := (one_le_sc x k).trans (sc_le_den x k)

theorem prod_den_pos (x : E) (s : Finset ℕ) : 0 < ∏ j ∈ s, den P x j := prod_pos fun j _ => den_pos x j

theorem one_le_prod_den (x : E) (s : Finset ℕ) : 1 ≤ ∏ j ∈ s, den P x j :=
  one_le_prod₀ fun j _ => one_le_den x j

theorem wgt_nonneg (x : E) (k : ℕ) : 0 ≤ wgt P l x k :=
  div_nonneg (sc_pos x k).le (mul_pos (den_pos x k) (prod_den_pos x _)).le

/-- The weights compensate the products in the hypothesis of `model`. -/
theorem wgt_prod (x : E) (k : ℕ) : wgt P l x k * ∏ j ∈ Ioc k l, (1 + ‖P j x‖) ≤ 1 := by
  have h1 : ∏ j ∈ Ioc k l, (1 + ‖P j x‖) ≤ ∏ j ∈ Ioc k l, den P x j :=
    prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by unfold den; linarith [one_le_sc x j]
  have h2 := prod_den_pos (P := P) x (Ioc k l)
  rw [wgt, div_mul_eq_mul_div, div_le_one (mul_pos (den_pos x k) h2)]
  exact mul_le_mul (sc_le_den x k) h1 (prod_nonneg fun _ _ => by positivity) (den_pos x k).le

theorem wgt_le_one (x : E) (k : ℕ) : wgt P l x k ≤ 1 := by
  rw [wgt, div_le_one (mul_pos (den_pos x k) (prod_den_pos x _))]
  exact (sc_le_den x k).trans (le_mul_of_one_le_right (den_pos x k).le (one_le_prod_den x _))

end scales

section blocks
variable (hP : Blocks P l)
include hP

theorem Blocks.inner_self {k : ℕ} (hk : k ≤ l) (x : E) : ⟪x, P k x⟫ = ‖P k x‖ ^ 2 := by
  conv_lhs => rw [← hP.sum x]
  rw [sum_inner, sum_eq_single k (fun j _ hj => hP.orth j k hj _ _) fun h => absurd (mem_range.2 (by omega)) h, hP.sum x,
    real_inner_self_eq_norm_sq]

theorem Blocks.norm_sq (x : E) : ‖x‖ ^ 2 = ∑ k ∈ range (l + 1), ‖P k x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [← hP.sum x]
  rw [hP.sum x]
  nth_rewrite 2 [← hP.sum x]
  rw [inner_sum]
  exact sum_congr rfl fun k hk => hP.inner_self (by have := mem_range.1 hk; omega) x

theorem Blocks.norm_le {k : ℕ} (hk : k ≤ l) (x : E) : ‖P k x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg x)
  rw [hP.norm_sq x]
  exact single_le_sum (f := fun k => ‖P k x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 (by omega))

theorem Blocks.diff {k : ℕ} (hk : k ≤ l) (x y : E) : ‖P k x - P k y‖ ≤ ‖x - y‖ := by
  rw [← map_sub]; exact hP.norm_le hk _

theorem Blocks.den_lip {k : ℕ} (hk : k ≤ l) (x y : E) : |den P x k - den P y k| ≤ 2 * ‖x - y‖ := by
  have h1 := sc_lip x y k
  have h2 := (abs_norm_sub_norm_le (P k x) (P k y)).trans (hP.diff hk x y)
  have h3 : den P x k - den P y k = (sc x k - sc y k) + (‖P k x‖ - ‖P k y‖) := by unfold den; ring
  rw [h3]
  exact (abs_add_le _ _).trans (by linarith)

/-- The product with the field. -/
theorem Blocks.inner_fld (x : E) : ⟪x, fld P l ε x⟫ = ‖P l x‖ ^ 2 + ε * ∑ k ∈ range l, wgt P l x k * ‖P k x‖ ^ 2 := by
  rw [fld, inner_add_right, hP.inner_self le_rfl, inner_smul_right, inner_sum]
  congr 2
  exact sum_congr rfl fun k hk => by rw [inner_smul_right, hP.inner_self (mem_range.1 hk).le]

theorem Blocks.fld_size (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1) (x : E) : ‖fld P l ε x‖ ^ 2 ≤ ⟪x, fld P l ε x⟫ := by
  have h1 : ⟪P l x, ∑ k ∈ range l, wgt P l x k • P k x⟫ = 0 := by
    rw [inner_sum]
    exact sum_eq_zero fun k hk => by rw [inner_smul_right, hP.orth l k (mem_range.1 hk).ne', mul_zero]
  have h2 : ‖∑ k ∈ range l, wgt P l x k • P k x‖ ^ 2 = ∑ k ∈ range l, wgt P l x k ^ 2 * ‖P k x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun k hk => ?_
    rw [inner_sum, sum_eq_single k (fun j _ hj => by
      rw [inner_smul_left, inner_smul_right, hP.orth k j hj.symm, mul_zero, mul_zero]) fun h => absurd hk h,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    ring
  have h3 : ‖fld P l ε x‖ ^ 2 = ‖P l x‖ ^ 2 + ε ^ 2 * ∑ k ∈ range l, wgt P l x k ^ 2 * ‖P k x‖ ^ 2 := by
    rw [fld, norm_add_sq_real, inner_smul_right, h1, norm_smul, mul_pow, h2, norm_eq_abs, sq_abs]
    ring
  rw [h3, hP.inner_fld]
  have h4 : ∑ k ∈ range l, wgt P l x k ^ 2 * ‖P k x‖ ^ 2 ≤ ∑ k ∈ range l, wgt P l x k * ‖P k x‖ ^ 2 :=
    sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
      (by nlinarith [wgt_nonneg (P := P) (l := l) x k, wgt_le_one (P := P) (l := l) x k]) (sq_nonneg _)
  have h5 : 0 ≤ ∑ k ∈ range l, wgt P l x k ^ 2 * ‖P k x‖ ^ 2 := sum_nonneg fun k _ => by positivity
  have h6 : ε ^ 2 ≤ ε := by nlinarith
  linarith [mul_le_mul_of_nonneg_right h6 h5, mul_le_mul_of_nonneg_left h4 ε0]

end blocks

section lipschitz

/-- `y ↦ s y / (s + |y|)` as a function of `y` and `s`. -/
theorem cap_lip {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s') (y y' : E) :
    ‖(s / (s + ‖y‖)) • y - (s' / (s' + ‖y'‖)) • y'‖ ≤ 2 * ‖y - y'‖ + |s - s'| := by
  have p : 0 < s + ‖y‖ := by positivity
  have p' : 0 < s' + ‖y'‖ := by positivity
  have e : (s / (s + ‖y‖)) • y - (s' / (s' + ‖y'‖)) • y' = (s / (s + ‖y‖)) • (y - y') +
      (s / (s + ‖y‖) - s' / (s' + ‖y'‖)) • y' := by module
  have a1 : ‖(s / (s + ‖y‖)) • (y - y')‖ ≤ ‖y - y'‖ := by
    rw [norm_smul, norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one p).2 (by linarith [norm_nonneg y]))
  have a2 : ‖(s / (s + ‖y‖) - s' / (s' + ‖y'‖)) • y'‖ ≤ ‖y - y'‖ + |s - s'| := by
    have h1 : |s * (s' + ‖y'‖) - (s + ‖y‖) * s'| ≤ (s + ‖y‖) * (‖y - y'‖ + |s - s'|) := by
      have h2 : s * (s' + ‖y'‖) - (s + ‖y‖) * s' = s * (‖y'‖ - ‖y‖) + (s - s') * ‖y‖ := by ring
      have h3 := abs_norm_sub_norm_le y' y
      rw [norm_sub_rev] at h3
      rw [h2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hs, abs_of_nonneg (norm_nonneg y)]
      nlinarith [mul_le_mul_of_nonneg_left h3 hs.le, mul_nonneg (norm_nonneg y) (norm_nonneg (y - y')),
        mul_nonneg hs.le (abs_nonneg (s - s'))]
    rw [norm_smul, norm_eq_abs, div_sub_div _ _ p.ne' p'.ne', abs_div, abs_of_pos (mul_pos p p'), div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos p p')]
    calc |s * (s' + ‖y'‖) - (s + ‖y‖) * s'| * ‖y'‖ ≤ (s + ‖y‖) * (‖y - y'‖ + |s - s'|) * (s' + ‖y'‖) :=
          mul_le_mul h1 (by linarith) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

/-- **Division by a Lipschitz function.** If `|u| ≤ w²` and `v ≥ w ≥ 1`, then `u / v` is Lipschitz. -/
theorem quot_lip {u : E → E} {v w : E → ℝ} {a b : ℝ} (b0 : 0 ≤ b) (w1 : ∀ x, 1 ≤ w x) (vw : ∀ x, w x ≤ v x)
    (uw : ∀ x, ‖u x‖ ≤ w x ^ 2) (hu : ∀ x y, ‖u x - u y‖ ≤ a * ‖x - y‖) (hv : ∀ x y, |v x - v y| ≤ b * ‖x - y‖) (x y : E) :
    ‖(v x)⁻¹ • u x - (v y)⁻¹ • u y‖ ≤ (a + b) * ‖x - y‖ := by
  have key : ∀ x y, w y ≤ w x → ‖(v x)⁻¹ • u x - (v y)⁻¹ • u y‖ ≤ (a + b) * ‖x - y‖ := fun x y h => by
    have px : 0 < v x := by linarith [w1 x, vw x]
    have py : 0 < v y := by linarith [w1 y, vw y]
    have e : (v x)⁻¹ • u x - (v y)⁻¹ • u y = (v x)⁻¹ • (u x - u y) + ((v x)⁻¹ - (v y)⁻¹) • u y := by module
    have a1 : ‖(v x)⁻¹ • (u x - u y)‖ ≤ a * ‖x - y‖ := by
      rw [norm_smul, norm_inv, norm_eq_abs, abs_of_pos px]
      exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ((w1 x).trans (vw x)))).trans (hu x y)
    have a2 : ‖((v x)⁻¹ - (v y)⁻¹) • u y‖ ≤ b * ‖x - y‖ := by
      rw [norm_smul, norm_eq_abs, inv_sub_inv px.ne' py.ne', abs_div, abs_of_pos (mul_pos px py), div_mul_eq_mul_div,
        div_le_iff₀ (mul_pos px py), abs_sub_comm]
      refine mul_le_mul (hv x y) ((uw y).trans ?_) (norm_nonneg _) (by positivity)
      rw [sq]
      exact mul_le_mul (h.trans (vw x)) (vw y) (by linarith [w1 y]) px.le
    rw [e, add_mul]
    exact (norm_add_le _ _).trans (add_le_add a1 a2)
  rcases le_total (w y) (w x) with h | h
  · exact key x y h
  · rw [norm_sub_rev, norm_sub_rev x y]; exact key y x h

variable (hP : Blocks P l)
include hP

/-- One block, divided by the first denominators. -/
theorem part_lip {k : ℕ} (hk : k ≤ l) {n : ℕ} (hn : k ≤ n) : n ≤ l →
    (∀ x, ‖(∏ j ∈ Ioc k n, den P x j)⁻¹ • (sc x k / den P x k) • P k x‖ ≤ sc x n) ∧
    ∃ a : ℝ, ∀ x y, ‖(∏ j ∈ Ioc k n, den P x j)⁻¹ • (sc x k / den P x k) • P k x -
      (∏ j ∈ Ioc k n, den P y j)⁻¹ • (sc y k / den P y k) • P k y‖ ≤ a * ‖x - y‖ := by
  induction n, hn using Nat.le_induction with
  | base =>
    intro _
    refine ⟨fun x => ?_, 3, fun x y => ?_⟩
    · rw [Ioc_self, prod_empty, inv_one, one_smul, norm_smul, norm_eq_abs, abs_of_nonneg (div_nonneg (sc_pos x k).le
        (den_pos x k).le), div_mul_eq_mul_div, div_le_iff₀ (den_pos x k)]
      exact mul_le_mul_of_nonneg_left (by unfold den; linarith [sc_pos x k]) (sc_pos x k).le
    · simp only [Ioc_self, prod_empty, inv_one, one_smul]
      have h1 := cap_lip (sc_pos x k) (sc_pos y k) (P k x) (P k y)
      have h2 := hP.diff hk x y
      have h3 := sc_lip x y k
      unfold den
      linarith
  | succ n hn ih =>
    intro hl
    obtain ⟨h1, a, h2⟩ := ih (by omega)
    have e : ∀ x, (∏ j ∈ Ioc k (n + 1), den P x j)⁻¹ • (sc x k / den P x k) • P k x =
        (den P x (n + 1))⁻¹ • (∏ j ∈ Ioc k n, den P x j)⁻¹ • (sc x k / den P x k) • P k x := fun x => by
      rw [prod_Ioc_succ_top hn, mul_inv, mul_comm, mul_smul]
    have h3 : ∀ x, ‖(∏ j ∈ Ioc k n, den P x j)⁻¹ • (sc x k / den P x k) • P k x‖ ≤ sc x (n + 1) ^ 2 := fun x => by
      rw [sc_sq]; exact h1 x
    refine ⟨fun x => ?_, a + 2, fun x y => ?_⟩
    · rw [e, norm_smul, norm_inv, norm_eq_abs, abs_of_pos (den_pos x _), inv_mul_le_iff₀ (den_pos x _)]
      refine (h3 x).trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (sc_le_den x _) (sc_pos x _).le
    · rw [e, e]
      exact quot_lip (w := fun x => sc x (n + 1)) zero_le_two (fun x => one_le_sc x _) (fun x => sc_le_den x _) h3 h2
        (hP.den_lip hl) x y

/-- **The field is Lipschitz.** -/
theorem fld_lip : ∃ ℓ : ℝ, ∀ x y, ‖fld P l ε x - fld P l ε y‖ ≤ ℓ * ‖x - y‖ := by
  have h : ∀ k ∈ range l, ∃ a : ℝ, ∀ x y, ‖wgt P l x k • P k x - wgt P l y k • P k y‖ ≤ a * ‖x - y‖ := fun k hk => by
    have hk' := (mem_range.1 hk).le
    obtain ⟨a, ha⟩ := (part_lip hP hk' hk' le_rfl).2
    refine ⟨a, fun x y => ?_⟩
    have e : ∀ x, wgt P l x k • P k x = (∏ j ∈ Ioc k l, den P x j)⁻¹ • (sc x k / den P x k) • P k x := fun x => by
      rw [smul_smul]; congr 1
      have h1 := (den_pos (P := P) x k).ne'
      have h2 := (prod_den_pos (P := P) x (Ioc k l)).ne'
      unfold wgt; field_simp
    rw [e, e]; exact ha x y
  choose! a ha using h
  refine ⟨1 + |ε| * ∑ k ∈ range l, a k, fun x y => ?_⟩
  have e : fld P l ε x - fld P l ε y = (P l x - P l y) + ε • ∑ k ∈ range l, (wgt P l x k • P k x - wgt P l y k • P k y) := by
    rw [sum_sub_distrib, fld, fld]; module
  rw [e, add_mul, one_mul]
  refine (norm_add_le _ _).trans (add_le_add (hP.diff le_rfl x y) ?_)
  rw [norm_smul, norm_eq_abs, mul_assoc, sum_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun k hk => ha k hk x y)) (abs_nonneg _)

end lipschitz

end RTS.MdlNetBlock
