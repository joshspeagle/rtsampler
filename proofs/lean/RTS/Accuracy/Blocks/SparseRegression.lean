import RTS.Accuracy.Blocks.DelocalizedEntries
import RTS.Accuracy.Blocks.BlockOwnErrors

/-!
# Sparse regression: the conditions for every dimension (paper: text after `thm:delocal`)

The potential is `∑ i, ℓ_i(a_i · x) + λ |x|² / 2`. In an orthonormal basis the vectors `a i` have entries of size at most one, every vector
has at most `k` entries, and every coordinate occurs in at most `q` vectors (`Sparse`). The batch consists of uniform draws from all data.
* `ridge_one`, `ridge_two`: the first two derivatives of the score.
* `err_le`, `err_sum`: the entries of the errors of the scores.
* `ridge_entries`: the conditions `BlkEntry.Entries` with constants that contain `λ`, `k`, `q`, bounds for the functions `ℓ_i` and the
  quotient of the number of data and the size of the batch. The dimension and the number of data do not enter in another way.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkSparse

open MinibatchBias BatchVar ExplAlgo BlkEntry
open LogisticBias (full err)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {α : Type*} [Fintype α] [DecidableEq α]
  {e : OrthonormalBasis α ℝ E} {ι : Type*} [Fintype ι] {a : ι → E} {k q : ℕ}

/-- **Sparse data** in the basis `e`: entries of size at most one, at most `k` entries in every vector, and every coordinate occurs in at
most `q` vectors. -/
structure Sparse (e : OrthonormalBasis α ℝ E) (a : ι → E) (k q : ℕ) : Prop where
  one : 1 ≤ k
  le : ∀ i j, |⟪a i, e j⟫| ≤ 1
  row : ∀ i, (univ.filter fun j => ⟪a i, e j⟫ ≠ 0).card ≤ k
  col : ∀ j, (univ.filter fun i => ⟪a i, e j⟫ ≠ 0).card ≤ q

theorem abs_ite {v : ℝ} (h : |v| ≤ 1) : |v| ≤ if v ≠ 0 then 1 else 0 := by
  split_ifs with c
  · exact h
  · rw [not_ne_iff.mp c, abs_zero]

theorem card_sum {β : Type*} [Fintype β] {v : β → ℝ} (h : ∀ j, |v j| ≤ 1) : ∑ j, |v j| ≤ (univ.filter fun j => v j ≠ 0).card := by
  refine (sum_le_sum fun j _ => abs_ite (h j)).trans_eq ?_
  rw [sum_boole]

theorem Sparse.sum_row (H : Sparse e a k q) (i : ι) : ∑ j, |⟪a i, e j⟫| ≤ k :=
  (card_sum (H.le i)).trans (by exact_mod_cast H.row i)

theorem Sparse.sum_col (H : Sparse e a k q) (j : α) : ∑ i, |⟪a i, e j⟫| ≤ q :=
  (card_sum fun i => H.le i j).trans (by exact_mod_cast H.col j)

/-- The entries of one vector outside one of its coordinates. -/
theorem Sparse.sum_off (H : Sparse e a k q) (i : ι) (j : α) :
    |⟪a i, e j⟫| * ∑ l ∈ univ.erase j, |⟪a i, e l⟫| ≤ |⟪a i, e j⟫| * (k - 1) := by
  by_cases c : ⟪a i, e j⟫ = 0
  · rw [c, abs_zero, zero_mul, zero_mul]
  · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : ∑ l ∈ univ.erase j, |⟪a i, e l⟫| ≤ ∑ l ∈ univ.erase j, if ⟪a i, e l⟫ ≠ 0 then (1 : ℝ) else 0 :=
      sum_le_sum fun l _ => abs_ite (H.le i l)
    have h2 := add_sum_erase univ (fun l => if ⟪a i, e l⟫ ≠ 0 then (1 : ℝ) else 0) (mem_univ j)
    beta_reduce at h2
    rw [if_pos c] at h2
    have h3 : ((univ.filter fun j => ⟪a i, e j⟫ ≠ 0).card : ℝ) ≤ k := by exact_mod_cast H.row i
    rw [← sum_boole] at h3
    linarith

theorem Sparse.total (H : Sparse e a k q) : ∑ j, ∑ i, |⟪a i, e j⟫| ≤ Fintype.card ι * k := by
  rw [Finset.sum_comm]
  refine (sum_le_sum fun i _ => H.sum_row i).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]

/-! ### The derivatives of the score -/

section derivatives
variable {g g' g'' : ι → ℝ → ℝ} {lam : ℝ}

/-- The first derivative of the score. -/
theorem ridge_one (h1 : ∀ i t, HasDerivAt (g i) (g' i t) t) (x : E) :
    HasFDerivAt (full (fun i x => g i ⟪a i, x⟫ • a i) lam)
      (∑ i, g' i ⟪a i, x⟫ • (innerSL ℝ (a i)).smulRight (a i) - lam • ContinuousLinearMap.id ℝ E) x := by
  have r : ∀ i, HasFDerivAt (fun x => g i ⟪a i, x⟫ • a i) (g' i ⟪a i, x⟫ • (innerSL ℝ (a i)).smulRight (a i)) x := fun i => by
    have := ((h1 i ⟪a i, x⟫).comp_hasFDerivAt x (innerSL ℝ (a i)).hasFDerivAt).smul_const (a i)
    refine this.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, smul_smul]
  exact (HasFDerivAt.fun_sum fun i _ => r i).sub ((hasFDerivAt_id x).const_smul lam)

/-- The second derivative of the score. -/
theorem ridge_two (h1 : ∀ i t, HasDerivAt (g i) (g' i t) t) (h2 : ∀ i t, HasDerivAt (g' i) (g'' i t) t) (x : E) :
    HasFDerivAt (fderiv ℝ (full (fun i x => g i ⟪a i, x⟫ • a i) lam))
      (∑ i, (g'' i ⟪a i, x⟫ • innerSL ℝ (a i)).smulRight ((innerSL ℝ (a i)).smulRight (a i))) x := by
  have e : fderiv ℝ (full (fun i x => g i ⟪a i, x⟫ • a i) lam) =
      fun x => ∑ i, g' i ⟪a i, x⟫ • (innerSL ℝ (a i)).smulRight (a i) - lam • ContinuousLinearMap.id ℝ E :=
    funext fun x => (ridge_one h1 x).fderiv
  rw [e]
  have r : ∀ i, HasFDerivAt (fun x => g' i ⟪a i, x⟫ • (innerSL ℝ (a i)).smulRight (a i))
      ((g'' i ⟪a i, x⟫ • innerSL ℝ (a i)).smulRight ((innerSL ℝ (a i)).smulRight (a i))) x := fun i => by
    obtain ⟨T, hT⟩ : ∃ T : E →L[ℝ] E, T = (innerSL ℝ (a i)).smulRight (a i) := ⟨_, rfl⟩
    rw [← hT]
    exact ((h2 i ⟪a i, x⟫).comp_hasFDerivAt x (innerSL ℝ (a i)).hasFDerivAt).smul_const T
  exact (HasFDerivAt.fun_sum fun i _ => r i).sub_const _

/-- The entries of the Hessian. -/
theorem one_entry (h1 : ∀ i t, HasDerivAt (g i) (g' i t) t) (x : E) (j l : α) :
    ⟪fderiv ℝ (full (fun i x => g i ⟪a i, x⟫ • a i) lam) x (e j), e l⟫ =
      ∑ i, g' i ⟪a i, x⟫ * (⟪a i, e j⟫ * ⟪a i, e l⟫) - lam * ⟪e j, e l⟫ := by
  rw [(ridge_one h1 x).fderiv]
  simp only [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, inner_sub_left, sum_inner, inner_smul_left, conj_trivial]

/-- The third derivatives of the potential. -/
theorem two_entry (h1 : ∀ i t, HasDerivAt (g i) (g' i t) t) (h2 : ∀ i t, HasDerivAt (g' i) (g'' i t) t) (x : E) (j l m : α) :
    ⟪fderiv ℝ (fderiv ℝ (full (fun i x => g i ⟪a i, x⟫ • a i) lam)) x (e j) (e l), e m⟫ =
      ∑ i, g'' i ⟪a i, x⟫ * (⟪a i, e j⟫ * (⟪a i, e l⟫ * ⟪a i, e m⟫)) := by
  rw [(ridge_two h1 h2 x).fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, sum_inner,
    inner_smul_left, conj_trivial, smul_eq_mul]
  exact sum_congr rfl fun i _ => by ring

/-- A sum over two indices of a product is a square. -/
theorem sq_two (v : α → ℝ) (c : ℝ) : ∑ l, ∑ m, c * (|v l| * |v m|) = c * (∑ l, |v l|) ^ 2 := by
  rw [pow_two, sum_mul_sum, mul_sum]; exact sum_congr rfl fun l _ => by rw [mul_sum]

/-- **The third derivatives**, summed over two indices. -/
theorem third_le (H : Sparse e a k q) (h1 : ∀ i t, HasDerivAt (g i) (g' i t) t) (h2 : ∀ i t, HasDerivAt (g' i) (g'' i t) t) {c₃ : ℝ}
    (b2 : ∀ i t, |g'' i t| ≤ c₃) (c0 : 0 ≤ c₃) (x : E) (j : α) :
    ∑ l, ∑ m, |⟪fderiv ℝ (fderiv ℝ (full (fun i x => g i ⟪a i, x⟫ • a i) lam)) x (e j) (e l), e m⟫| ≤ c₃ * q * k ^ 2 := by
  have p : ∀ l m, |⟪fderiv ℝ (fderiv ℝ (full (fun i x => g i ⟪a i, x⟫ • a i) lam)) x (e j) (e l), e m⟫| ≤
      ∑ i, c₃ * |⟪a i, e j⟫| * (|⟪a i, e l⟫| * |⟪a i, e m⟫|) := fun l m => by
    rw [two_entry h1 h2]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (b2 i _) (abs_nonneg _)) (by positivity)
  refine (sum_le_sum fun l _ => sum_le_sum fun m _ => p l m).trans ?_
  have sw : ∑ l, ∑ m, ∑ i, c₃ * |⟪a i, e j⟫| * (|⟪a i, e l⟫| * |⟪a i, e m⟫|) =
      ∑ i, c₃ * |⟪a i, e j⟫| * (∑ l, |⟪a i, e l⟫|) ^ 2 := by
    rw [show ∑ l, ∑ m, ∑ i, c₃ * |⟪a i, e j⟫| * (|⟪a i, e l⟫| * |⟪a i, e m⟫|) =
      ∑ l, ∑ i, ∑ m, c₃ * |⟪a i, e j⟫| * (|⟪a i, e l⟫| * |⟪a i, e m⟫|) from sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
    exact sum_congr rfl fun i _ => sq_two (fun l => ⟪a i, e l⟫) _
  rw [sw]
  calc ∑ i, c₃ * |⟪a i, e j⟫| * (∑ l, |⟪a i, e l⟫|) ^ 2 ≤ ∑ i, c₃ * |⟪a i, e j⟫| * (k : ℝ) ^ 2 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sum_nonneg fun l _ => abs_nonneg _) (H.sum_row i) 2) (by positivity)
    _ = c₃ * (∑ i, |⟪a i, e j⟫|) * (k : ℝ) ^ 2 := by rw [mul_sum, sum_mul]
    _ ≤ c₃ * q * k ^ 2 := by gcongr; exact H.sum_col j

end derivatives

/-! ### The errors of the scores -/

section errors
variable {g : ι → ℝ → ℝ}

/-- One entry of the error of one score, for uniform draws from all data. -/
theorem err_entry (x : E) (i : ι) (j : α) : ⟪err (fun i x => g i ⟪a i, x⟫ • a i) i x, e j⟫ =
    Fintype.card ι * (g i ⟪a i, x⟫ * ⟪a i, e j⟫) - ∑ l, g l ⟪a l, x⟫ * ⟪a l, e j⟫ := by
  simp only [err, inner_sub_left, sum_inner, inner_smul_left, conj_trivial]

theorem err_le (b0 : ∀ i t, |g i t| ≤ 1) (x : E) (i : ι) (j : α) : |⟪err (fun i x => g i ⟪a i, x⟫ • a i) i x, e j⟫| ≤
    Fintype.card ι * |⟪a i, e j⟫| + ∑ l, |⟪a l, e j⟫| := by
  have o : ∀ l, |g l ⟪a l, x⟫ * ⟪a l, e j⟫| ≤ |⟪a l, e j⟫| := fun l => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (b0 l _)
  rw [err_entry]
  refine (abs_sub _ _).trans (add_le_add ?_ ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => o l)))
  rw [abs_mul, Nat.abs_cast]; exact mul_le_mul_of_nonneg_left (o i) (Nat.cast_nonneg _)

/-- The entries of one error, summed over the coordinates. -/
theorem err_sum (H : Sparse e a k q) (b0 : ∀ i t, |g i t| ≤ 1) (x : E) (i : ι) :
    ∑ j, |⟪err (fun i x => g i ⟪a i, x⟫ • a i) i x, e j⟫| ≤ 2 * Fintype.card ι * k := by
  refine (sum_le_sum fun j _ => err_le b0 x i j).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  have := mul_le_mul_of_nonneg_left (H.sum_row i) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  linarith [H.total]

/-- The entries of all errors in one coordinate. -/
theorem err_col (H : Sparse e a k q) (b0 : ∀ i t, |g i t| ≤ 1) (x : E) (j : α) :
    ∑ i, |⟪err (fun i x => g i ⟪a i, x⟫ • a i) i x, e j⟫| ≤ 2 * Fintype.card ι * q := by
  refine (sum_le_sum fun i _ => err_le b0 x i j).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  have := mul_le_mul_of_nonneg_left (H.sum_col j) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
  linarith

variable [Nonempty ι]

/-- **The entries of the covariance** of one error. -/
theorem cov_le (b0 : ∀ i t, |g i t| ≤ 1) (x : E) (j l : α) :
    |⟪Cv (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (fun i => err (fun i x => g i ⟪a i, x⟫ • a i) i x) (e j), e l⟫| ≤
      Fintype.card ι * ∑ i, |⟪a i, e l⟫| * |⟪a i, e j⟫| + (∑ i, |⟪a i, e l⟫|) * ∑ i, |⟪a i, e j⟫| := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have o : ∀ i j, |g i ⟪a i, x⟫ * ⟪a i, e j⟫| ≤ |⟪a i, e j⟫| := fun i j => by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (b0 i _)
  obtain ⟨u, hu⟩ : ∃ u : ι → α → ℝ, u = fun i j => g i ⟪a i, x⟫ * ⟪a i, e j⟫ := ⟨_, rfl⟩
  have k : ⟪Cv (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (fun i => err (fun i x => g i ⟪a i, x⟫ • a i) i x) (e j), e l⟫ =
      Fintype.card ι * ∑ i, u i l * u i j - (∑ i, u i l) * ∑ i, u i j := by
    rw [Cv_apply, sum_inner]
    simp only [inner_smul_left, conj_trivial, err_entry]
    rw [show (fun i => (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι * (g i ⟪a i, x⟫ * ⟪a i, e j⟫) - ∑ l, g l ⟪a l, x⟫ * ⟪a l, e j⟫) *
        (Fintype.card ι * (g i ⟪a i, x⟫ * ⟪a i, e l⟫) - ∑ i, g i ⟪a i, x⟫ * ⟪a i, e l⟫))) = fun i =>
        Fintype.card ι * (u i l * u i j) - u i l * (∑ i, u i j) - (∑ i, u i l) * u i j +
          (Fintype.card ι : ℝ)⁻¹ * ((∑ i, u i l) * ∑ i, u i j) from funext fun i => by simp only [hu]; field_simp; ring]
    rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    field_simp; ring
  rw [k]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, Nat.abs_cast]
    refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)) (Nat.cast_nonneg _)
    rw [abs_mul, hu]; exact mul_le_mul (o i l) (o i j) (abs_nonneg _) (abs_nonneg _)
  · rw [abs_mul, hu]
    exact mul_le_mul ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => o i l))
      ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => o i j)) (abs_nonneg _) (sum_nonneg fun i _ => abs_nonneg _)

/-- **The third moment of one error**, summed over two indices. -/
theorem skew_le (H : Sparse e a k q) (b0 : ∀ i t, |g i t| ≤ 1) (x : E) (j : α) :
    ∑ l, ∑ m, |⟪Tk (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (fun i => err (fun i x => g i ⟪a i, x⟫ • a i) i x) (e j) (e l), e m⟫| ≤
      8 * (Fintype.card ι : ℝ) ^ 2 * q * k ^ 2 := by
  have N0 : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  obtain ⟨z, hz⟩ : ∃ z : ι → α → ℝ, z = fun i j => ⟪err (fun i x => g i ⟪a i, x⟫ • a i) i x, e j⟫ := ⟨_, rfl⟩
  have p : ∀ l m, |⟪Tk (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (fun i => err (fun i x => g i ⟪a i, x⟫ • a i) i x) (e j) (e l), e m⟫| ≤
      ∑ i, (Fintype.card ι : ℝ)⁻¹ * |z i j| * (|z i l| * |z i m|) := fun l m => by
    rw [Tk_in]
    refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [abs_mul, abs_mul, abs_mul, abs_inv, Nat.abs_cast, hz]; ring
  refine (sum_le_sum fun l _ => sum_le_sum fun m _ => p l m).trans ?_
  have sw : ∑ l, ∑ m, ∑ i, (Fintype.card ι : ℝ)⁻¹ * |z i j| * (|z i l| * |z i m|) =
      ∑ i, (Fintype.card ι : ℝ)⁻¹ * |z i j| * (∑ l, |z i l|) ^ 2 := by
    rw [show ∑ l, ∑ m, ∑ i, (Fintype.card ι : ℝ)⁻¹ * |z i j| * (|z i l| * |z i m|) =
      ∑ l, ∑ i, ∑ m, (Fintype.card ι : ℝ)⁻¹ * |z i j| * (|z i l| * |z i m|) from sum_congr rfl fun l _ => Finset.sum_comm, Finset.sum_comm]
    exact sum_congr rfl fun i _ => sq_two (fun l => z i l) _
  rw [sw]
  have r : ∀ i, ∑ l, |z i l| ≤ 2 * Fintype.card ι * k := fun i => by rw [hz]; exact err_sum H b0 x i
  have c : ∑ i, |z i j| ≤ 2 * Fintype.card ι * q := by rw [hz]; exact err_col H b0 x j
  calc ∑ i, (Fintype.card ι : ℝ)⁻¹ * |z i j| * (∑ l, |z i l|) ^ 2
      ≤ ∑ i, (Fintype.card ι : ℝ)⁻¹ * |z i j| * (2 * Fintype.card ι * k) ^ 2 :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun l _ => abs_nonneg _) (r i) 2) (by positivity)
    _ = (Fintype.card ι : ℝ)⁻¹ * (∑ i, |z i j|) * (2 * Fintype.card ι * k) ^ 2 := by rw [mul_sum, sum_mul]
    _ ≤ (Fintype.card ι : ℝ)⁻¹ * (2 * Fintype.card ι * q) * (2 * Fintype.card ι * k) ^ 2 := by gcongr
    _ = 8 * (Fintype.card ι : ℝ) ^ 2 * q * k ^ 2 := by field_simp; ring

end errors

/-! ### The conditions -/

/-- **Sparse data satisfy the conditions** of `BlkEntry.Entries`. The functions `g i` are the negative derivatives of the losses `ℓ_i`, with
`|g i| ≤ 1`, `-c₂ ≤ g i' ≤ 0` and `|g i''| ≤ c₃`. The batch has the size `B`, and `n / B` is the only way in which the number `n` of data
enters. -/
theorem ridge_entries [Nonempty ι] (H : Sparse e a k q) {g g' g'' : ι → ℝ → ℝ} (h1 : ∀ i t, HasDerivAt (g i) (g' i t) t)
    (h2 : ∀ i t, HasDerivAt (g' i) (g'' i t) t) {c₂ c₃ lam B : ℝ} (b0 : ∀ i t, |g i t| ≤ 1) (b1 : ∀ i t, -c₂ ≤ g' i t ∧ g' i t ≤ 0)
    (b2 : ∀ i t, |g'' i t| ≤ c₃) (B0 : 0 < B) :
    Entries e (full (fun i x => g i ⟪a i, x⟫ • a i) lam) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
      (fun i x => err (fun i x => g i ⟪a i, x⟫ • a i) i x) B lam (lam + c₂ * q) (c₂ * q * (k - 1)) (c₃ * q * k ^ 2)
      (2 * (Fintype.card ι / B) * q * k) (8 * (Fintype.card ι / B) ^ 2 * q * k ^ 2) (fun j l => c₂ * ∑ i, |⟪a i, e j⟫| * |⟪a i, e l⟫|)
      (fun j l => (Fintype.card ι * ∑ i, |⟪a i, e j⟫| * |⟪a i, e l⟫| + (∑ i, |⟪a i, e j⟫|) * ∑ i, |⟪a i, e l⟫|) / B) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have c0 : 0 ≤ c₂ := by linarith [(b1 i₀ 0).1, (b1 i₀ 0).2]
  have c3 : 0 ≤ c₃ := (abs_nonneg _).trans (b2 i₀ 0)
  have k1 : (0 : ℝ) ≤ k - 1 := by have : (1 : ℝ) ≤ k := by exact_mod_cast H.one
                                  linarith
  have d : ∀ x j, -⟪fderiv ℝ (full (fun i x => g i ⟪a i, x⟫ • a i) lam) x (e j), e j⟫ =
      lam + ∑ i, -g' i ⟪a i, x⟫ * ⟪a i, e j⟫ ^ 2 := fun x j => by
    rw [one_entry h1, real_inner_self_eq_norm_sq, e.orthonormal.1]
    simp only [neg_mul, sum_neg_distrib, pow_two]; ring
  refine ⟨fun x j => ?_, fun x j => ?_, fun j l => ?_, fun x j l h => ?_, fun j => ?_, third_le H h1 h2 b2 c3, fun x j l => ?_,
    fun j => ?_, fun x j => ?_⟩
  · rw [d]
    have : 0 ≤ ∑ i, -g' i ⟪a i, x⟫ * ⟪a i, e j⟫ ^ 2 := sum_nonneg fun i _ => mul_nonneg (by linarith [(b1 i ⟪a i, x⟫).2]) (sq_nonneg _)
    linarith
  · rw [d]
    have : ∑ i, -g' i ⟪a i, x⟫ * ⟪a i, e j⟫ ^ 2 ≤ ∑ i, c₂ * |⟪a i, e j⟫| := sum_le_sum fun i _ => by
      refine mul_le_mul (by linarith [(b1 i ⟪a i, x⟫).1]) ?_ (sq_nonneg _) c0
      rw [← sq_abs, pow_two]; exact mul_le_of_le_one_left (abs_nonneg _) (H.le i j)
    rw [← mul_sum] at this
    linarith [mul_le_mul_of_nonneg_left (H.sum_col j) c0]
  · exact mul_nonneg c0 (sum_nonneg fun i _ => by positivity)
  · rw [one_entry h1, e.orthonormal.2 (Ne.symm h), mul_zero, sub_zero, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul, mul_comm |⟪a i, e l⟫|]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨(b1 i _).1, (b1 i _).2.trans c0⟩) (by positivity)
  · rw [← mul_sum, Finset.sum_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ c0
    simp only [← mul_sum]
    refine (sum_le_sum fun i _ => H.sum_off i j).trans ?_
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (H.sum_col j) k1
  · rw [mul_div_cancel₀ _ B0.ne']; exact cov_le b0 x l j
  · rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, Finset.sum_comm]
    simp only [← mul_sum]
    have a1 : ∑ i, |⟪a i, e j⟫| * ∑ l, |⟪a i, e l⟫| ≤ q * k := by
      refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (H.sum_row i) (abs_nonneg _)).trans ?_
      rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (H.sum_col j) (Nat.cast_nonneg _)
    have a2 : (∑ i, |⟪a i, e j⟫|) * ∑ l, ∑ i, |⟪a i, e l⟫| ≤ q * (Fintype.card ι * k) :=
      mul_le_mul (H.sum_col j) H.total (sum_nonneg fun l _ => sum_nonneg fun i _ => abs_nonneg _) (Nat.cast_nonneg _)
    have a3 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
    rw [div_le_iff₀ B0]
    have : 2 * (Fintype.card ι / B) * q * k * B = 2 * Fintype.card ι * q * (k : ℝ) := by field_simp
    rw [this]; linarith
  · refine (skew_le H b0 x j).trans_eq ?_
    field_simp

end RTS.BlkSparse
