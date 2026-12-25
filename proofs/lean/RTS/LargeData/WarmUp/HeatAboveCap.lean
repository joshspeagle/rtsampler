import RTS.LargeData.WarmUp.WarmUpTheorem

/-!
# The heat above the cap has the eigenvectors of the friction

This file belongs to `thm:automatic` of the paper on mini-batches and to `thm:s-automatic` in its first online appendix.

Let `X = ∑ⱼ λⱼ uⱼ uⱼᵀ` be the estimate from one half of a batch, and let `X̂` have the same eigenvectors and the eigenvalues `min {λⱼ, 3/2}`. Then
`X - X̂ = ∑ⱼ max {λⱼ - 3/2, 0} uⱼ uⱼᵀ`. At the step `h` the estimate is `h² A` with a matrix `A` that does not depend on `h`.

* `cut_basis`: the capped matrix does not depend on the choice of the eigenvectors.
* `cut_form`, `removed_form`: the quadratic forms of `X̂` and of `X - X̂` in the eigenbasis of `A` (`eq:s-excess`).
* `removed_le`: in every direction the cap removes at most the excess of the largest eigenvalue.
* `removed_shrink`, `cut_shrink`: both forms at a smaller step (`eq:s-shrink`).
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open RTS.CutSharp RTS.AlgoTwo RTS.WarmRule
open RTS.CutRule (diag_apply diag_form)
open scoped RealInnerProductSpace

namespace RTS.SafeStep

theorem tanh_pos {x : ℝ} (x0 : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr x0) (cosh_pos _)

/-! ### The cap in an eigenbasis -/

section cap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A R : E →L[ℝ] E} {ω : ℝ}

/-- **The capped matrix does not depend on the choice of the eigenvectors.** -/
theorem cut_basis (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ E) {z : κ → ℝ}
    (hb : ∀ i, R (b i) = z i • b i) : cutm ω R = CutRule.diag b fun i => min (z i) ω := by
  refine ContinuousLinearMap.coe_injective ((eb R).toBasis.ext fun j => ?_)
  have on : cutm ω R (eb R j) = min (ev R j) ω • eb R j := by
    rw [cutm, diag_apply, sum_eq_single j]
    · rw [real_inner_self_eq_norm_sq, (eb R).orthonormal.1 j]; simp
    · intro i _ hij; rw [(eb R).orthonormal.2 hij]; simp
    · intro h; exact absurd (mem_univ j) h
  have k : ∀ i, (min (z i) ω * ⟪b i, eb R j⟫) • b i = min (ev R j) ω • (⟪b i, eb R j⟫ • b i) := fun i => by
    have e : z i * ⟪b i, eb R j⟫ = ev R j * ⟪b i, eb R j⟫ := by
      have := sR (b i) (eb R j)
      rwa [hb, eig sR, real_inner_smul_left, real_inner_smul_right] at this
    rw [smul_smul]
    rcases eq_or_ne ⟪b i, eb R j⟫ 0 with q | q
    · rw [q, mul_zero, mul_zero]
    · rw [mul_right_cancel₀ q e]
  rw [OrthonormalBasis.coe_toBasis]
  change cutm ω R (eb R j) = CutRule.diag b (fun i => min (z i) ω) (eb R j)
  rw [on, diag_apply]
  simp only [k, ← smul_sum]
  congr 1
  conv_lhs => rw [← b.sum_repr (eb R j)]
  exact sum_congr rfl fun i _ => by rw [b.repr_apply_apply]

omit [FiniteDimensional ℝ E] in
theorem smul_sym (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (c : ℝ) (x y : E) : ⟪(c • A) x, y⟫ = ⟪x, (c • A) y⟫ := by
  change ⟪c • A x, y⟫ = ⟪x, c • A y⟫
  rw [real_inner_smul_left, real_inner_smul_right, sA]

/-- The capped estimate at the step `h` in the eigenbasis of the estimate at the step one. -/
theorem cut_form (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (h : ℝ) (e : E) :
    ⟪cutm ω (h ^ 2 • A) e, e⟫ = ∑ i, min (h ^ 2 * ev A i) ω * ⟪eb A i, e⟫ ^ 2 := by
  have k : cutm ω (h ^ 2 • A) = CutRule.diag (eb A) fun i => min (h ^ 2 * ev A i) ω :=
    cut_basis (smul_sym sA _) (eb A) fun i => by
      change h ^ 2 • A (eb A i) = _
      rw [eig sA, smul_smul]
  rw [k, diag_form]

theorem full_form (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (h : ℝ) (e : E) :
    ⟪(h ^ 2 • A) e, e⟫ = ∑ i, h ^ 2 * ev A i * ⟪eb A i, e⟫ ^ 2 := by
  have k : ⟪A e, e⟫ = ∑ i, ev A i * ⟪eb A i, e⟫ ^ 2 := by rw [← diag_form, spec sA]
  change ⟪h ^ 2 • A e, e⟫ = _
  rw [real_inner_smul_left, k, mul_sum]
  exact sum_congr rfl fun i _ => by ring

/-- **What the cap removes in the direction `e`**: the number `e · (X - X̂) e` for the estimate `X = h² A`. -/
noncomputable def removed (A : E →L[ℝ] E) (h : ℝ) (e : E) : ℝ := ⟪(h ^ 2 • A) e, e⟫ - ⟪cutm (3 / 2) (h ^ 2 • A) e, e⟫

/-- **The formula `X - X̂ = ∑ⱼ max {λⱼ - 3/2, 0} uⱼ uⱼᵀ`**, where `λⱼ` are the eigenvalues of `X = h² A`. -/
theorem removed_form (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (h : ℝ) (e : E) :
    removed A h e = ∑ i, max (h ^ 2 * ev A i - 3 / 2) 0 * ⟪eb A i, e⟫ ^ 2 := by
  rw [removed, full_form sA, cut_form sA, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sub_mul]
  congr 1
  rcases le_total (h ^ 2 * ev A i) (3 / 2) with q | q
  · rw [min_eq_left q, max_eq_right (by linarith), sub_self]
  · rw [min_eq_right q, max_eq_left (by linarith)]

theorem removed_nonneg (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (h : ℝ) (e : E) : 0 ≤ removed A h e := by
  rw [removed_form sA]; exact sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (sq_nonneg _)

/-- In every direction the cap removes at most the excess of the largest eigenvalue. -/
theorem removed_le (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (h : ℝ) (e : E) : removed A h e ≤ ex h (lmax A) * ‖e‖ ^ 2 := by
  rw [removed_form sA, ← (eb A).sum_sq_inner_right e, mul_sum]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  unfold ex
  exact max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_left (le_ciSup (f := ev A) (Set.finite_range _).bddAbove i) (sq_nonneg h)) _) le_rfl

theorem cut_nonneg (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) (nA : ∀ x, 0 ≤ ⟪A x, x⟫) (h : ℝ) (e : E) : 0 ≤ ⟪cutm (3 / 2) (h ^ 2 • A) e, e⟫ := by
  rw [cut_form sA]
  exact sum_nonneg fun i _ => mul_nonneg (le_min (mul_nonneg (sq_nonneg h) (ev_nonneg sA nA i)) (by norm_num)) (sq_nonneg _)

/-- A smaller step lowers what the cap removes at least by the factor `θ²`. -/
theorem removed_shrink (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (h : ℝ) (e : E) :
    removed A (θ * h) e ≤ θ ^ 2 * removed A h e := by
  rw [removed_form sA, removed_form sA, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have q : θ ^ 2 ≤ 1 := pow_le_one₀ θ0 θ1
  refine max_le ?_ (mul_nonneg (sq_nonneg _) (le_max_right _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg θ))
  linarith [mul_pow θ h 2, mul_assoc (θ ^ 2) (h ^ 2) (ev A i), congrArg (· * ev A i) (mul_pow θ h 2)]

/-- A smaller step lowers the capped matrix at most by the factor `θ²`. -/
theorem cut_shrink (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {θ : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (h : ℝ) (e : E) :
    θ ^ 2 * ⟪cutm (3 / 2) (h ^ 2 • A) e, e⟫ ≤ ⟪cutm (3 / 2) ((θ * h) ^ 2 • A) e, e⟫ := by
  rw [cut_form sA, cut_form sA, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have q : θ ^ 2 ≤ 1 := pow_le_one₀ θ0 θ1
  refine le_min ?_ ?_
  · calc θ ^ 2 * min (h ^ 2 * ev A i) (3 / 2) ≤ θ ^ 2 * (h ^ 2 * ev A i) := mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg θ)
      _ = _ := by ring
  · calc θ ^ 2 * min (h ^ 2 * ev A i) (3 / 2) ≤ θ ^ 2 * (3 / 2) := mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg θ)
      _ ≤ _ := by linarith

end cap

end RTS.SafeStep
