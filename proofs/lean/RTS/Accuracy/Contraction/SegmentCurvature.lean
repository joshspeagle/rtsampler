import RTS.Accuracy.Contraction.StronglyLogConcave

/-!
# Curvature bounds along one segment (paper: `prop:visited`)

The conditions of `RateVisited` hold at a state if the eigenvalues of the Hessian lie in `[m, M]` on one segment. `seg_mode` is the segment
from the mode, `seg_model` the segment between two midpoints and `seg_score` the segment along the score.
-/

open Set
open scoped RealInnerProductSpace

namespace RTS.RateSegment

open RateTarget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s : E → E} {H : E → E →L[ℝ] E} {m M : ℝ}

/-- `H x` is the Hessian of `L = -log π` at the points `x` of the segment from `y` to `y + d`. -/
theorem seg_deriv {y d : E} (hs : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt s (-(H (y + t • d))) (y + t • d)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => s (y + t • d)) (-(H (y + t • d) d)) t := by
  have dl : HasDerivAt (fun t : ℝ => y + t • d) d t := by simpa using ((hasDerivAt_id t).smul_const d).const_add y
  exact (hs t ht).comp_hasDerivAt t dl

/-- A real function on `[0, 1]` with a derivative of at most zero. -/
theorem drop {φ φ' : ℝ → ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t) (neg : ∀ t ∈ Icc (0 : ℝ) 1, φ' t ≤ 0) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : φ t ≤ φ 0 := by
  have a : AntitoneOn φ (Icc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1) (fun t ht => (h t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
    · exact (h t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · rw [(h t (interior_subset ht)).deriv]; exact neg t (interior_subset ht)
  exact a (left_mem_Icc.mpr zero_le_one) ht ht.1

/-- The two-sided bound for the difference of the scores at the ends of a segment. -/
theorem seg_two (mM : m ≤ M) {y d : E} (hs : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt s (-(H (y + t • d))) (y + t • d))
    (sym : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v, ⟪H (y + t • d) u, v⟫ = ⟪u, H (y + t • d) v⟫)
    (lo : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H (y + t • d) v, v⟫) (hi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ⟪H (y + t • d) v, v⟫ ≤ M * ‖v‖ ^ 2) :
    0 ≤ ⟪(s y - s (y + d)) - m • d, M • d - (s y - s (y + d))⟫ := by
  obtain ⟨a, ha⟩ : ∃ a, a = s y - s (y + d) := ⟨_, rfl⟩
  rw [← ha]
  have key : ∀ (ε : ℝ), 0 < ε → ∀ u : E, ⟪a - m • d, u⟫ ≤ ε / 2 * ⟪a - m • d, d⟫ + (M - m) / (2 * ε) * ‖u‖ ^ 2 := by
    intro ε ε0 u
    let φ : ℝ → ℝ := fun t => ⟪-s (y + t • d) - (t * m) • d, u - (ε / 2) • d⟫ - t * ((M - m) / (2 * ε) * ‖u‖ ^ 2)
    have dφ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (⟪H (y + t • d) d - m • d, u - (ε / 2) • d⟫ - (M - m) / (2 * ε) * ‖u‖ ^ 2) t := fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => (t * m) • d) (m • d) t := by
        simpa using ((hasDerivAt_id t).mul_const m).smul_const d
      have h2 := ((seg_deriv hs ht).fun_neg.fun_sub h1).inner ℝ (hasDerivAt_const t (u - (ε / 2) • d))
      have h3 := h2.fun_sub ((hasDerivAt_id t).mul_const ((M - m) / (2 * ε) * ‖u‖ ^ 2))
      have e : ⟪H (y + t • d) d - m • d, u - (ε / 2) • d⟫ - (M - m) / (2 * ε) * ‖u‖ ^ 2 =
          ⟪-s (y + t • d) - (t * m) • d, 0⟫ + ⟪- -(H (y + t • d) d) - m • d, u - (ε / 2) • d⟫ -
            1 * ((M - m) / (2 * ε) * ‖u‖ ^ 2) := by rw [inner_zero_right, neg_neg, zero_add, one_mul]
      rw [e]; exact h3
    have neg : ∀ t ∈ Icc (0 : ℝ) 1, ⟪H (y + t • d) d - m • d, u - (ε / 2) • d⟫ - (M - m) / (2 * ε) * ‖u‖ ^ 2 ≤ 0 := fun t ht => by
      have p := lo t ht (ε • d - u)
      have q := hi t ht u
      have sm := sym t ht d u
      have c1 : ⟪d, u⟫ = ⟪u, d⟫ := real_inner_comm _ _
      have c2 : ⟪d, H (y + t • d) u⟫ = ⟪H (y + t • d) u, d⟫ := real_inner_comm _ _
      rw [← real_inner_self_eq_norm_sq] at p q ⊢
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real] at p ⊢
      have : (⟪H (y + t • d) d, u⟫ - m * ⟪d, u⟫ - (ε / 2 * ⟪H (y + t • d) d, d⟫ - ε / 2 * (m * ⟪d, d⟫))
          - (M - m) / (2 * ε) * ⟪u, u⟫) * (2 * ε) ≤ 0 := by
        have : (⟪H (y + t • d) d, u⟫ - m * ⟪d, u⟫ - (ε / 2 * ⟪H (y + t • d) d, d⟫ - ε / 2 * (m * ⟪d, d⟫))
          - (M - m) / (2 * ε) * ⟪u, u⟫) * (2 * ε) = 2 * ε * (⟪H (y + t • d) d, u⟫ - m * ⟪d, u⟫)
          - ε ^ 2 * (⟪H (y + t • d) d, d⟫ - m * ⟪d, d⟫) - (M - m) * ⟪u, u⟫ := by field_simp
        rw [this]
        rw [c1, sm, c2] at *
        nlinarith
      have := nonpos_of_mul_nonpos_left this (by positivity)
      linarith
    have := drop dφ neg (right_mem_Icc.mpr zero_le_one)
    simp only [φ, one_smul, one_mul, zero_smul, add_zero, zero_mul, sub_zero] at this
    have e : ⟪a - m • d, u - (ε / 2) • d⟫ = ⟪-s (y + d) - m • d, u - (ε / 2) • d⟫ - ⟪-s y, u - (ε / 2) • d⟫ := by
      rw [← inner_sub_left, ha]; congr 1; abel
    have e2 : ⟪a - m • d, u - (ε / 2) • d⟫ = ⟪a - m • d, u⟫ - ε / 2 * ⟪a - m • d, d⟫ := by rw [inner_sub_right, real_inner_smul_right]
    linarith
  obtain ⟨b, hb⟩ : ∃ b, b = a - m • d := ⟨_, rfl⟩
  have e : M • d - a = (M - m) • d - b := by rw [hb]; module
  rw [e, ← hb, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [← hb] at key
  rcases mM.eq_or_lt with h | h
  · have k := key 1 one_pos
    have z : b = 0 := by
      by_contra hne
      have np : 0 < ‖b‖ ^ 2 := by positivity
      have k1 := k ((|⟪b, d⟫| / ‖b‖ ^ 2 + 1) • b)
      rw [h, sub_self, zero_div, zero_mul, add_zero, real_inner_smul_right, real_inner_self_eq_norm_sq, add_mul, one_mul, div_mul_cancel₀ _ np.ne'] at k1
      have := le_abs_self ⟪b, d⟫
      have := abs_nonneg ⟪b, d⟫
      linarith
    rw [z]; simp
  · have p0 : 0 < M - m := by linarith
    have k := key 2 two_pos ((2 / (M - m)) • b)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at k
    have e3 : (M - m) / (2 * 2) * ((2 / (M - m)) ^ 2 * ‖b‖ ^ 2) = 1 / (M - m) * ‖b‖ ^ 2 := by field_simp
    rw [e3] at k
    have k2 : 1 / (M - m) * ‖b‖ ^ 2 ≤ ⟪b, d⟫ := by
      have : 2 / (M - m) * ‖b‖ ^ 2 = 2 * (1 / (M - m) * ‖b‖ ^ 2) := by ring
      linarith
    rw [one_div, inv_mul_le_iff₀ p0] at k2
    linarith

/-- **The segment from the mode.** If the Hessian has its eigenvalues in `[m, M]` between the mode `x₀` and `y`, then the conditions of
`RateVisited.visited` hold at `y`. -/
theorem seg_mode (m0 : 0 ≤ m) (mM : m ≤ M) {x₀ y : E} (h0 : s x₀ = 0)
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt s (-(H (x₀ + t • (y - x₀)))) (x₀ + t • (y - x₀)))
    (sym : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v, ⟪H (x₀ + t • (y - x₀)) u, v⟫ = ⟪u, H (x₀ + t • (y - x₀)) v⟫)
    (lo : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, m * ‖v‖ ^ 2 ≤ ⟪H (x₀ + t • (y - x₀)) v, v⟫)
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v, ⟪H (x₀ + t • (y - x₀)) v, v⟫ ≤ M * ‖v‖ ^ 2) :
    m * ‖y - x₀‖ ^ 2 ≤ -⟪y - x₀, s y⟫ ∧ ‖s y‖ ^ 2 ≤ M * -⟪y - x₀, s y⟫ := by
  have t := seg_two mM hs sym lo hi
  rw [h0, add_sub_cancel, zero_sub] at t
  have e : ⟪-s y, y - x₀⟫ = -⟪y - x₀, s y⟫ := by rw [inner_neg_left, real_inner_comm]
  have a := two_mono mM t
  have b := two_coco m0 mM t
  rw [e] at a b
  rw [norm_neg] at b
  exact ⟨a, b⟩

/-- **The segment between two points.** The potential stays below the quadratic model of curvature `M`. -/
theorem seg_model [CompleteSpace E] {U : E → ℝ} {y d : E} (gr : ∀ t ∈ Icc (0 : ℝ) 1, HasGradientAt U (-(s (y + t • d))) (y + t • d))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt s (-(H (y + t • d))) (y + t • d)) (hi : ∀ t ∈ Icc (0 : ℝ) 1, ⟪H (y + t • d) d, d⟫ ≤ M * ‖d‖ ^ 2) :
    U (y + d) ≤ U y - ⟪s y, d⟫ + M / 2 * ‖d‖ ^ 2 := by
  have a : ∀ t ∈ Icc (0 : ℝ) 1, -⟪s (y + t • d), d⟫ - t * (M * ‖d‖ ^ 2) ≤ -⟪s y, d⟫ := fun t ht => by
    have k := drop (φ := fun t => -⟪s (y + t • d), d⟫ - t * (M * ‖d‖ ^ 2)) (φ' := fun t => ⟪H (y + t • d) d, d⟫ - M * ‖d‖ ^ 2) (fun t ht => by
      have h2 := (((seg_deriv hs ht).inner ℝ (hasDerivAt_const t d)).fun_neg).fun_sub ((hasDerivAt_id t).mul_const (M * ‖d‖ ^ 2))
      have e : ⟪H (y + t • d) d, d⟫ - M * ‖d‖ ^ 2 = -(⟪s (y + t • d), (0 : E)⟫ + ⟪-(H (y + t • d) d), d⟫) - 1 * (M * ‖d‖ ^ 2) := by
        rw [inner_zero_right, inner_neg_left]; ring
      rw [e]; exact h2) (fun t ht => by have := hi t ht; linarith) ht
    simpa using k
  have dU : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => U (y + t • d)) (-⟪s (y + t • d), d⟫) t := fun t ht => by
    have dl : HasDerivAt (fun t : ℝ => y + t • d) d t := by simpa using ((hasDerivAt_id t).smul_const d).const_add y
    have k := (gr t ht).hasFDerivAt.comp_hasDerivAt t dl
    have e : -⟪s (y + t • d), d⟫ = InnerProductSpace.toDual ℝ E (-(s (y + t • d))) d := by
      rw [InnerProductSpace.toDual_apply_apply, inner_neg_left]
    rw [e]; exact k
  have k := drop (φ := fun t => U (y + t • d) - t * (-⟪s y, d⟫) - t ^ 2 * (M / 2 * ‖d‖ ^ 2))
    (φ' := fun t => -⟪s (y + t • d), d⟫ - 1 * (-⟪s y, d⟫) - (2 : ℕ) * t ^ (2 - 1) * 1 * (M / 2 * ‖d‖ ^ 2)) (fun t ht =>
      ((dU t ht).fun_sub ((hasDerivAt_id t).mul_const _)).fun_sub (((hasDerivAt_id t).fun_pow 2).mul_const _))
    (fun t ht => by have := a t ht; push_cast; simp only [Nat.add_one_sub_one, pow_one]; linarith) (right_mem_Icc.mpr zero_le_one)
  simp only [one_smul, zero_smul, add_zero, one_mul, zero_mul, sub_zero, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at k
  linarith

/-- **The segment along the score.** For a nonnegative potential the score is bounded by the value of the potential. -/
theorem seg_score [CompleteSpace E] (M0 : 0 < M) {U : E → ℝ} (U0 : ∀ x, 0 ≤ U x) {y : E}
    (gr : ∀ t ∈ Icc (0 : ℝ) 1, HasGradientAt U (-(s (y + t • (M⁻¹ • s y)))) (y + t • (M⁻¹ • s y)))
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt s (-(H (y + t • (M⁻¹ • s y)))) (y + t • (M⁻¹ • s y)))
    (hi : ∀ t ∈ Icc (0 : ℝ) 1, ⟪H (y + t • (M⁻¹ • s y)) (M⁻¹ • s y), M⁻¹ • s y⟫ ≤ M * ‖M⁻¹ • s y‖ ^ 2) : ‖s y‖ ^ 2 ≤ 2 * M * U y := by
  have a := (U0 _).trans (seg_model gr hs hi)
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at a
  have e : U y - M⁻¹ * ‖s y‖ ^ 2 + M / 2 * (M⁻¹ ^ 2 * ‖s y‖ ^ 2) = U y - ‖s y‖ ^ 2 / (2 * M) := by field_simp; ring
  rw [e, sub_nonneg, div_le_iff₀ (by positivity)] at a
  linarith

end RTS.RateSegment
