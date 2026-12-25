import Mathlib

/-!
# The commutator identity behind the shadow density (paper: Appendix B, before `prop:palindromic`)

`q(x, u) = u · s(x)`, `A = u · ∇ₓ`, `B = c (P_u s) · ∇ᵤ`, and `H` is minus the derivative of the
score `s` at `x`, a symmetric operator. Derivatives are taken along lines through `(x, u)`.
-/

open scoped RealInnerProductSpace

namespace RTS

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `P_u w = w - (u · w) u`. -/
noncomputable def proj (u w : E) : E := w - ⟪u, w⟫ • u

variable {s : E → E} {H : E →L[ℝ] E} {x u : E}

theorem line (x v : E) : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
  simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add x

theorem score_line (hs : HasFDerivAt s (-H) x) (v : E) :
    HasDerivAt (fun r : ℝ => s (x + r • v)) (-(H v)) 0 := by
  have h0 : HasFDerivAt s (-H) (x + (0:ℝ) • v) := by simpa using hs
  simpa [Function.comp_def] using h0.comp_hasDerivAt (0:ℝ) (line x v)

/-- `A q = -uᵀ H u`. -/
theorem A_q (hs : HasFDerivAt s (-H) x) :
    HasDerivAt (fun r : ℝ => ⟪u, s (x + r • u)⟫) (-⟪u, H u⟫) 0 := by
  simpa using (hasDerivAt_const (0:ℝ) u).inner ℝ (score_line hs u)

/-- `B q = c |P_u s|²`. -/
theorem B_q (c : ℝ) (hu : ‖u‖ = 1) :
    HasDerivAt (fun r : ℝ => ⟪u + r • (c • proj u (s x)), s x⟫) (c * ‖proj u (s x)‖ ^ 2) 0 := by
  have huu : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
  refine ((line u (c • proj u (s x))).inner ℝ (hasDerivAt_const (0:ℝ) (s x))).congr_deriv ?_
  rw [← real_inner_self_eq_norm_sq]
  simp only [proj, inner_zero_right, zero_add, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, huu, RCLike.conj_to_real, real_inner_comm u (s x)]
  ring

/-- `A (B q) = -2 c (P_u s)ᵀ H u`, with `B q = c (|s|² - (u · s)²)` on the unit sphere. -/
theorem A_B_q (c : ℝ) (hs : HasFDerivAt s (-H) x) :
    HasDerivAt (fun r : ℝ => c * (‖s (x + r • u)‖ ^ 2 - ⟪u, s (x + r • u)⟫ ^ 2))
      (-2 * c * ⟪proj u (s x), H u⟫) 0 := by
  have h := ((score_line hs u).norm_sq.sub ((A_q (u := u) hs).pow 2)).const_mul c
  refine h.congr_deriv ?_
  simp only [proj, inner_sub_left, inner_smul_left, RCLike.conj_to_real, zero_smul, add_zero,
    inner_neg_right]
  norm_num
  ring

/-- `B (A q) = -2 c (P_u s)ᵀ H u`, by symmetry of `H`. -/
theorem B_A_q (c : ℝ) (hH : ∀ v w, ⟪H v, w⟫ = ⟪v, H w⟫) :
    HasDerivAt (fun r : ℝ => -⟪u + r • (c • proj u (s x)), H (u + r • (c • proj u (s x)))⟫)
      (-2 * c * ⟪proj u (s x), H u⟫) 0 := by
  have hl := line u (c • proj u (s x))
  have hHl : HasDerivAt (fun r : ℝ => H (u + r • (c • proj u (s x))))
      (H (c • proj u (s x))) 0 := H.hasFDerivAt.comp_hasDerivAt (0:ℝ) hl
  refine (hl.inner ℝ hHl).neg.congr_deriv ?_
  simp only [zero_smul, add_zero, map_smul, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real]
  rw [← hH u, real_inner_comm]
  ring

/-- `[A, B] q = 0`: the two mixed derivatives agree. -/
theorem commutator_q (c : ℝ) (hs : HasFDerivAt s (-H) x) (hH : ∀ v w, ⟪H v, w⟫ = ⟪v, H w⟫) :
    deriv (fun r : ℝ => c * (‖s (x + r • u)‖ ^ 2 - ⟪u, s (x + r • u)⟫ ^ 2)) 0 =
      deriv (fun r : ℝ => -⟪u + r • (c • proj u (s x)), H (u + r • (c • proj u (s x)))⟫) 0 := by
  rw [(A_B_q c hs).deriv, (B_A_q c hH).deriv]

end RTS
