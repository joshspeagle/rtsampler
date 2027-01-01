import RTS.Accuracy.Contraction.StronglyLogConcave

/-!
# An inequality for the contraction factor (paper: `thm:contraction`)

`tanh_bound` is `tanh x ≤ x` for `x ≥ 0`, in terms of `exp (-x)`.
-/

open Real
open scoped RealInnerProductSpace

namespace RTS.RateSharp

open RateTarget

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `tanh x ≤ x`. -/
theorem tanh_bound {x : ℝ} (x0 : 0 ≤ x) : 1 - exp (-x) ^ 2 ≤ x * (1 + exp (-x) ^ 2) := by
  let g : ℝ → ℝ := fun x => x * (1 + exp (-2 * x)) - (1 - exp (-2 * x))
  have dg : ∀ x, HasDerivAt g (1 + exp (-2 * x) + x * (exp (-2 * x) * (-2)) + exp (-2 * x) * (-2)) x := fun x => by
    have h1 : HasDerivAt (fun x : ℝ => exp (-2 * x)) (exp (-2 * x) * (-2)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-2)).exp
    have h2 := ((hasDerivAt_id x).fun_mul (h1.const_add 1)).fun_sub (h1.const_sub 1)
    have e : 1 + exp (-2 * x) + x * (exp (-2 * x) * (-2)) + exp (-2 * x) * (-2) =
        1 * (1 + exp (-2 * x)) + id x * (exp (-2 * x) * (-2)) - -(exp (-2 * x) * (-2)) := by rw [id]; ring
    rw [e]; exact h2
  have m : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun x _ => (dg x).continuousAt.continuousWithinAt)
      (fun x _ => (dg x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(dg x).deriv]
    have h1 : 2 * x + 1 ≤ exp (2 * x) := add_one_le_exp _
    have h2 : exp (2 * x) * exp (-2 * x) = 1 := by rw [← exp_add]; simp
    have h3 := exp_pos (-2 * x)
    nlinarith [mul_le_mul_of_nonneg_right h1 h3.le]
  have h := m Set.self_mem_Ici x0 x0
  have e : exp (-x) ^ 2 = exp (-2 * x) := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  simp only [g] at h
  norm_num at h
  rw [e]
  have : exp (-2 * x) = exp (-(2 * x)) := by congr 1; ring
  rw [this]; linarith

end RTS.RateSharp
