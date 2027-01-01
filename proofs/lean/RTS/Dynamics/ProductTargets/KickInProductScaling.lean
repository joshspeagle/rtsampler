import Mathlib

/-!
# The mean over the coordinates and a bound for `tanh` (paper: `thm:product`)
-/

open Real Finset

namespace RTS.KickStep

/-- Mean over the coordinates. -/
noncomputable def avg {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

/-- `0 ≤ tanh x ≤ x` for `x ≥ 0`. -/
theorem tanh_le {x : ℝ} (h : 0 ≤ x) : 0 ≤ tanh x ∧ tanh x ≤ x := by
  have c := cosh_pos x
  rw [tanh_eq_sinh_div_cosh]
  refine ⟨div_nonneg (sinh_nonneg_iff.mpr h) c.le, ?_⟩
  rw [div_le_iff₀ c]
  have m : MonotoneOn (fun x => x * cosh x - sinh x) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun y hy => ?_
    rw [interior_Ici] at hy
    have d : HasDerivAt (fun x => x * cosh x - sinh x) (1 * cosh y + y * sinh y - cosh y) y :=
      ((hasDerivAt_id' y).fun_mul (hasDerivAt_cosh y)).fun_sub (hasDerivAt_sinh y)
    rw [d.deriv]
    have := mul_nonneg (le_of_lt hy) (sinh_nonneg_iff.mpr (le_of_lt hy))
    linarith
  have := m Set.self_mem_Ici h h
  simp only [zero_mul, sinh_zero, sub_zero] at this
  linarith

end RTS.KickStep
