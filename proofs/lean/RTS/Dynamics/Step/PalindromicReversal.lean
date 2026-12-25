import Mathlib

/-!
# Reversal of palindromic compositions (paper: `lem:reversal`, `prop:step`(iii))

Phase-space bijections form the group `Equiv.Perm`. The statements hold in any group, with
`f` the velocity flip and `f⁻¹ = f`.
-/

namespace RTS

variable {G : Type*} [Group G] {f : G}

/-- If the flip conjugates each sub-move to its inverse, it conjugates a composition to the
inverse of the composition in the opposite order. -/
theorem flip_prod_flip (hf : f * f = 1) (l : List G) (h : ∀ g ∈ l, f * g * f = g⁻¹) :
    f * l.prod * f = l.reverse.prod⁻¹ := by
  induction l with
  | nil => simp [hf]
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun g hg => h g (by simp [hg])
    calc f * (a :: l).prod * f = (f * a * f) * (f * l.prod * f) := by
          simp only [List.prod_cons]
          calc f * (a * l.prod) * f = f * a * 1 * l.prod * f := by group
            _ = f * a * (f * f) * l.prod * f := by rw [hf]
            _ = _ := by group
      _ = _ := by rw [ha, hl]; simp

/-- `lem:reversal`: a palindromic composition satisfies `R Ψ R = Ψ⁻¹`. -/
theorem palindrome_reversible (hf : f * f = 1) (l : List G) (hl : l.reverse = l)
    (h : ∀ g ∈ l, f * g * f = g⁻¹) : f * l.prod * f = l.prod⁻¹ := by
  rw [flip_prod_flip hf l h, hl]

/-- `lem:reversal`: with step fields `g₁, …, g_K`, the inverse trajectory is the flipped
trajectory that uses the fields in reverse order. -/
theorem trajectory_reversal (hf : f * f = 1) (steps : List G)
    (h : ∀ g ∈ steps, f * g * f = g⁻¹) : steps.prod⁻¹ = f * steps.reverse.prod * f := by
  rw [flip_prod_flip hf _ (by simpa using h)]; simp

/-- `K` steps with one field: `R Ψ^K R = Ψ^{-K}`. -/
theorem pow_reversible {s : G} (hf : f * f = 1) (h : f * s * f = s⁻¹) (K : ℕ) :
    f * s ^ K * f = (s ^ K)⁻¹ := by
  have := palindrome_reversible hf (List.replicate K s) (by simp)
    (fun g hg => by rw [List.eq_of_mem_replicate hg]; exact h)
  simpa using this

end RTS
