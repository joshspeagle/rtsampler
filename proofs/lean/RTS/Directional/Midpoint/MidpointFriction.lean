import Mathlib

/-!
# The average of a run with midpoint friction

The kick solves `(1 + Z/4) v' = (1 - Z/4) v + h g`, with `Z = h² Cov g`. This is the scheme of
Matthews and Weare (2018).

* `telescope`: the kicks sum to boundary terms.
* `average_error`: on a Gaussian target the noise in the scores therefore fixes the error of the time average of the
  midpoints, up to boundary terms.
-/

open Matrix Finset

namespace RTS.Midpoint

section sum
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The scores seen by the chain sum to boundary terms, for every step size and every `Z`. -/
theorem telescope (Z : E →ₗ[ℝ] E) {h : ℝ} (hh : h ≠ 0) {x v g : ℕ → E}
    (hv : ∀ k, v (k + 1) + (4⁻¹ : ℝ) • Z (v (k + 1)) = v k - (4⁻¹ : ℝ) • Z (v k) + h • g k)
    (hx : ∀ k, x (k + 1) = x k + (h / 2) • (v k + v (k + 1))) (n : ℕ) :
    h • ∑ k ∈ range n, g k = v n - v 0 + (2 * h)⁻¹ • Z (x n - x 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x (n + 1) - x 0 = (x n - x 0) + (h / 2) • (v n + v (n + 1)) := by rw [hx]; module
    have g' : h • g n = v (n + 1) + (4⁻¹ : ℝ) • Z (v (n + 1)) - (v n - (4⁻¹ : ℝ) • Z (v n)) := by
      rw [hv]; module
    have c : (2 * h)⁻¹ * (h / 2) = 4⁻¹ := by field_simp; norm_num
    rw [sum_range_succ, smul_add, ih, g', e, map_add, map_smul, map_add, smul_add, smul_smul, c]
    module

/-- Gaussian target with precision `H` and mode `m`: the error of the time average of the midpoints
is the averaged score noise, up to boundary terms. -/
theorem average_error (Z H : E →ₗ[ℝ] E) {h : ℝ} (hh : h ≠ 0) {x v y e : ℕ → E} (m : E)
    (hv : ∀ k, v (k + 1) + (4⁻¹ : ℝ) • Z (v (k + 1)) =
      v k - (4⁻¹ : ℝ) • Z (v k) + h • (e k - H (y k - m)))
    (hx : ∀ k, x (k + 1) = x k + (h / 2) • (v k + v (k + 1))) (n : ℕ) :
    h • H (∑ k ∈ range n, (y k - m)) =
      h • ∑ k ∈ range n, e k - (v n - v 0 + (2 * h)⁻¹ • Z (x n - x 0)) := by
  have hs : ∑ k ∈ range n, (e k - H (y k - m)) =
      ∑ k ∈ range n, e k - H (∑ k ∈ range n, (y k - m)) := by
    rw [map_sum, ← sum_sub_distrib]
  rw [← telescope Z hh hv hx n, hs]
  module

end sum

end RTS.Midpoint
