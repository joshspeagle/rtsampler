import RTS.Optimality.StrongBatchNoise.StrongNoiseEnergyChain
import RTS.Optimality.StrongBatchNoise.StrongNoiseWeightAverages
import RTS.Accuracy.ErrorOfAverages.MiniBatchAverages

/-!
# The order of the error with score noise of order `h ^ (-1/2)` (paper: `thm:strong-general`)

`Order` says when the error is of order `√h` and when of order `h`. The theorem for averages is `CovaKit.strong_of`, and `grow_swap` changes the
measure of growth in its proof.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section statement

variable {β : Type*} [Fintype β] [MeasurableSpace β]

/-- The order `j` of the error in powers of `√h`: it is one in general, and two if the third moments of the batch noise and its
correlation with the estimated covariance vanish. -/
def Order (n : β → E → E) (Sh : β → E → E →L[ℝ] E) (ν : Measure β) (j : ℕ) : Prop :=
  j = 1 ∨ j = 2 ∧ (∀ x a b d, ∑ i, ν.real {i} * (⟪n i x, a⟫ * ⟪n i x, b⟫ * ⟪n i x, d⟫) = 0) ∧
    ∀ x a b w, ∑ i, ν.real {i} * (⟪Sh i x w, a⟫ * ⟪n i x, b⟫) = 0

end statement

/-- Polynomial growth in terms of another measure of growth. -/
theorem grow_swap {X : Type*} {N V f : X → ℝ} {d A : ℝ} {p : ℕ} [Nonempty X] (N0 : ∀ z, 0 ≤ N z) (V0 : ∀ z, 0 ≤ V z) (hd : 0 < d)
    (q2 : ∀ z, N z ≤ d * (1 + V z)) (hp : ∀ z, |f z| ≤ A * (1 + N z) ^ p) (F : ℝ) :
    0 ≤ A * (1 + d) ^ p + |F| ∧ ∀ z, |f z - F| ≤ (A * (1 + d) ^ p + |F|) * (1 + V z) ^ p := by
  have A0 : 0 ≤ A := by
    obtain ⟨z⟩ := ‹Nonempty X›
    exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hp z)) (pow_pos (by linarith [N0 z]) p)
  refine ⟨by positivity, fun z => ?_⟩
  have v := V0 z
  have x1 : (1 : ℝ) ≤ (1 + V z) ^ p := one_le_pow₀ (by linarith)
  have x2 : 1 + N z ≤ (1 + d) * (1 + V z) := by linarith [q2 z]
  have x3 : (1 + N z) ^ p ≤ (1 + d) ^ p * (1 + V z) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith [N0 z]) x2 p
  refine (abs_sub _ _).trans ?_
  calc _ ≤ A * ((1 + d) ^ p * (1 + V z) ^ p) + |F| * (1 + V z) ^ p :=
        add_le_add ((hp z).trans (by gcongr)) (le_mul_of_one_le_right (abs_nonneg _) x1)
    _ = _ := by ring

end RTS.StrnSpace
