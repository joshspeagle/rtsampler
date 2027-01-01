import RTS.Directional.NoiseLimit.NoiseLimitRule

/-!
# Matrices with given eigenvalues, for a damping with a cut (paper: `thm:step-rule`)
-/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CutRule

open DampCov DampLimit NoiseLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {B : Type*} [Fintype B]
variable {p : B → ℝ} {H : E →L[ℝ] E} {n : B → E} {m : E} {h c s q : ℝ}

/-! ### Matrices with a common eigenbasis -/

variable {ι : Type*} [Fintype ι]

/-- The matrix with eigenvalues `z i` in the orthonormal basis `u`. -/
noncomputable def diag (u : OrthonormalBasis ι ℝ E) (z : ι → ℝ) : E →L[ℝ] E := ∑ i, z i • (innerSL ℝ (u i)).smulRight (u i)

theorem diag_apply (u : OrthonormalBasis ι ℝ E) (z : ι → ℝ) (x : E) : diag u z x = ∑ i, (z i * ⟪u i, x⟫) • u i := by
  simp [diag, smul_smul]

theorem diag_sym (u : OrthonormalBasis ι ℝ E) (z : ι → ℝ) (x y : E) : ⟪diag u z x, y⟫ = ⟪x, diag u z y⟫ := by
  rw [diag_apply, diag_apply, sum_inner, inner_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_left, inner_smul_right, real_inner_comm x (u i)]; simp; ring

theorem diag_form (u : OrthonormalBasis ι ℝ E) (z : ι → ℝ) (x : E) : ⟪diag u z x, x⟫ = ∑ i, z i * ⟪u i, x⟫ ^ 2 := by
  rw [diag_apply, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_smul_left]; simp; ring

theorem diag_norm (u : OrthonormalBasis ι ℝ E) (z : ι → ℝ) (x : E) : ‖diag u z x‖ ^ 2 = ∑ i, z i ^ 2 * ⟪u i, x⟫ ^ 2 := by
  have : ∀ i, ⟪u i, diag u z x⟫ = z i * ⟪u i, x⟫ := fun i => by
    classical
    rw [diag_apply, inner_sum]
    simp only [inner_smul_right, OrthonormalBasis.inner_eq_ite, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [← u.sum_sq_inner_right (diag u z x)]
  exact sum_congr rfl fun i _ => by rw [this]; ring

theorem diag_mono (u : OrthonormalBasis ι ℝ E) {z z' : ι → ℝ} (hz : ∀ i, z i ≤ z' i) (x : E) : ⟪diag u z x, x⟫ ≤ ⟪diag u z' x, x⟫ := by
  rw [diag_form, diag_form]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i) (sq_nonneg _)

theorem diag_le (u : OrthonormalBasis ι ℝ E) {z : ι → ℝ} {ω : ℝ} (hz : ∀ i, z i ≤ ω) (x : E) : ⟪diag u z x, x⟫ ≤ ω * ‖x‖ ^ 2 := by
  rw [diag_form, ← u.sum_sq_inner_right x, mul_sum]; exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hz i) (sq_nonneg _)

end RTS.CutRule
