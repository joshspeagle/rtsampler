import RTS.Bias.BiasRemarks.UnrefreshedStayInPlane
import RTS.Directional.StepRule.BatchCovarianceSpread
import RTS.Directional.DirectionalLimit.KickShear

/-!
# Control variates (paper: running text)

`cv_unbiased`: the score estimate with control variates at the mode is unbiased.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace RTS.TextDirPlane

open RTS.Sampler RTS.TextCleanPlane

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section control

variable {ι J : Type*} [Fintype ι] [Nonempty ι] [Fintype J] [Nonempty J]

/-- The score estimate with control variates at the origin, for the per-datum gradients `G j = ∇L_j` and the batch `β`. -/
noncomputable def cv (G : ι → E → E) (β : J → ι) (x : E) : E :=
  -(∑ j, G j 0) - ((Fintype.card ι : ℝ) / Fintype.card J) • ∑ b, (G (β b) x - G (β b) 0)

/-- Averaged over the batches, the estimate is the score `-∑ ∇L_j(x)`. -/
theorem cv_unbiased [DecidableEq J] (G : ι → E → E) (x e : E) :
    BatchVar.Ex (J := J) (fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (fun β => ⟪cv G β x, e⟫) = ⟪-(∑ j, G j x), e⟫ := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hB : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have w1 : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by simp [hN]
  have e1 : ∀ β : J → ι, ⟪cv G β x, e⟫ = ⟪-(∑ j, G j 0), e⟫ -
      ((Fintype.card ι : ℝ) / Fintype.card J) * ∑ b, ⟪G (β b) x - G (β b) 0, e⟫ := fun β => by
    rw [cv, inner_sub_left, real_inner_smul_left, sum_inner]
  simp only [e1]
  rw [BatchVar.Ex_sub, BatchVar.Ex_const w1, BatchVar.Ex_mul, BatchVar.Ex_sum]
  simp only [BatchVar.Ex_single w1 _ fun i => ⟪G i x - G i 0, e⟫]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← sum_inner, Finset.sum_sub_distrib]
  simp only [inner_neg_left, inner_sub_left]
  field_simp; ring

end control

end RTS.TextDirPlane
