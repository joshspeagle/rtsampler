import RTS.Accuracy.Blocks.BlockPoisson

/-!
# Bounded scores and a Gaussian prior (for `cor:blocks`)

`pot_bounded`: likelihoods with bounded scores and a Gaussian prior with precision `lam` satisfy the hypotheses `Pot`. The likelihood only
needs bounded scores, so the posterior may have several modes.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkEx

open StepExpansion ExplAlgo BatchVar TavgCor CutSharp HypoGrad HypoSize BlkGeom
open LogisticBias (err full loss)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section one_group
variable {ι : Type*} [Fintype ι]

/-- **Bounded scores and a Gaussian prior** satisfy the hypotheses on the other factor, also if the posterior has several modes. -/
theorem pot_bounded {l : ι → E → ℝ} {r : ι → E → E} (hl : ∀ i, ContDiff ℝ ∞ (l i)) (hr : ∀ i, BD (r i))
    (gr : ∀ i x w, fderiv ℝ (l i) x w = -⟪r i x, w⟫) {lam : ℝ} (l0 : 0 < lam) :
    Pot (fun x => ∑ i, l i x + lam / 2 * ‖x‖ ^ 2) (full r lam) := by
  have bR : BD fun x => ∑ i, r i x := BD.sum (s := univ) fun i _ => hr i
  obtain ⟨C, C0, hC⟩ := bR.bound
  refine ⟨(full_grad hl gr lam).1, (full_grad hl gr lam).2, LogisticBias.force bR lam, lam / 2, C ^ 2 / (2 * lam), by positivity,
    fun x => ?_⟩
  have a : ⟪x, ∑ i, r i x⟫ ≤ ‖x‖ * C := (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _))
  rw [full, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have b : ‖x‖ * C ≤ lam / 2 * ‖x‖ ^ 2 + C ^ 2 / (2 * lam) := by
    have : lam / 2 * ‖x‖ ^ 2 + C ^ 2 / (2 * lam) - ‖x‖ * C = (lam * ‖x‖ - C) ^ 2 / (2 * lam) := by field_simp; ring
    have : 0 ≤ (lam * ‖x‖ - C) ^ 2 / (2 * lam) := by positivity
    linarith
  linarith

end one_group

end RTS.BlkEx
