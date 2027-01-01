import RTS.Directional.StepRule.BatchCovarianceSpread
import RTS.Directional.StepRule.DampingWithCut
import RTS.Directional.NoiseLimit.NoiseLimitCost
import RTS.Cost.Subsampling.GaussianPriorBound

/-!
# The cost of one effective sample in datum-gradients (paper: the cost `c(w)` of `thm:price`)

`unit J C w = ⟪C J w, J w⟫ / ⟪w, J w⟫`, with `J = H⁻¹` and the covariance `C` of the score of one datum, is the number of
datum-gradients that one effective sample of `⟪w, x⟫` costs. `worst` and `total` describe the largest cost and
the mean cost over coordinates. -/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.CostLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Datum-gradients for one effective sample of `⟪w, x⟫`. -/
noncomputable def unit (J C : E →L[ℝ] E) (w : E) : ℝ := ⟪C (J w), J w⟫ / ⟪w, J w⟫

section algebra

variable {H J C : E →L[ℝ] E}

theorem symJ (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (HJ : ∀ x, H (J x) = x) (x y : E) : ⟪J x, y⟫ = ⟪x, J y⟫ := by
  conv_lhs => rw [← HJ y]
  rw [← sH, HJ]

theorem invJ (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HJ : ∀ x, H (J x) = x) (x : E) : J (H x) = x := by
  by_contra h
  have := posH _ (sub_ne_zero.mpr h)
  rw [map_sub, HJ, sub_self, inner_zero_left] at this
  exact lt_irrefl _ this

theorem posJ (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HJ : ∀ x, H (J x) = x) {w : E} (hw : w ≠ 0) : 0 < ⟪w, J w⟫ := by
  have h : J w ≠ 0 := fun h => hw (by rw [← HJ w, h, map_zero])
  have := posH _ h
  rwa [HJ] at this

/-- The cost is at most `κ` in every direction if and only if `C ≤ κ H`. -/
theorem worst (posH : ∀ x, x ≠ 0 → 0 < ⟪H x, x⟫) (HJ : ∀ x, H (J x) = x) {κ : ℝ} :
    (∀ w, w ≠ 0 → unit J C w ≤ κ) ↔ ∀ x, ⟪C x, x⟫ ≤ κ * ⟪H x, x⟫ := by
  refine ⟨fun h x => ?_, fun h w hw => ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have h1 := posH x hx
      have hw : H x ≠ 0 := fun h0 => by rw [h0, inner_zero_left] at h1; exact lt_irrefl _ h1
      have h2 := h _ hw
      rwa [unit, invJ posH HJ, div_le_iff₀ h1] at h2
  · rw [unit, div_le_iff₀ (posJ posH HJ hw)]
    have := h (J w)
    rwa [HJ] at this

/-- The costs of `D` uncorrelated coordinates `⟪u i, x⟫` with unit variances add up to `tr (H⁻¹ C)`. -/
theorem total [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι] (sJ : ∀ x y, ⟪J x, y⟫ = ⟪x, J y⟫) {u : ι → E}
    (hu : ∀ i j, ⟪u i, J (u j)⟫ = if i = j then 1 else 0) (hc : Fintype.card ι = Module.finrank ℝ E) :
    ∑ i, unit J C (u i) = LinearMap.trace ℝ E (J ∘L C : E →L[ℝ] E).toLinearMap := by
  have li : LinearIndependent ℝ fun j => J (u j) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := congrArg (fun x => ⟪u i, x⟫) hg
    simpa [inner_sum, real_inner_smul_right, hu] using this
  rcases isEmpty_or_nonempty ι with h | h
  · have : Subsingleton E := Module.finrank_zero_iff.mp (by rw [← hc, Fintype.card_eq_zero])
    have e : (J ∘L C : E →L[ℝ] E).toLinearMap = 0 := LinearMap.ext fun x => Subsingleton.elim _ _
    rw [e, map_zero]; simp
  · let b := basisOfLinearIndependentOfCardEqFinrank li hc
    have hb : ∀ j, b j = J (u j) := fun j => by simp [b]
    have hr : ∀ x i, b.repr x i = ⟪u i, x⟫ := fun x i => by
      conv_rhs => rw [← b.sum_repr x]
      simp [inner_sum, real_inner_smul_right, hb, hu]
    rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hr, hb, unit, hu, if_pos rfl, div_one]
    change _ = ⟪u i, J (C (J (u i)))⟫
    rw [← sJ, real_inner_comm]

end algebra

end RTS.CostLaw
