import RTS.Accuracy.ErrorOfAverages.AverageConstants
import RTS.Accuracy.BiasSize.PoissonUniqueGaussian
import RTS.Collapse.LowRankNoise.RankKCollapse

/-!
# The hypotheses on a factor of a product target (paper: `cor:blocks`)

* `it_lift`: composition with a linear contraction does not increase the derivatives.
* `Pot`: the hypotheses on a factor that has no bound for its Hessian.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkGeom

open DerivNorm StepExpansion ExplGrad AnisoCollapse HypoSize MinibatchInstances
open ChainBounds (Force)
open ChainGenerator (gen lapV gauss_second)

section lift
variable {Z Z' G : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- Composition with a linear contraction does not increase the derivatives. -/
theorem it_lift (L : Z →L[ℝ] Z') (hL : ‖L‖ ≤ 1) {φ : Z' → G} (h : ContDiff ℝ ∞ φ) (i : ℕ) (z : Z) :
    ‖iteratedFDeriv ℝ i (fun z => φ (L z)) z‖ ≤ ‖iteratedFDeriv ℝ i φ (L z)‖ := by
  have e : iteratedFDeriv ℝ i (fun z => φ (L z)) z = (iteratedFDeriv ℝ i φ (L z)).compContinuousLinearMap fun _ => L :=
    ContinuousLinearMap.iteratedFDeriv_comp_right L h z (by exact_mod_cast le_top)
  rw [e]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

end lift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Submodule ℝ E}

section pot

/-- **The hypotheses on a factor without a bound for its Hessian**: a smooth potential `U` with the score `s = -∇U`, bounded
derivatives of `s` of order one and higher, and an inward drift. -/
structure Pot (U : E → ℝ) (s : E → E) : Prop where
  smooth : ContDiff ℝ ∞ U
  grad : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫
  force : ∃ S, Force s S
  inward : ∃ α ζ : ℝ, 0 < α ∧ ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ

end pot

end RTS.BlkGeom
