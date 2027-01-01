import RTS.Optimality.StrongBatchNoise.StrongNoiseCost
import RTS.Optimality.PositionCovariance.PositionCovAlgorithm
import RTS.Accuracy.ErrorOfAverages.AverageConstants
import RTS.Accuracy.BiasSize.BiasCoefficientAlgorithm

/-!
# Data for the examples with strong noise (paper: `thm:strong-general`, `cor:strong-cost`)

The errors of the scores are `± a √D e_j` with equal probabilities, where `e_j` is an orthonormal basis of the `D`-dimensional space
and `a = √(2 B γn / h)`. Their covariance is `a² I`, and their third moments vanish. `batch_law` is the law of a batch of these
errors. `logistic_target` says that the posterior of logistic regression with a Gaussian prior is a target of `HypoSize.Target`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.StrnCase

open StepExpansion StepBias ChainStep ChainGenerator ChainBounds MinibatchTheorem ExplGrad TavgAlgo CutSharp BatchVar GrowData
  HypoSize StrnAlgo StrnCost
open LogisticBias (score loss)
open ExplThird (tri)

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- The index set of the errors: a direction and a sign. -/
abbrev Ix : Type := Fin (Module.finrank ℝ E) × Bool

variable (E) in
/-- The probability of each error. -/
noncomputable def wx (_ : Ix E) : ℝ := (2 * Module.finrank ℝ E : ℝ)⁻¹

/-- The errors `± √D e_j`. -/
noncomputable def axis (i : Ix E) (_ : E) : E :=
  ((if i.2 then 1 else -1) * √(Module.finrank ℝ E)) • stdOrthonormalBasis ℝ E i.1

theorem dim_pos [Nontrivial E] : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos

theorem wx_sum [Nontrivial E] : ∑ i, wx E i = 1 := by
  have := dim_pos (E := E)
  simp only [wx, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  push_cast; field_simp

theorem wx_pos (i : Ix E) : 0 ≤ wx E i := by unfold wx; positivity

variable [MeasurableSpace E] [BorelSpace E]
variable {J : Type v} [Fintype J] [DecidableEq J] {κ γr γn : ℝ}

/-- The law of the batch of two halves of independent draws from the errors `± √D e_j`. -/
theorem batch_law [Nontrivial E] : ∃ ν : Measure ((J → Ix E) × (J → Ix E)), IsProbabilityMeasure ν ∧ ∀ b, ν.real {b} = pp (pr (wx E)) b := by
  have pr1 : ∑ β : J → Ix E, pr (wx E) β = 1 := pr_sum wx_sum
  refine law_batch (fun b => mul_nonneg (prod_nonneg fun j _ => wx_pos (b.1 j)) (prod_nonneg fun j _ => wx_pos (b.2 j))) ?_
  simp only [pp, Fintype.sum_prod_type, ← mul_sum, pr1, mul_one]

/-- The posterior of logistic regression with a Gaussian prior of precision `lam`, for every data set `(a i, y i)`. -/
theorem logistic_target {I : Type*} [Fintype I] (a : I → E) (y : I → ℝ) {lam : ℝ} (l0 : 0 < lam) :
    Target (fun x => ∑ i, log (1 + exp (-(y i * ⟪a i, x⟫))) + lam / 2 * ‖x‖ ^ 2) (LogisticBias.full (fun i => score (a i) (y i)) lam)
      lam lam :=
  concave_target (l := fun i => loss (a i) (y i)) (fun i => LogisticBias.loss_smooth _ _) (fun i => LogisticBias.score_bd _ _)
    (fun i => LogisticBias.loss_grad _ _) (fun i x w => TavgCor.logistic_concave _ _ x w) l0

end RTS.StrnCase
