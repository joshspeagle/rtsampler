import RTS.Accuracy.ErrorOfAverages.AlgorithmAverages
import RTS.Accuracy.BiasSize.BiasSizeEveryFriction

/-!
# The likelihood of logistic regression (paper: `thm:averages`)

`logistic_concave`: the likelihood of logistic regression is log-concave.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.TavgCor

open StepExpansion StepBias ChainStep StepSplitting ChainGenerator ChainBounds BiasFormula MinibatchBias ExplGrad ExplAlgo
  ExplBound
  TavgChain TavgRun TavgSpace TavgAlgo CutSharp AlgoTwo BatchVar GrowData GrowKernel GrowRuns HypoGrad HypoSize
open NfxBias (One Order2 Order2.unique)
open LogisticBias (err score loss)

universe w

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] [MeasurableSpace (J → ι)]

variable [MeasurableSingletonClass ((J → ι) × (J → ι))] {ν : Measure ((J → ι) × (J → ι))} [IsProbabilityMeasure ν]
  {κ γ : ℝ} {s : E → E} {ξ : ι → E → E} {U : E → ℝ} {w' : ι → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The likelihood of logistic regression is log-concave. -/
theorem logistic_concave (a : E) (y : ℝ) (x w : E) : 0 ≤ -⟪fderiv ℝ (score a y) x w, w⟫ := by
  have d : HasFDerivAt (score a y) (((-(sigmoid (-(y * ⟪a, x⟫)) * (1 - sigmoid (-(y * ⟪a, x⟫)))) * y ^ 2) •
      innerSL ℝ a).smulRight a) x := by
    have h1 : HasFDerivAt (fun x => -(y * ⟪a, x⟫)) (-(y • innerSL ℝ a)) x := ((innerSL ℝ a).hasFDerivAt.const_mul y).neg
    have h2 := ((hasDerivAt_sigmoid (-(y * ⟪a, x⟫))).comp_hasFDerivAt x h1).mul_const y
    refine (h2.smul_const a).congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, _root_.neg_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1; ring
  rw [d.fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
  have q := (RateExample.quarter (-(y * ⟪a, x⟫))).1
  have : 0 ≤ sigmoid (-(y * ⟪a, x⟫)) * (1 - sigmoid (-(y * ⟪a, x⟫))) * (y ^ 2 * ⟪a, w⟫ ^ 2) := by positivity
  linarith

end RTS.TavgCor
