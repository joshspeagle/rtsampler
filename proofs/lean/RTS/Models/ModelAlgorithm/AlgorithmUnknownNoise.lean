import RTS.Models.ModelAlgorithm.AlgorithmModelExamples
import RTS.Models.Posteriors.UnknownNoiseRegression
import RTS.Models.Posteriors.HierarchicalUnknownNoise

/-!
# Growth of the loss with an unknown noise level (paper: `thm:models`)

The observations are normal with the variance `u + exp (2 τ)`, where `τ` is a linear function of the parameters. The inverse of the
variance, its logarithm and the loss of an observation belong to the class `MdlRunGrow.Ge` (`inv_growth`, `log_growth`, `loss_growth`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset WithLp
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlRunNoise

open MdlDefs MdlNetBase MdlNetAct MdlNetLoss MdlNetPrior MdlHierField MdlNetSigma CutSharp BatchVar MdlRunMain MdlRunRadius
  MdlRunGrow MdlRunEx

universe v

section growth

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {u : ℝ}

/-- The inverse of the variance `u + exp (2 τ)`. -/
theorem inv_growth (u0 : 0 ≤ u) (τ : Z →L[ℝ] ℝ) : Ge fun z => (u + exp (2 * τ z))⁻¹ := by
  rcases u0.eq_or_lt with rfl | u1
  · refine (congrArg Ge (funext fun z => ?_)).mp (Ge.exp ((-2 : ℝ) • τ))
    rw [zero_add, ← exp_neg]
    congr 1
    simp
  · exact (Ge.of_temp (temp_inv u1)).lin τ

/-- The logarithm of the variance `u + exp (2 τ)`. -/
theorem log_growth (u0 : 0 ≤ u) (τ : Z →L[ℝ] ℝ) : Ge fun z => log (u + exp (2 * τ z)) := by
  rcases u0.eq_or_lt with rfl | u1
  · refine (congrArg Ge (funext fun z => ?_)).mp (Ge.of_temp ((2 : ℝ) • τ).hasTemperateGrowth)
    rw [zero_add, log_exp]
    simp
  · exact (Ge.of_temp (temp_log u1)).lin τ

/-- The loss of an observation with the mean `η` and the variance `u + exp (2 τ)`. -/
theorem loss_growth (u0 : 0 ≤ u) (y : ℝ) {η : Z → ℝ} (hη : Ge η) (τ : Z →L[ℝ] ℝ) : Ge fun z => loss u y (η z) (τ z) := by
  have h1 := hη.add (Ge.const (-y))
  refine (congrArg Ge (funext fun z => ?_)).mp
    (((h1.mul h1).mul ((inv_growth u0 τ).mul (Ge.const 2⁻¹))).add ((log_growth u0 τ).mul (Ge.const 2⁻¹)))
  rw [loss, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

end growth

end RTS.MdlRunNoise
