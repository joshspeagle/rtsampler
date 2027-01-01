import RTS.Cost.CostLaw.CostTwoHalves
import RTS.Directional.StepRule.StepRuleStatement
import RTS.Directional.GaussianNoise.GaussianByCovariance

/-!
# Two lemmas for the cost law under the step rule of the algorithm (paper: `thm:cost-law`)
-/

open Real Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.CostRule

open BatchVar CutSharp HalvesRule
open CostHalves (Within Limit Law lam law3)
open CostLinear (Fin3)
open CostLaw (unit)
open NoiseLimit (Fin2 lin)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {H : E →L[ℝ] E} {m : E}
    {h γ : ℝ}

omit [MeasurableSpace E] [BorelSpace E] in
/-- A bound of the quadratic form bounds the largest eigenvalue. -/
theorem lmax_le_of {R : E →L[ℝ] E} (sR : ∀ x y, ⟪R x, y⟫ = ⟪x, R y⟫) {c : ℝ} (c0 : 0 ≤ c)
    (hR : ∀ x, ⟪R x, x⟫ ≤ c * ‖x‖ ^ 2) : lmax R ≤ c :=
  Real.iSup_le (fun i => by
    rw [AlgoTwo.ev_form sR]
    have := hR (AlgoTwo.eb R i)
    rwa [(AlgoTwo.eb R).orthonormal.1 i, one_pow, mul_one] at this) c0

/-- A start of the chain with finite second moments and an empty sum. -/
theorem start {X : Measure (E × E)} (hX : Fin2 m X) : Fin3 m (X.prod (Measure.dirac 0)) := by
  have := hX.1
  refine ⟨inferInstance, fun z w => ?_⟩
  have mi : Measurable fun x : E × E => (x, (0 : E)) := by fun_prop
  rw [Measure.prod_dirac, memLp_map_measure_iff (NoiseCost.fn_meas z w).aestronglyMeasurable mi.aemeasurable]
  exact (hX.2 z).ae_eq (.of_forall fun x => by simp [NoiseCost.fn])

end RTS.CostRule
