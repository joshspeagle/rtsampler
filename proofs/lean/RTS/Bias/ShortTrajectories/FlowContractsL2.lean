import RTS.Bias.RadialTargets.CleanBiasGaussian
import RTS.Bias.SmallArcs.SmallArcGap

/-!
# The refreshed flow is reversible (paper: `thm:gauss-clean`(i), `thm:clean-general`)

* `reversible_Pk`: the chain with exact trajectories is reversible with respect to the target.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapL2

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasErgodic BiasPot ReversibleChain
  CleanSeriesGap StepBias

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- **The chain with exact trajectories is reversible** with respect to the target. -/
theorem reversible_Pk (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S : ℝ) : (Pk L S).IsReversible (pos L) := by
  haveI := h.prob
  haveI := markov_Pk h S
  have R := rev_flow h.score hD S
  have key : ∀ A B : Set E, MeasurableSet A → MeasurableSet B → ∫⁻ x in A, Pk L S x B ∂pos L =
      ∫⁻ p, (A ×ˢ B).indicator 1 (p.1, fend (fld (scr L)) S p) ∂((pos L).prod (unif E)) := fun A B hA hB => by
    have m1 : Measurable fun p : E × Dir E => (A ×ˢ B).indicator (1 : E × E → ℝ≥0∞) (p.1, fend (fld (scr L)) S p) :=
      (measurable_one.indicator (hA.prod hB)).comp (measurable_fst.prodMk (meas_fend h S))
    rw [lintegral_prod _ m1.aemeasurable, ← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    have e1 : Pk L S x B = ∫⁻ u, B.indicator 1 (fend (fld (scr L)) S (x, u)) ∂unif E := by
      rw [← lintegral_indicator_one hB, Pk, lintegral_ker (meas_fend h S) (measurable_one.indicator hB)]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, e1]
      refine lintegral_congr fun u => ?_
      by_cases hy : fend (fld (scr L)) S (x, u) ∈ B <;> simp [hx, hy, indicator]
    · rw [indicator_of_notMem hx]
      symm
      refine (lintegral_congr fun u => ?_).trans lintegral_zero
      simp [hx, indicator]
  intro A B hA hB
  rw [key A B hA hB, key B A hB hA]
  have s := R.sym (fun p => (A ×ˢ B).indicator 1 p) (measurable_one.indicator (hA.prod hB))
  simp only [neg_zero, exp_zero, ENNReal.ofReal_one, mul_one] at s
  refine Eq.trans s (lintegral_congr fun p => ?_)
  change (A ×ˢ B).indicator (1 : E × E → ℝ≥0∞) (fend (fld (scr L)) S p, p.1) = (B ×ˢ A).indicator (1 : E × E → ℝ≥0∞) (p.1, fend (fld (scr L)) S p)
  by_cases h1 : p.1 ∈ B <;> by_cases h2 : fend (fld (scr L)) S p ∈ A <;> simp [h1, h2, indicator]

end RTS.GapL2
