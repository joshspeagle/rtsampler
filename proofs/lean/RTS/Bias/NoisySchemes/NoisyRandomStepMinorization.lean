import RTS.Bias.NoisySchemes.NoisyRandomStepErgodic

/-!
# The path length of a word with noisy scores (paper: `prop:noisy-scheme`(i))

`arcs_pn`: the path length of a word with noise vectors is the one of its drifts.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.NmixMinor

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasMain BiasTame BiasSource BiasRun BiasDrift
    MixtWord
open BiasHarris BiasAbstract BiasShoot BiasDoeblin BiasErgodic
open NmixWord NmixMerge NmixSum NmixChain NmixErg BiasEqui BiasRadial
open BiasPath (N2 N2_nonneg ex arcs run_dev)
open CoordPath (seqL cons cons_law measurable_cons)
open BiasExp (em em_nonneg)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem arcs_pn (l : List Sub) : ∀ ω : ℕ → E, arcs (pn l ω) = darc l := by
  induction l with
  | nil => intro ω; rfl
  | cons s l ih => intro ω; cases s <;> simp only [pn, arcs, darc, ih (sh ω)]

end RTS.NmixMinor
