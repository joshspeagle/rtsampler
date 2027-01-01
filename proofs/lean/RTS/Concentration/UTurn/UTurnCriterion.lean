import RTS.Concentration.UTurn.GaussianFlowHighDim

/-!
# The flow on the Gaussian is measurable in its start (paper: `prop:uturn-shift`)
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeUturn

open Sampler FlowMap FlowVarW GaussianStart LargeFlow

/-! ### Measurability -/

section mean

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {E}

theorem measurable_parts (t : ℝ) :
    Measurable (fun z : Phase E => (flow (G E) t z).1) ∧
      Measurable (fun z : Phase E => ((flow (G E) t z).2 : E)) := by
  have m := measurable_flow_right (F := G E) lip_G t
  exact ⟨m.fst, m.snd.subtype_val⟩

end mean

end RTS.LargeUturn
