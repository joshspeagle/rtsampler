import RTS.Bias.Shadow.ModifiedDensity
import RTS.Bias.BiasRemarks.FlowRemarks

/-!
# The normalizer of a kick is continuous

`continuous_ZK`: the normalizer `ZK w u` of a kick is continuous in the vector `w` and the direction `u`.
-/

open MeasureTheory Measure Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.TextCleanDefect

open RTS.Sampler RTS.FlowMap RTS.FlowSteps RTS.ShadowMain RTS.ShadowDensity RTS.AvgKick

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section continuity
variable [FiniteDimensional ℝ E] {F : E → E}

theorem continuous_ZK {Y : Type*} [TopologicalSpace Y] {w : Y → E} {u : Y → Dir E} (hw : Continuous w) (hu : Continuous u) :
    Continuous fun y => ZK (w y) (u y) := by
  have h : Continuous fun p : E × E => Zt p.1 p.2 := (contDiff_Zt (E := E) (n := 0)).continuous
  have h2 : Continuous fun y => ((w y, (u y : E)) : E × E) := hw.prodMk (continuous_subtype_val.comp hu)
  exact (h.comp h2).congr fun y => Zt_dir (w y) (u y)

end continuity

end RTS.TextCleanDefect
