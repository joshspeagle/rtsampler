import RTS.Dynamics.GaussianEnergy.MartsEnergyError
import RTS.Dynamics.GaussianEnergy.KdkGeneralStatement

/-!
# Two kicks by the same field vector (paper: `rem:beskos-kdk`)
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeKdk

open Sampler GaussianStart RadialStep Trajectory MartsLimit

section split

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem two_axis {v : E} (hv : v ≠ 0) :
    ‖v + v‖ = ‖v‖ + ‖v‖ ∧ ‖v + v‖⁻¹ • (v + v) = ‖v‖⁻¹ • v := by
  have h : ‖v + v‖ = ‖v‖ + ‖v‖ := by rw [← two_smul ℝ v, norm_smul]; norm_num; ring
  have p := norm_pos_iff.mpr hv
  refine ⟨h, ?_⟩
  rw [h, ← two_smul ℝ v, smul_smul]; congr 1; field_simp; ring

/-- Two kicks by the same field vector are one kick of twice the arc. -/
theorem KK_two (v : E) (u : Dir E) : KK v (KK v u) = KK (v + v) u := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [KK_zero]
  ext
  obtain ⟨a, b⟩ := two_axis hv
  change kick ‖v‖ (‖v‖⁻¹ • v) (kick ‖v‖ (‖v‖⁻¹ • v) (u : E)) = kick ‖v + v‖ (‖v + v‖⁻¹ • (v + v)) (u : E)
  rw [kick_kick _ _ (polar hv).1 (norm_dir u), b, a]

theorem ZK_two (v : E) (u : Dir E) : ZK (v + v) u = ZK v (KK v u) * ZK v u := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [ZK, Z]
  obtain ⟨a, b⟩ := two_axis hv
  rw [ZK, b, a, Z_add _ _ (polar hv).1 (norm_dir u)]; rfl

end split

end RTS.LargeKdk
