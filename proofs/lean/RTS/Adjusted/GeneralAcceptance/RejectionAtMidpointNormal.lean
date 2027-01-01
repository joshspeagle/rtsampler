import RTS.Adjusted.GeneralAcceptance.AcceptanceTargetFamilies
import RTS.Adjusted.GeneralAcceptance.RejectionAtMidpoint

/-!
# The standard normal law in the class of targets (paper: `thm:acceptance`)

`gauss`: the standard normal law `U x = |x|² / 2` is in the class `Smo` with `M = 1` and `N = 0`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RTS.AccPointEx

open Sampler AccDefs AccPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The standard normal law** belongs to the class of targets with `M = 1` and `N = 0`. -/
theorem gauss : Smo (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) 1 0 := by
  have h := AccExClass.normal (P := ContinuousLinearMap.id ℝ E) (fun x y => rfl) (m := 1) (M := 1) one_pos (fun x => by simp) one_pos
    ContinuousLinearMap.norm_id_le
  simpa using h

end RTS.AccPointEx
