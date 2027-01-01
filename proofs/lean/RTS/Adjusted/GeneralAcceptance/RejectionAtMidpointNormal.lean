import RTS.Adjusted.GeneralAcceptance.RidgeLinearTerm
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
theorem gauss [Nontrivial E] : Smo (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) 1 0 := by
  have T := (RidgeLinearTerm.prior (P := (1 : E →L[ℝ] E)) (a := fun n : Fin 0 => n.elim0) (ψ := fun n => n.elim0) (m₂ := 0) (m₃ := 0) (Λ := 0) one_pos
    (fun x y => rfl) (fun x => by simp) (fun n => n.elim0) (fun n => n.elim0) (fun n => n.elim0) (fun n => n.elim0) (fun x => by simp) le_rfl le_rfl le_rfl 0).smo
  have eU : RidgeLinearTerm.potential (1 : E →L[ℝ] E) 0 (fun n : Fin 0 => n.elim0) (fun n => n.elim0) = fun x => ‖x‖ ^ 2 / 2 := by
    ext x; simp [RidgeLinearTerm.potential]
  have es : RidgeLinearTerm.scoreAt (1 : E →L[ℝ] E) 0 (fun n : Fin 0 => n.elim0) (fun n => n.elim0) = fun x => -x := by
    ext1 x; simp [RidgeLinearTerm.scoreAt, AccExRidge.sco]
  rw [eU, es] at T
  simpa using T

end RTS.AccPointEx
