import RTS.Models.PoissonModels.PoissonModelsExamples
import RTS.Models.PoissonModels.FamilyPoisson
import RTS.Models.PoissonModels.FamilySemigroupDerivatives

/-!
# The Poisson equation for models without a further hypothesis (last module of the family `MdlCut*`, see `MdlCutTrunc`)

`MdlDrv.merge`, `MdlDrv.keep` and `MdlDec.limit` prove the statement `MdlDefs.Limit E` that `MdlCut.poisson` takes as a hypothesis.
`solvable` is the result. `solvable_pot` applies it to the potential `1 + ‖x‖² / 2 + b ‖x‖⁴`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlCutAll

open MinibatchInstances MdlDefs MdlCutEx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {L : E → ℝ} {F s : E → E} {γ b : ℝ}

/-- **The Poisson equation for models.** `L` is the potential of a `Model` and `s = -∇L`. For every friction `γ > 0` and every smooth `g`
whose derivatives grow more slowly than `e^{θ (L(x) + ‖v‖²)}` for all `θ > 0`, there is `φ` of the same kind with
`gen s γ φ = g - ∫ g d(π ⊗ N(0, I))`, where `π` has the density `e^{-L}`. -/
theorem solvable (h : Model L F) (hs : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) (hγ : 0 < γ) :
    Solvable (Nm L) {0} (volume.tilted fun x => -L x) s γ :=
  MdlCut.poisson (MdlDec.limit (MdlDrv.merge E) (MdlDrv.keep E)) h hs hγ

/-- `solvable` for the potential `1 + ‖x‖² / 2 + b ‖x‖⁴` with `b ≥ 0`. -/
theorem solvable_pot (hb : 0 ≤ b) (hγ : 0 < γ) :
    Solvable (Nm (pot b)) {0} (volume.tilted fun x : E => -pot b x) (fun x => (-(1 + 4 * b * ‖x‖ ^ 2)) • x) γ :=
  solvable (model hb) (force_pot b) hγ

end RTS.MdlCutAll
