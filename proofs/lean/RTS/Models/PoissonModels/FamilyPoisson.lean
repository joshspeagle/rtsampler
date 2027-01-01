import RTS.Models.PoissonModels.SmoothLimits
import RTS.Models.PoissonModels.FamilySemigroupDerivatives

/-!
# The Poisson equation for a family of kinetic chains (steps for `thm:minibatch` and `thm:averages` on general models)

`MdlDefs.Mem c γ s V` says that the force `s` with the energy `V` belongs to the family with the constants `c`. The theorem here has
constants that depend on `c`, on `γ` and on the test functions, and that are the same for all members.

* `limit : Merge E → Keep E → Limit E`. If members agree with a limit force on growing balls, then the limit force has a solution of the
  Poisson equation `gen φ = g - a`, and the derivatives of `φ` grow more slowly than `exp (θ V)` for every `θ > 0`. The bounds of the
  derivatives of the expectations are hypotheses. `MdlDrv` proves them.

How the modules fit together:
1. `MdlDecFoster`: moments of `exp (θ V)` along the chain, integrability, and the semigroup property.
2. `MdlDecOver`: the energy stays below a level for unit time with high probability. On this event the change of noise has a density that is
   bounded below, so the laws after unit time from two starts of bounded energy overlap.
3. `MdlDecHarris`: the drift and the overlap give a contraction, and its iteration gives the decay.
4. `MdlDecPot`: together with `Merge` and `Keep` (from `MdlDrv`), the decay holds for all derivatives. The normalized sums of the centered
   expectations have derivatives with common bounds.
5. `MdlDecGen`: one step of the chain against the generator at a fixed state.
6. `MdlDecLim`: limits along an ultrafilter, first over the step size for every member, then over the members.
`MdlCutAll` applies the theorem to the truncated potentials of a model, a family whose derivatives have no common bound.
-/

namespace RTS.MdlDec

open Schedules MdlDefs MdlDecFoster

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The Poisson equation of a limit of members.** Let the forces `s j`, the energies `V j` and the test functions `g j` agree with `s'`, `V'`
and `g'` on every ball for all large `j`. Then `gen s' γ φ = g' - a` has a smooth solution. The derivative of order `i` of `φ` is at most
`Φ i θ * exp (θ V')` for every `θ > 0`, where `Φ` depends on the family, on `γ` and on the growth of the `g j`. The hypotheses `Merge` and `Keep`
are the bounds for the derivatives of the expectations. -/
theorem limit (hM : Merge E) (hK : Keep E) : Limit E := MdlDecLim.limit E hM hK

end RTS.MdlDec
