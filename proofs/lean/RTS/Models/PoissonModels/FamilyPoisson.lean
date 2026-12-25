import RTS.Models.PoissonModels.SmoothLimits
import RTS.Models.PoissonModels.FamilySemigroupDerivatives

/-!
# Decay and the Poisson equation for a family of kinetic chains (steps for `thm:minibatch` and `thm:averages` on general models)

`MdlDefs.Mem c γ s V` says that the force `s` with the energy `V` belongs to the family with the constants `c`. The theorems here have
constants that depend on `c`, on `γ` and on the test functions, and that are the same for all members.

* `decay : Decay E`. The expectations of the chain converge geometrically in the time `m / n`, from every start.
* `poisson : Limit E`. If members agree with a limit force on growing balls, then the limit force has a solution of the Poisson equation
  `gen φ = g - a`, and the derivatives of `φ` grow more slowly than `exp (θ V)` for every `θ > 0`.
* `limit : Merge E → Keep E → Limit E` is the step to `poisson` that takes the bounds of the derivatives as hypotheses. `MdlDrv` proves them.

How the modules fit together:
1. `MdlDecFoster`: moments of `exp (θ V)` along the chain, integrability, and the semigroup property.
2. `MdlDecOver`: the energy stays below a level for unit time with high probability. On this event the change of noise has a density that is
   bounded below, so the laws after unit time from two starts of bounded energy overlap.
3. `MdlDecHarris`: the drift and the overlap give a contraction, and its iteration gives the decay.
4. `MdlDecPot`: together with `Merge` and `Keep` (from `MdlDrv`), the decay holds for all derivatives. The normalized sums of the centered
   expectations have derivatives with common bounds.
5. `MdlDecGen`: one step of the chain against the generator at a fixed state.
6. `MdlDecLim`: limits along an ultrafilter, first over the step size for every member, then over the members.
`MdlDecEx` applies the theorems to single potentials, so the hypotheses can hold. `MdlCutAll` applies them to the truncated potentials of a
model, a family whose derivatives have no common bound.
-/

namespace RTS.MdlDec

open Schedules MdlDefs MdlDecFoster

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Geometric decay for a family.** For `0 < θ ≤ θ₀` there are `C` and `ρ < 1` such that for every member, for all large `n`, and for every
function `g` with `|g| ≤ A exp (θ V)`, the mean of `g` after `m` steps of size `1/n` differs from its limit by at most
`C A ρ ^ ⌊m / n⌋ exp (θ V z)`. The constants `C` and `ρ` depend on the family, on `γ` and on `θ`. -/
theorem decay : Decay E := by
  intro c hc γ hγ θ h0 h1
  obtain ⟨C, ρ, C0, ρ0, ρ1, h⟩ := MdlDecHarris.decay E hc hγ h0 h1
  refine ⟨C, ρ, C0, ρ0, ρ1, fun s V hm => ?_⟩
  obtain ⟨n₀, F⟩ := Foster.of_mem hc hm h0 h1
  exact ⟨n₀, fun n hn A g hg m z => h s V hm n₀ F n hn A g hg m z⟩

/-- **The Poisson equation of a limit of members.** Let the forces `s j`, the energies `V j` and the test functions `g j` agree with `s'`, `V'`
and `g'` on every ball for all large `j`. Then `gen s' γ φ = g' - a` has a smooth solution. The derivative of order `i` of `φ` is at most
`Φ i θ * exp (θ V')` for every `θ > 0`, where `Φ` depends on the family, on `γ` and on the growth of the `g j`. The hypotheses `Merge` and `Keep`
are the bounds for the derivatives of the expectations. -/
theorem limit (hM : Merge E) (hK : Keep E) : Limit E := MdlDecLim.limit E hM hK

/-- **The Poisson equation of a limit of members**, without a further hypothesis (see `limit`). -/
theorem poisson : Limit E := limit (MdlDrv.merge E) (MdlDrv.keep E)

end RTS.MdlDec
