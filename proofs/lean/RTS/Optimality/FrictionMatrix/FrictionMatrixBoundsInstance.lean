import RTS.Optimality.FrictionMatrix.FrictionMatrixDerivatives
import RTS.Optimality.FrictionMatrix.FrictionPoissonEveryMatrix

/-!
# The bounds for every friction matrix, and one instance (paper: `lem:friction-matrix`, `thm:friction-matrix`)

`FricMain.derivs` needs a factor `Q` of the friction matrix. `FripRoot.factor` gives one for every symmetric `Γ(x)` whose derivatives are bounded and
which has a uniform lower bound.
* `bounds`: the energy and the bounds `Merge` and `Keep` for every such friction matrix.
* `poisson`: the Poisson equation for every such friction matrix, without any other hypothesis.
* `inst`, `inst_poisson`: the target `N(0, I)` with a friction matrix that is not constant.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff

namespace RTS.FricEx

open FricDefs FripRoot FripEx
open CutSharp (BD)
open ChainBounds (Force)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {α ζ g₀ : ℝ} {Γ : E → E →L[ℝ] E}

/-- **The bounds for every friction matrix.** The target is `exp (-U)`, with a score `s` whose derivatives are bounded and which points inward. The
friction matrix `Γ(x)` is symmetric, all its derivatives are bounded, and it has a uniform lower bound. Then `Γ = Q Qᵀ` with a factor `Q` for which the
chain has an energy `V`, and the derivatives of the expectations satisfy `Merge` and `Keep`. -/
theorem bounds (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hΓ : BD Γ) (sy : ∀ x a c, ⟪a, Γ x c⟫ = ⟪c, Γ x a⟫) (g0 : 0 < g₀)
    (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, Γ x a⟫) :
    ∃ (Q : E → Csp E →L[ℝ] E) (R : E → E →L[ℝ] Csp E), Data U s Q R S α ζ ∧ fr Q = Γ ∧
      ∃ (V : E × E → ℝ) (κ K c θ₀ h₀ : ℝ), Energy s Q V κ K c θ₀ h₀ ∧ Merge s Q V ∧ Keep s Q V := by
  obtain ⟨Q, R, bQ, bR, hR, e⟩ := factor hΓ sy g0 lo
  have D : Data U s Q R S α ζ := ⟨hU, gr, hs, α0, inw, bQ, bR, hR⟩
  exact ⟨Q, R, D, e, FricMain.derivs D⟩

/-- **The Poisson equation for every friction matrix.** For every `g` of slow growth the equation `genM s Γ φ = g - ∫ g` has a solution of slow
growth. The conditions are those of `bounds`. -/
theorem poisson [MeasurableSpace E] [BorelSpace E] (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hΓ : BD Γ) (sy : ∀ x a c, ⟪a, Γ x c⟫ = ⟪c, Γ x a⟫) (g0 : 0 < g₀)
    (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, Γ x a⟫) : Solv s Γ (volume.tilted fun x => -U x) :=
  every hU gr hs α0 inw hΓ sy g0 lo fun _ _ D => FricMain.derivs D

/-- **One instance**: the target `N(0, I)` and the friction matrix `Gx a = I + σ² a aᵀ` with `σ = σ(-⟪a, x⟫)`, which is not constant for `a ≠ 0`. -/
theorem inst (a : E) : (a ≠ 0 → Gx a 0 ≠ Gx a a) ∧
    ∃ (S : ℕ → ℝ) (Q : E → Nsp E (Fin 1) →L[ℝ] E) (R : E → E →L[ℝ] Nsp E (Fin 1)),
      Data (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) Q R S 1 0 ∧ fr Q = Gx a ∧
        ∃ (V : E × E → ℝ) (κ K c θ₀ h₀ : ℝ), Energy (fun x => -x) Q V κ K c θ₀ h₀ ∧ Merge (fun x => -x) Q V ∧ Keep (fun x => -x) Q V := by
  refine ⟨varies, ?_⟩
  obtain ⟨S, hS⟩ := HypoGrad.half_force (E := E)
  obtain ⟨Q, R, D, e⟩ := data (U := fun x : E => ‖x‖ ^ 2 / 2) (S := S) (α := 1) (ζ := 0) (ι := Fin 1) (ξ := fun _ => LogisticBias.score a 1)
    (w := fun _ => 1) (contDiff_id.norm_sq ℝ |>.div_const 2) HypoGrad.half_sq hS one_pos HypoGrad.half_inw (fun _ => LogisticBias.score_bd a 1)
    (fun _ => zero_le_one) zero_le_one zero_le_one (Gx_apply a) one_pos (refresh_low (fun _ => zero_le_one) zero_le_one (Gx_apply a))
  exact ⟨S, Q, R, D, e, FricMain.derivs D⟩

/-- The Poisson equation for this instance. -/
theorem inst_poisson [MeasurableSpace E] [BorelSpace E] (a : E) :
    Solv (fun x : E => -x) (Gx a) (volume.tilted fun x : E => -(‖x‖ ^ 2 / 2)) :=
  FripEx.inst a fun _ _ _ _ _ D => FricMain.derivs D

end RTS.FricEx
