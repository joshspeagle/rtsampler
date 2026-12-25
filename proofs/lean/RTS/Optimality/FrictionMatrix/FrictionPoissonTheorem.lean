import RTS.Optimality.FrictionMatrix.FrictionMatrixDerivatives
import RTS.Optimality.FrictionMatrix.FrictionPoissonEveryMatrix

/-!
# The Poisson equation for a friction matrix, part 10: the theorem (paper: `thm:friction-matrix`)

`friction` is the theorem of the paper. For a target `exp (-U)` whose score has bounded derivatives and points inward, and for every symmetric
friction matrix `Γ(x)` with bounded derivatives and a uniform lower bound, the equation `genM s Γ φ = g - ∫ g` has a solution of slow growth for
every `g` of slow growth, and two solutions differ by a constant.

It puts the parts together:
* `FripRoot.factor` writes `Γ = Q Qᵀ` with `FricDefs.Data`.
* `FricMain.derivs` proves the energy, the smoothing and the bounds up to a fixed time for the chain with this `Q` (paper: `lem:friction-matrix`).
* `FripSolve.solv` solves the equation from these three statements, and `FripRoot.unique` is the uniqueness.

`fields` is the case `Γ(x) a = γr a + γn ∑ i, w i ⟪ξ i x, a⟫ ξ i x` of friction from the errors `ξ i` of the data points, where `γr = 0` is
allowed. `refresh` is this case for `γr > 0`, where the lower bound holds by itself. `inst` is one instance: the target `N(0, I)` with a friction
matrix that is not constant.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff

namespace RTS.FripMain

open StepExpansion FricDefs FripEx DuoMatrix
open CutSharp (BD)
open ChainBounds (Force)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {α ζ g₀ : ℝ}

/-- **The Poisson equation from a factor** `Q` of the friction matrix with a right inverse. -/
theorem data {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {Q : E → F →L[ℝ] E} {R : E → E →L[ℝ] F} (D : Data U s Q R S α ζ) : Solv s (fr Q) (volume.tilted fun x => -U x) := by
  obtain ⟨V, κ, K, c, θ₀, h₀, H, hM, hK⟩ := FricMain.derivs D
  exact FripSolve.solv D H hM hK

/-- **The Poisson equation for every friction matrix.** The target is `exp (-U)` with the score `s = -∇U`. All derivatives of `s` of order one and
higher are bounded, and `⟪x, s x⟫ ≤ -α |x|² + ζ`. The matrix `Γ(x)` is symmetric, it and all its derivatives are bounded, and
`⟪a, Γ(x) a⟫ ≥ g₀ |a|²` with `g₀ > 0`. Then for every smooth `g` whose derivatives grow more slowly than every `exp (θ |z|²)` the equation
`genM s Γ φ = g - ∫ g` has a solution `φ` of the same kind, and two such solutions differ by a constant. -/
theorem friction {Γ : E → E →L[ℝ] E} (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hΓ : BD Γ) (sy : ∀ x a c, ⟪a, Γ x c⟫ = ⟪c, Γ x a⟫) (g0 : 0 < g₀)
    (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, Γ x a⟫) :
    (∀ g, Test (fun z : E × E => ‖z‖ ^ 2) {0} g → ∃ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧
        ∀ z, genM s Γ φ z = g z - ∫ y, g y ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) ∧
      ∀ g φ ψ : E × E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ → Test (fun z : E × E => ‖z‖ ^ 2) {0} ψ → (∀ z, genM s Γ φ z = g z) →
        (∀ z, genM s Γ ψ z = g z) → ∃ r, ∀ z, φ z = ψ z + r :=
  ⟨FripRoot.every hU gr hs α0 inw hΓ sy g0 lo fun _ _ D => FricMain.derivs D,
    fun _ _ _ h k eh ek => FripRoot.unique hU gr hs α0 inw hΓ sy g0 lo h k eh ek⟩

section fields

variable {ι : Type*} [Fintype ι] {γr γn : ℝ} {ξ : ι → E → E} {w : ι → ℝ} {G : E → E →L[ℝ] E}

/-- **Friction from the errors of the data points.** The matrix is `G(x) a = γr a + γn ∑ i, w i ⟪ξ i x, a⟫ ξ i x` with fields `ξ i` that are
bounded together with all their derivatives, and it has a uniform lower bound `g₀ > 0`. The numbers `γr`, `γn` and `w i` may be zero. -/
theorem fields (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hξ : ∀ i, BD (ξ i)) (w0 : ∀ i, 0 ≤ w i) (g1 : 0 ≤ γr) (g2 : 0 ≤ γn)
    (hG : ∀ x a, G x a = γr • a + γn • ∑ i, w i • ⟪ξ i x, a⟫ • ξ i x) (g0 : 0 < g₀) (lo : ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ⟪a, G x a⟫) :
    Solv s G (volume.tilted fun x => -U x) :=
  poisson hU gr hs α0 inw hξ w0 g1 g2 hG g0 lo fun _ _ D => FricMain.derivs D

/-- **Friction from the refresh and from the errors.** For `γr > 0` the lower bound holds for all fields. -/
theorem refresh (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (hξ : ∀ i, BD (ξ i)) (w0 : ∀ i, 0 ≤ w i) (g1 : 0 < γr) (g2 : 0 ≤ γn)
    (hG : ∀ x a, G x a = γr • a + γn • ∑ i, w i • ⟪ξ i x, a⟫ • ξ i x) : Solv s G (volume.tilted fun x => -U x) :=
  poisson_refresh hU gr hs α0 inw hξ w0 g1 g2 hG fun _ _ D => FricMain.derivs D

end fields

/-- **One instance**: the target `N(0, I)` and the friction matrix `I + ξ(x) ξ(x)ᵀ` with the score `ξ(x) = σ(-⟪a, x⟫) a` of one observation in logistic
regression. For `a ≠ 0` it has different values at `0` and at `a`. -/
theorem inst (a : E) : Solv (fun x : E => -x) (Gx a) (volume.tilted fun x : E => -(‖x‖ ^ 2 / 2)) ∧ (a ≠ 0 → Gx a 0 ≠ Gx a a) :=
  ⟨FripEx.inst a fun _ _ _ _ _ D => FricMain.derivs D, varies⟩

end RTS.FripMain
