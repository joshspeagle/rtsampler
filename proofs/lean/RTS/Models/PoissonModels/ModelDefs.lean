import RTS.Directional.MiniBatchBias.MiniBatchTorusSpace

/-!
# Families of kinetic chains with common constants, and models with a descent field

`Con` collects constants. `Mem c γ s V` says that the force `s` with the energy `V` belongs to the family with the constants `c`. The
estimates for a family may use the constants in `c` only. The last fields of `Mem` are particular to the member, and the smallest number
of steps per unit time may depend on it.

`Model L F` is a class of potentials `L` that need no bounds on the derivatives. All derivatives of `L` grow more slowly than `exp (θ L)`
for every `θ > 0`, and `F` is a Lipschitz vector field along which `L` and the distance from the origin increase far out.

`Merge`, `Keep`, `Decay` and `Limit` are the statements that connect the modules with the prefix `Mdl`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal ContDiff

namespace RTS.MdlDefs

open KineticChain ChainBounds Schedules DerivNorm ChainGenerator

/-- The constants of a family. -/
structure Con where
  /-- the largest exponent -/
  θ₀ : ℝ
  /-- the rate of the drift for the exponent `θ` -/
  κ : ℝ → ℝ
  /-- the additive constant of the drift for the exponent `θ` -/
  K : ℝ → ℝ
  /-- growth of the derivative of order `i` of the force -/
  S : ℕ → ℝ → ℝ
  /-- growth of the state -/
  X : ℝ → ℝ
  /-- a bound for the energy on the ball of radius `R` -/
  b : ℝ → ℝ
  /-- a radius for the sublevel set of the energy at the level `R` -/
  r : ℝ → ℝ

/-- The conditions on the constants. -/
structure Con.Ok (c : Con) : Prop where
  θ0 : 0 < c.θ₀
  κ0 : ∀ θ, 0 < θ → θ ≤ c.θ₀ → 0 < c.κ θ ∧ c.κ θ ≤ 1
  K0 : ∀ θ, 0 < θ → θ ≤ c.θ₀ → 0 ≤ c.K θ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A member of the family with the constants `c`: a force `s` with an energy `V`. -/
structure Mem [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (c : Con) (γ : ℝ) (s : E → E) (V : E × E → ℝ) :
    Prop where
  cont : Continuous V
  nonneg : ∀ z, 0 ≤ V z
  slow : ∀ (i : ℕ) (θ : ℝ), 0 < θ → ∀ z : E × E, ‖iteratedFDeriv ℝ i s z.1‖ ≤ c.S i θ * exp (θ * V z)
  pos : ∀ θ : ℝ, 0 < θ → ∀ z : E × E, ‖z‖ ≤ c.X θ * exp (θ * V z)
  low : ∀ (R : ℝ) (z : E × E), ‖z‖ ≤ R → V z ≤ c.b R
  high : ∀ (R : ℝ) (z : E × E), V z ≤ R → ‖z‖ ≤ c.r R
  /-- for small steps, how small may depend on the member -/
  drift : ∀ θ, 0 < θ → θ ≤ c.θ₀ → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ z,
    ∫⁻ ζ, ENNReal.ofReal (exp (θ * V (stp s γ (1 / n) z ζ))) ∂stdGaussian E ≤
      ENNReal.ofReal ((1 - c.κ θ / n) * exp (θ * V z) + c.K θ / n)
  /-- particular to the member -/
  force : ∃ S' : ℕ → ℝ, Force s S'
  /-- particular to the member -/
  shift : ∃ A : ℝ, ∀ z w : E × E, V (z + w) ≤ 2 * V z + A * (1 + ‖w‖ ^ 2)

/-- `g` is smooth, and its derivatives grow with the constants `G`. -/
def Rated (V : E × E → ℝ) (G : ℕ → ℝ → ℝ) (g : E × E → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ (i : ℕ) (θ : ℝ), 0 < θ → ∀ z, dn i g z ≤ G i θ * exp (θ * V z)

/-- `f j = f'` on every ball for all large `j`. -/
def Local {F X : Type*} [Norm F] (f : ℕ → F → X) (f' : F → X) : Prop :=
  ∀ R : ℝ, ∃ J : ℕ, ∀ j ≥ J, ∀ z, ‖z‖ ≤ R → f j z = f' z

section statements

variable (E) [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Derivatives after unit time**, for a function without derivatives. -/
def Merge : Prop :=
  ∀ c : Con, c.Ok → ∀ γ : ℝ, 0 < γ → ∀ (k : ℕ) (θ : ℝ), 0 < θ → 4 * θ ≤ c.θ₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (s : E → E) (V : E × E → ℝ), Mem c γ s V → ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ (A : ℝ) (f : E × E → ℝ), Gr V θ A f →
      ContDiff ℝ ∞ (Ex s γ n f n) ∧ ∀ z, dn k (Ex s γ n f n) z ≤ C * A * exp (2 * θ * V z)

/-- **Derivatives up to unit time**, for a smooth function. -/
def Keep : Prop :=
  ∀ c : Con, c.Ok → ∀ γ : ℝ, 0 < γ → ∀ (k : ℕ) (θ : ℝ), 0 < θ → 4 * θ ≤ c.θ₀ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (s : E → E) (V : E × E → ℝ), Mem c γ s V → ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ m ≤ n, ∀ (A : ℝ) (f : E × E → ℝ),
      ContDiff ℝ ∞ f → (∀ i, ∃ B, ∀ z, dn i f z ≤ B * exp (θ * V z)) → (∀ z, dn k f z ≤ A * exp (θ * V z)) →
      ContDiff ℝ ∞ (Ex s γ n f m) ∧ ∀ z, dn k (Ex s γ n f m) z ≤ C * A * exp (2 * θ * V z)

/-- **Geometric decay**, with a rate that depends on the family only. -/
def Decay : Prop :=
  ∀ c : Con, c.Ok → ∀ γ : ℝ, 0 < γ → ∀ θ : ℝ, 0 < θ → θ ≤ c.θ₀ → ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ (s : E → E) (V : E × E → ℝ), Mem c γ s V → ∃ n₁ : ℕ, ∀ n ≥ n₁, ∀ (A : ℝ) (g : E × E → ℝ), Gr V θ A g →
      ∀ m z, |Ex s γ n g m z - ChainPoisson.avg s γ n g| ≤ C * A * ρ ^ (m / n) * exp (θ * V z)

/-- **The Poisson equation of a limit of members**, with constants that depend on the family only. -/
def Limit : Prop :=
  ∀ c : Con, c.Ok → ∀ γ : ℝ, 0 < γ → ∀ G : ℕ → ℝ → ℝ, ∃ Φ : ℕ → ℝ → ℝ,
    ∀ (s : ℕ → E → E) (V g : ℕ → E × E → ℝ) (s' : E → E) (V' g' : E × E → ℝ), (∀ j, Mem c γ (s j) (V j)) →
      (∀ j, Rated (V j) G (g j)) → Local s s' → Local V V' → Local g g' → ContDiff ℝ ∞ s' → ContDiff ℝ ∞ g' →
      ∃ (φ : E × E → ℝ) (a : ℝ), Rated V' Φ φ ∧ ∀ z, gen s' γ φ z = g' z - a

end statements

/-- A potential `L` with a descent field `F`. -/
structure Model (L : E → ℝ) (F : E → E) : Prop where
  smooth : ContDiff ℝ ∞ L
  one : ∀ x, 1 ≤ L x
  slow : ∀ (i : ℕ) (θ : ℝ), 0 < θ → ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ i L x‖ ≤ A * exp (θ * L x)
  pos : ∀ θ : ℝ, 0 < θ → ∃ A : ℝ, ∀ x, ‖x‖ ≤ A * exp (θ * L x)
  lip : ∃ ℓ : ℝ, ∀ x y, ‖F x - F y‖ ≤ ℓ * ‖x - y‖
  size : ∃ C : ℝ, ∀ x, ‖F x‖ ^ 2 ≤ C * L x
  inw : ∃ α : ℝ, 0 < α ∧ Tendsto (fun x => fderiv ℝ L x (F x) - α * ‖F x‖ ^ 2) (cocompact E) atTop
  out : ∃ α : ℝ, 0 < α ∧ Tendsto (fun x => ⟪x, F x⟫ - α * ‖F x‖ ^ 2) (cocompact E) atTop

/-- The function that measures growth for a model. -/
def Nm (L : E → ℝ) (z : E × E) : ℝ := L z.1 + ‖z.2‖ ^ 2

end RTS.MdlDefs
