import RTS.Accuracy.TwoSided.FrictionMatrixDynamics
import RTS.Directional.MiniBatchBias.MiniBatchTorusSpace

/-!
# Langevin dynamics with a friction matrix that depends on the position: definitions (paper: `thm:friction-matrix`)

The friction matrix is `G(x) = Q(x) Q(x)ᵀ`, where `Q(x)` maps a noise space `F` to the space `E` of the positions. The generator is
`DuoMatrix.genM s G`. The chain `stQ` with the step `h` approximates the dynamics, and `Op` is the expectation after one step.

* `Data`: the conditions on the target, on `Q` and on a right inverse `R` of `Q`.
* `Energy`: a function `V` of the state whose exponential moments decrease along the chain.
* `Merge`, `Keep`: bounds for the derivatives of expectations, uniform in the step `h = 1 / n`.
* `Solv`: the Poisson equation `genM s G φ = g - ∫ g` has a solution of slow growth for every `g` of slow growth.

`Fric*` proves `Energy`, `Merge` and `Keep` from `Data`. `Frip*` proves `Solv` from these three.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.FricDefs

open DerivNorm StepExpansion DuoMatrix
open CutSharp (BD)
open ChainBounds (Force)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The friction matrix `G(x) = Q(x) Q(x)ᵀ`. -/
noncomputable def fr (Q : E → F →L[ℝ] E) (x : E) : E →L[ℝ] E := Q x ∘L ContinuousLinearMap.adjoint (Q x)

/-- The velocity after one step of size `h` with the standard normal vector `ζ`. -/
noncomputable def vlQ (s : E → E) (Q : E → F →L[ℝ] E) (h : ℝ) (z : E × E) (ζ : F) : E :=
  z.2 + h • (s z.1 - fr Q z.1 z.2) + √(2 * h) • Q z.1 ζ

/-- One step of the chain: a kick with friction and noise, and a drift with the new velocity. -/
noncomputable def stQ (s : E → E) (Q : E → F →L[ℝ] E) (h : ℝ) (z : E × E) (ζ : F) : E × E :=
  (z.1 + h • vlQ s Q h z ζ, vlQ s Q h z ζ)

/-- **The conditions.** The target is `exp (-U)` with the score `s`, whose derivatives of order one and higher are bounded and which points
inward at large distances. All derivatives of `Q` and of its right inverse `R` are bounded, so `G = Q Qᵀ` is uniformly positive. -/
structure Data (U : E → ℝ) (s : E → E) (Q : E → F →L[ℝ] E) (R : E → E →L[ℝ] F) (S : ℕ → ℝ) (α ζ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ U
  grad : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫
  force : Force s S
  α0 : 0 < α
  inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ
  bQ : BD Q
  bR : BD R
  inv : ∀ x a, Q x (R x a) = a

variable [MeasurableSpace F] [BorelSpace F]

/-- The expectation of `f` after one step from `z`. -/
noncomputable def Op (s : E → E) (Q : E → F →L[ℝ] E) (h : ℝ) (f : E × E → ℝ) (z : E × E) : ℝ :=
  ∫ ζ, f (stQ s Q h z ζ) ∂stdGaussian F

/-- **An energy of the chain.** It is comparable with `|z|²`, and its exponential moments decrease in every step of size at most `h₀`. -/
structure Energy (s : E → E) (Q : E → F →L[ℝ] E) (V : E × E → ℝ) (κ K c θ₀ h₀ : ℝ) : Prop where
  κ0 : 0 < κ
  K0 : 0 ≤ K
  c0 : 0 < c
  θ0 : 0 < θ₀
  h0 : 0 < h₀
  h1 : h₀ ≤ 1
  κh : κ * h₀ ≤ 1
  cont : Continuous V
  nonneg : ∀ z, 0 ≤ V z
  low : ∀ z, ‖z‖ ^ 2 ≤ c * (1 + V z)
  high : ∀ z, V z ≤ c * (1 + ‖z‖ ^ 2)
  step : ∀ θ, 0 ≤ θ → θ ≤ θ₀ → ∀ h, 0 < h → h ≤ h₀ → ∀ z,
    ∫⁻ ζ, ENNReal.ofReal (exp (θ * V (stQ s Q h z ζ))) ∂stdGaussian F ≤ ENNReal.ofReal (exp (θ * ((1 - κ * h) * V z + K * h)))

/-- **Smoothing.** After `k` units of time the derivatives up to order `k` are bounded by the size of the function, up to a small multiple of
the size of its derivatives. The constants do not depend on the step `1 / n`. -/
def Merge (s : E → E) (Q : E → F →L[ℝ] E) (V : E × E → ℝ) : Prop :=
  ∀ k : ℕ, ∃ θ₁, 0 < θ₁ ∧ ∀ θ, 0 < θ → θ ≤ θ₁ → ∃ C, 0 ≤ C ∧ ∃ n₁ : ℕ, 0 < n₁ ∧ ∀ n ≥ n₁, ∀ g, SC V g → ∀ A₀ A : ℝ,
    (∀ z, |g z| ≤ A₀ * exp (θ * V z)) → (∀ z, dn k g z ≤ A * exp (θ * V z)) →
    ∀ z, dn k ((Op s Q (1 / n))^[k * n] g) z ≤ C * (A₀ + A / √n) * exp (θ * V z)

/-- **Bounded times.** Up to the time `N` the derivatives up to order `k` grow at most by a factor that does not depend on the step `1 / n`. -/
def Keep (s : E → E) (Q : E → F →L[ℝ] E) (V : E × E → ℝ) : Prop :=
  ∀ k : ℕ, ∃ θ₁, 0 < θ₁ ∧ ∀ θ, 0 < θ → θ ≤ θ₁ → ∀ N : ℕ, ∃ C, 0 ≤ C ∧ ∃ n₁ : ℕ, 0 < n₁ ∧ ∀ n ≥ n₁, ∀ m ≤ N * n, ∀ g, SC V g → ∀ A : ℝ,
    (∀ z, dn k g z ≤ A * exp (θ * V z)) →
    SC V ((Op s Q (1 / n))^[m] g) ∧ ∀ z, dn k ((Op s Q (1 / n))^[m] g) z ≤ C * A * exp (θ * V z)

/-- **The Poisson equation** for the friction matrix `G`: for every smooth `g` whose derivatives grow more slowly than every `exp (θ |z|²)`, the
equation `genM s G φ = g - ∫ g` has a solution of the same kind. -/
def Solv [MeasurableSpace E] [BorelSpace E] (s : E → E) (G : E → E →L[ℝ] E) (pr : Measure E) : Prop :=
  ∀ g, Test (fun z : E × E => ‖z‖ ^ 2) {0} g → ∃ φ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧
    ∀ z, genM s G φ z = g z - ∫ y, g y ∂pr.prod (stdGaussian E)

theorem fr_apply (Q : E → F →L[ℝ] E) (x a b : E) :
    ⟪fr Q x a, b⟫ = ⟪ContinuousLinearMap.adjoint (Q x) a, ContinuousLinearMap.adjoint (Q x) b⟫ := by
  simp only [fr, ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_right]

/-- The friction matrix is symmetric. -/
theorem fr_symm (Q : E → F →L[ℝ] E) (x a b : E) : ⟪a, fr Q x b⟫ = ⟪b, fr Q x a⟫ := by
  rw [real_inner_comm, fr_apply, real_inner_comm (fr Q x a) b, fr_apply, real_inner_comm]

/-- **The friction matrix is uniformly positive.** -/
theorem fr_pos {U : E → ℝ} {s : E → E} {Q : E → F →L[ℝ] E} {R : E → E →L[ℝ] F} {S : ℕ → ℝ} {α ζ : ℝ}
    (D : Data U s Q R S α ζ) : ∃ g₀, 0 < g₀ ∧ ∀ x a, g₀ * ‖a‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint (Q x) a‖ ^ 2 := by
  obtain ⟨-, hC⟩ := D.bR
  obtain ⟨C, hC⟩ := hC 0
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨((C + 1) ^ 2)⁻¹, by positivity, fun x a => ?_⟩
  have hR : ‖R x‖ ≤ C := by simpa using hC x
  have key : ‖a‖ ^ 2 ≤ ‖ContinuousLinearMap.adjoint (Q x) a‖ * ((C + 1) * ‖a‖) := by
    calc ‖a‖ ^ 2 = ⟪a, Q x (R x a)⟫ := by rw [D.inv, real_inner_self_eq_norm_sq]
      _ = ⟪ContinuousLinearMap.adjoint (Q x) a, R x a⟫ := (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
      _ ≤ ‖ContinuousLinearMap.adjoint (Q x) a‖ * ‖R x a‖ := real_inner_le_norm _ _
      _ ≤ _ := by
        gcongr
        exact ((R x).le_opNorm a).trans (by gcongr; linarith)
  rcases (norm_nonneg a).eq_or_lt with h | h
  · rw [← h, zero_pow two_ne_zero, mul_zero]; exact sq_nonneg _
  have : ‖a‖ ≤ (C + 1) * ‖ContinuousLinearMap.adjoint (Q x) a‖ := by
    refine le_of_mul_le_mul_right ?_ h
    nlinarith [key]
  rw [inv_mul_le_iff₀ (by positivity), ← mul_pow]
  gcongr

end RTS.FricDefs
