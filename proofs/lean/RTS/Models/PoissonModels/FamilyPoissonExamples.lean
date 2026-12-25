import RTS.Models.PoissonModels.FamilyPoisson
import RTS.Models.PoissonModels.FamilyBoundedForces

/-!
# The theorems of `MdlDec` for single potentials (example)

`decay_space`, `poisson_space`: a smooth potential whose score has bounded derivatives and points inward. By `MdlDrvMem.member_space` the
chain with this score is a member of a family, so the hypotheses of the theorems can hold.
`decay_gauss`: for the standard normal distribution the means of all bounded functions converge geometrically in the time `m / n`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlDecEx

open KineticChain ChainBounds Schedules MdlDefs ChainPoisson ChainGenerator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {S : ℕ → ℝ} {γ : ℝ}

/-- **Geometric decay for one potential**, with an energy `V` that grows at most like `‖z‖²`. The rate does not depend on the number `n` of
steps per unit time. -/
theorem decay_space (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) {α ζ : ℝ} (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) : ∃ (V : E × E → ℝ) (b θ C ρ : ℝ) (n₁ : ℕ), (∀ z, V z ≤ b * (1 + ‖z‖ ^ 2)) ∧ 0 < θ ∧ 0 < ρ ∧
      ρ < 1 ∧ ∀ n ≥ n₁, ∀ (A : ℝ) (g : E × E → ℝ), Gr V θ A g → ∀ m z,
        |Ex s γ n g m z - avg s γ n g| ≤ C * A * ρ ^ (m / n) * exp (θ * V z) := by
  obtain ⟨c, V, b, hc, h, -, hb⟩ := MdlDrvMem.member_space hγ hU gr hs α0 inw
  obtain ⟨C, ρ, -, ρ0, ρ1, H⟩ := MdlDec.decay (E := E) c hc γ hγ c.θ₀ hc.θ0 le_rfl
  obtain ⟨n₁, H⟩ := H s V h
  exact ⟨V, b, c.θ₀, C, ρ, n₁, hb, hc.θ0, ρ0, ρ1, H⟩

/-- **The Poisson equation for one potential**, from the limit theorem with a constant sequence of members. -/
theorem poisson_space (hγ : 0 < γ) (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) {α ζ : ℝ}
    (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) : ∃ (V : E × E → ℝ) (b : ℝ), (∀ z, V z ≤ b * (1 + ‖z‖ ^ 2)) ∧
      ∀ G : ℕ → ℝ → ℝ, ∃ Φ : ℕ → ℝ → ℝ, ∀ g : E × E → ℝ, Rated V G g → ∃ (φ : E × E → ℝ) (a : ℝ), Rated V Φ φ ∧
        ∀ z, gen s γ φ z = g z - a := by
  obtain ⟨c, V, b, hc, h, -, hb⟩ := MdlDrvMem.member_space hγ hU gr hs α0 inw
  refine ⟨V, b, hb, fun G => ?_⟩
  obtain ⟨Φ, H⟩ := MdlDec.poisson (E := E) c hc γ hγ G
  exact ⟨Φ, fun g hg => H (fun _ => s) (fun _ => V) (fun _ => g) s V g (fun _ => h) (fun _ => hg) (fun _ => ⟨0, fun _ _ _ _ => rfl⟩)
    (fun _ => ⟨0, fun _ _ _ _ => rfl⟩) (fun _ => ⟨0, fun _ _ _ _ => rfl⟩) hs.smooth hg.1⟩

/-- **The standard normal distribution.** The mean of a bounded function after `m` steps of size `1/n` converges geometrically in the time
`m / n`, with a rate that is the same for all large `n`. -/
theorem decay_gauss (hγ : 0 < γ) {ε : ℝ} (hε : 0 < ε) : ∃ (C ρ : ℝ) (n₁ : ℕ), 0 < ρ ∧ ρ < 1 ∧ ∀ n ≥ n₁, ∀ g : E × E → ℝ, Measurable g →
    (∀ z, |g z| ≤ 1) → ∀ m z, |Ex (fun x : E => -x) γ n g m z - avg (fun x : E => -x) γ n g| ≤ C * ρ ^ (m / n) * exp (ε * ‖z‖ ^ 2) := by
  obtain ⟨c, V, b, hc, h, b0, hb⟩ := MdlDrvMem.member_gauss E hγ
  obtain ⟨θ, θ0, θ1, hθ⟩ := MdlDrvMem.small hc b0 hε hb
  obtain ⟨C, ρ, C0, ρ0, ρ1, H⟩ := MdlDec.decay (E := E) c hc γ hγ (2 * θ) (by linarith) (by linarith)
  obtain ⟨n₁, H⟩ := H _ V h
  refine ⟨C * exp ε, ρ, n₁, ρ0, ρ1, fun n hn g mg hg m z => ?_⟩
  have gr : Gr V (2 * θ) 1 g := ⟨mg, fun z => (hg z).trans (by
    rw [one_mul]; exact one_le_exp (mul_nonneg (by linarith) (h.nonneg z)))⟩
  calc _ ≤ C * 1 * ρ ^ (m / n) * exp (2 * θ * V z) := H n hn 1 g gr m z
    _ ≤ C * 1 * ρ ^ (m / n) * (exp ε * exp (ε * ‖z‖ ^ 2)) := mul_le_mul_of_nonneg_left (hθ z) (by positivity)
    _ = _ := by ring

end RTS.MdlDecEx
