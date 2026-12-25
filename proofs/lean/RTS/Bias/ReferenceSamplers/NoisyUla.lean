import RTS.Basics.Gaussian.ReferenceSamplerLaws

/-!
# Noisy ULA as a chain with two noise terms (paper: `thm:ula`)

`x' = x + (h²/2) ŝ(x) + h ξ` with `ŝ(x) = s(x) + σ ζ` and independent standard normal `ζ`, `ξ`. On `N(0, I)` the only stationary law
is `N(0, (4 + σ² h²)/(4 - h²) I)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace RTS.UlaNoise

open Reference

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- One noisy ULA step from the law `μ`, with score `s`. -/
noncomputable def step (h σ : ℝ) (s : E → E) (μ : Measure E) : Measure E :=
  (μ.prod ((stdGaussian E).prod (stdGaussian E))).map fun p => p.1 + (h ^ 2 / 2) • (s p.1 + σ • p.2.1) + h • p.2.2

/-- One exact-score ULA step with step size `ε`, from the law `μ`. -/
noncomputable def exact (ε : ℝ) (s : E → E) (μ : Measure E) : Measure E :=
  (μ.prod (stdGaussian E)).map fun p => p.1 + ε • s p.1 + √(2 * ε) • p.2

/-- **Tempering of the chain**: noisy ULA for the score `s` is exact ULA for the score `s / θ` with step `θ h²/2`. -/
theorem step_eq_exact (h σ : ℝ) {θ : ℝ} (hθ : θ = 1 + σ ^ 2 * h ^ 2 / 4) {s : E → E} (hs : Measurable s) (μ : Measure E) [IsProbabilityMeasure μ] :
    step h σ s μ = exact (θ * h ^ 2 / 2) (fun x => θ⁻¹ • s x) μ := by
  have m1 : Measurable fun p : E × (E × E) => p.1 + (h ^ 2 / 2) • (s p.1 + σ • p.2.1) + h • p.2.2 := by fun_prop
  have m2 : Measurable fun p : E × E => p.1 + (θ * h ^ 2 / 2) • θ⁻¹ • s p.1 + √(2 * (θ * h ^ 2 / 2)) • p.2 := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [step, exact, lintegral_map hf m1, lintegral_map hf m2, lintegral_prod (fun p : E × (E × E) =>
    f (p.1 + (h ^ 2 / 2) • (s p.1 + σ • p.2.1) + h • p.2.2)) (hf.comp m1).aemeasurable, lintegral_prod (fun p : E × E =>
    f (p.1 + (θ * h ^ 2 / 2) • θ⁻¹ • s p.1 + √(2 * (θ * h ^ 2 / 2)) • p.2)) (hf.comp m2).aemeasurable]
  refine lintegral_congr fun x => ?_
  have h1 := congrArg (fun ν : Measure E => ∫⁻ y, f y ∂ν) (ula_tempering (E := E) h σ hθ x (s x))
  rw [lintegral_map hf (by fun_prop), lintegral_map hf (by fun_prop)] at h1
  rw [show 2 * (θ * h ^ 2 / 2) = θ * h ^ 2 by ring]
  exact h1

/-- On `N(0, I)` the step is the linear chain of the proof. -/
theorem step_gaussian (h σ : ℝ) (μ : Measure E) [IsProbabilityMeasure μ] :
    step h σ (fun x => -x) μ = arStep (1 - h ^ 2 / 2) √((1 + σ ^ 2 * h ^ 2 / 4) * h ^ 2) μ := by
  have hθ : (1 + σ ^ 2 * h ^ 2 / 4 : ℝ) ≠ 0 := by positivity
  rw [step_eq_exact h σ rfl measurable_neg μ, exact, arStep]
  congr 1
  funext p
  rw [show 2 * ((1 + σ ^ 2 * h ^ 2 / 4) * h ^ 2 / 2) = (1 + σ ^ 2 * h ^ 2 / 4) * h ^ 2 by ring, smul_smul, smul_neg, sub_smul, one_smul,
    show (1 + σ ^ 2 * h ^ 2 / 4) * h ^ 2 / 2 * (1 + σ ^ 2 * h ^ 2 / 4)⁻¹ = h ^ 2 / 2 by field_simp, ← sub_eq_add_neg]

/-- **The stationary law of noisy ULA on `N(0, I)`.** -/
theorem stationary_iff {h : ℝ} (h0 : 0 < h) (h2 : h < 2) (σ : ℝ) (μ : Measure E) [IsProbabilityMeasure μ] :
    step h σ (fun x => -x) μ = μ ↔ μ = gauss E √((4 + σ ^ 2 * h ^ 2) / (4 - h ^ 2)) := by
  rw [step_gaussian]; exact ula_stationary_iff h0 h2 σ μ

/-- The noise bias `σ² h² / (4 - h²)` is `σ² h² / 4` up to `σ² h⁴ / (4 (4 - h²))`. -/
theorem noise_bias {h : ℝ} (h2 : h ^ 2 < 4) (σ : ℝ) :
    (4 + σ ^ 2 * h ^ 2) / (4 - h ^ 2) - (4 + 0 ^ 2 * h ^ 2) / (4 - h ^ 2) = σ ^ 2 * h ^ 2 / 4 + σ ^ 2 * h ^ 4 / (4 * (4 - h ^ 2)) := by
  have : 4 - h ^ 2 ≠ 0 := by linarith
  field_simp; ring

end RTS.UlaNoise
