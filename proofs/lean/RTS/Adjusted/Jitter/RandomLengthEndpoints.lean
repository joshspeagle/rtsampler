import RTS.Dynamics.LinearLangevin.LangevinFullRefresh
import RTS.Adjusted.Jitter.JitterAutocorrelation

/-!
# Endpoints under random trajectory lengths (paper: `thm:records`)

`N(0, 1)` is stationary for the endpoint chain for every law of the trajectory length, so the lag-`k` autocorrelations of `x` and
`x²` are the powers of the two coefficients in `Langevin.records`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

set_option linter.unusedSectionVars false

namespace RTS.RecordsLaw

open Langevin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

/-- `N(0, 1)` is stationary for the endpoint chain. -/
theorem invariant {γ c : ℝ} (hγ : 0 ≤ γ) (hc : c ^ 2 = 2 * γ) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) (Λ : Measure ℝ) [IsProbabilityMeasure Λ]
    (hΛ : ∀ᵐ θ ∂Λ, 0 ≤ θ) {f : ℝ → ℝ} (hf : Measurable f) {K : ℝ} (hK : ∀ x, |f x| ≤ K) :
    ∫ x, transfer P Z Λ f x ∂gaussianReal 0 1 = ∫ x, f x ∂gaussianReal 0 1 := by
  let a : ℝ → ℝ := fun θ => C γ (max θ 0)
  have ha : ∀ θ, a θ ^ 2 ≤ 1 := fun θ => C_sq_le hγ (le_max_right _ _)
  have ca : Continuous a := (continuous_C γ).comp (continuous_id.max continuous_const)
  have e1 : ∀ x, transfer P Z Λ f x = ∫ θ, ∫ ξ, f (a θ * x + √(1 - a θ ^ 2) * ξ) ∂gaussianReal 0 1 ∂Λ := fun x => by
    refine integral_congr_ae ?_
    filter_upwards [hΛ] with θ hθ
    rw [endpoint_from hγ hc hB hZ hθ x hf]
    simp only [a, max_eq_left hθ]
  simp only [e1]
  have m3 : Measurable fun p : (ℝ × ℝ) × ℝ => f (a p.1.2 * p.1.1 + √(1 - a p.1.2 ^ 2) * p.2) := hf.comp (by fun_prop)
  have i2 : Integrable (Function.uncurry fun x θ => ∫ ξ, f (a θ * x + √(1 - a θ ^ 2) * ξ) ∂gaussianReal 0 1) ((gaussianReal 0 1).prod Λ) := by
    refine (integrable_const K).mono' (m3.stronglyMeasurable.integral_prod_right (ν := gaussianReal 0 1)).aestronglyMeasurable (.of_forall fun p => ?_)
    refine (norm_integral_le_integral_norm _).trans ?_
    calc _ ≤ ∫ _ : ℝ, K ∂gaussianReal 0 1 := by
          refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _) (.of_forall fun ξ => hK _)
      _ = K := by simp
  rw [integral_integral_swap i2]
  have e2 : ∀ θ, ∫ x, ∫ ξ, f (a θ * x + √(1 - a θ ^ 2) * ξ) ∂gaussianReal 0 1 ∂gaussianReal 0 1 = ∫ x, f x ∂gaussianReal 0 1 := fun θ => by
    have hm := mix_law (ha θ)
    have r1 : ∫ x, f x ∂gaussianReal 0 1 =
        ∫ q : ℝ × ℝ, f (a θ * q.1 + √(1 - a θ ^ 2) * q.2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
      conv_lhs => rw [← hm.map_eq]
      rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
    rw [r1, integral_prod]
    exact (integrable_const (μ := (gaussianReal 0 1).prod (gaussianReal 0 1)) K).mono' (m3.comp (by fun_prop : Measurable fun p : ℝ × ℝ => ((p.1, θ), p.2))).aestronglyMeasurable
      (.of_forall fun p => hK _)
  simp only [e2]
  simp

/-- **Lag-`k` autocorrelations of the endpoints** of `x` and `x²` under the stationary law. -/
theorem autocorrelation {γ c : ℝ} (hγ : 0 ≤ γ) (hc : c ^ 2 = 2 * γ) (hB : IsBrownianReal B P)
    {Z : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ} (hZ : IsSolution γ c B P Z) (Λ : Measure ℝ) [IsProbabilityMeasure Λ]
    (hΛ : ∀ᵐ θ ∂Λ, 0 ≤ θ) (k : ℕ) :
    (∫ x, x * ((transfer P Z Λ)^[k] fun x => x) x ∂gaussianReal 0 1) / ∫ x, x ^ 2 ∂gaussianReal 0 1 = (∫ θ, C γ θ ∂Λ) ^ k ∧
      (∫ x, (x ^ 2 - 1) * ((transfer P Z Λ)^[k] fun x => x ^ 2 - 1) x ∂gaussianReal 0 1) / ∫ x, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 =
        (∫ θ, C γ θ ^ 2 ∂Λ) ^ k := by
  obtain ⟨-, -, h⟩ := records hγ hc hB hZ Λ hΛ
  obtain ⟨h1, h2⟩ := h k (gaussianReal 0 1)
  have j := (JitterLaw.autocorrelation (Λ := Measure.dirac 0) (w := 0) 0)
  simp only [Function.iterate_zero, id, pow_zero] at j
  have n1 : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 ≠ 0 := fun h0 => by have := j.1; rw [h0, div_zero] at this; exact zero_ne_one this
  have n2 : ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 ≠ 0 := fun h0 => by have := j.2; rw [h0, div_zero] at this; exact zero_ne_one this
  exact ⟨by rw [h1, mul_div_assoc, div_self n1, mul_one], by rw [h2, mul_div_assoc, div_self n2, mul_one]⟩

end RTS.RecordsLaw
