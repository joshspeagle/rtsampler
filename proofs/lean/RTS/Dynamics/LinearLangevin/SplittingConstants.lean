import Mathlib

/-!
# Langevin-limit autocorrelation time and full-refresh autoregression
(paper: `prop:ceiling`, `thm:records`)
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory

namespace RTS.Schemes

/-! ### Autocorrelation time in the Langevin limit -/

/-- `prop:ceiling`: if `x' = v`, `v' = -x - γ v` from `(1, 0)` and the solution decays, then
`∫₀^∞ x = γ`, so the autocorrelation time `2 ∫ x` is `2 γ`. -/
theorem integral_autocorrelation {γ : ℝ} {x v : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (v t) t)
    (hv : ∀ t, HasDerivAt v (-x t - γ * v t) t) (x0 : x 0 = 1) (v0 : v 0 = 0)
    (hxl : Tendsto x atTop (𝓝 0)) (hvl : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun T => 2 * ∫ t in (0 : ℝ)..T, x t) atTop (𝓝 (2 * γ)) := by
  have hc : Continuous x := continuous_iff_continuousAt.mpr fun t => (hx t).continuousAt
  have e : ∀ T, ∫ t in (0 : ℝ)..T, x t = γ - v T - γ * x T := fun T => by
    have hd : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun t => -v t - γ * x t) (x t) t := fun t _ => by
      convert (hv t).neg.sub ((hx t).const_mul γ) using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _), x0, v0]
    ring
  simp_rw [e]
  have := (((tendsto_const_nhds (x := γ)).sub hvl).sub (hxl.const_mul γ)).const_mul 2
  simpa using this

/-! ### Full-refresh autoregression -/

/-- Conditional expectation of `f` at the next endpoint: the trajectory length has law `Λ`, and
given it the endpoint is `a x + √(1 - a²) ξ` with `a = C(ϑ)`. -/
noncomputable def T {Θ : Type*} [MeasurableSpace Θ] (Λ : Measure Θ) (a : Θ → ℝ) (f : ℝ → ℝ)
    (x : ℝ) : ℝ :=
  ∫ θ, ∫ ξ, f (a θ * x + √(1 - a θ ^ 2) * ξ) ∂gaussianReal 0 1 ∂Λ

variable {Θ : Type*} [MeasurableSpace Θ] {Λ : Measure Θ} {a : Θ → ℝ}

theorem gaussian_moments : Integrable (fun ξ : ℝ => ξ) (gaussianReal 0 1) ∧
    Integrable (fun ξ : ℝ => ξ ^ 2) (gaussianReal 0 1) ∧ ∫ ξ, ξ ∂gaussianReal 0 1 = 0 ∧
      ∫ ξ, ξ ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h2 : MemLp (fun ξ : ℝ => ξ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
  have h0 : ∫ ξ, ξ ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  refine ⟨h2.integrable one_le_two, h2.integrable_sq, h0, ?_⟩
  have h3 : Var[fun ξ : ℝ => ξ; gaussianReal 0 1] = 1 := by simp
  rw [variance_eq_integral (X := fun ξ : ℝ => ξ) measurable_id.aemeasurable, h0] at h3
  simpa using h3

/-- `thm:records` for `x₁`. -/
theorem T_id : T Λ a (fun x => x) = fun x => (∫ θ, a θ ∂Λ) * x := by
  obtain ⟨i1, -, m1, -⟩ := gaussian_moments
  funext x
  have : ∀ θ, ∫ ξ, (a θ * x + √(1 - a θ ^ 2) * ξ) ∂gaussianReal 0 1 = a θ * x := fun θ => by
    rw [integral_add (f := fun _ => a θ * x) (g := fun ξ => √(1 - a θ ^ 2) * ξ)
      (integrable_const _) (i1.const_mul _), integral_const_mul (√(1 - a θ ^ 2)), m1]
    simp
  simp only [T, this, integral_mul_const]

/-- `thm:records` for `x₁²`, centered at its stationary mean. -/
theorem T_sq (ha : ∀ θ, a θ ^ 2 ≤ 1) :
    T Λ a (fun x => x ^ 2 - 1) = fun x => (∫ θ, a θ ^ 2 ∂Λ) * (x ^ 2 - 1) := by
  obtain ⟨i1, i2, m1, m2⟩ := gaussian_moments
  funext x
  have : ∀ θ, ∫ ξ, ((a θ * x + √(1 - a θ ^ 2) * ξ) ^ 2 - 1) ∂gaussianReal 0 1 =
      a θ ^ 2 * (x ^ 2 - 1) := fun θ => by
    have e : ∀ ξ : ℝ, (a θ * x + √(1 - a θ ^ 2) * ξ) ^ 2 - 1 =
        (a θ ^ 2 * x ^ 2 - 1) + (2 * a θ * x * √(1 - a θ ^ 2) * ξ + (1 - a θ ^ 2) * ξ ^ 2) :=
      fun ξ => by
        have := Real.sq_sqrt (sub_nonneg.mpr (ha θ))
        linear_combination ξ ^ 2 * this
    simp_rw [e]
    rw [integral_add (f := fun _ => a θ ^ 2 * x ^ 2 - 1)
        (g := fun ξ => 2 * a θ * x * √(1 - a θ ^ 2) * ξ + (1 - a θ ^ 2) * ξ ^ 2)
        (integrable_const _) ((i1.const_mul _).add (i2.const_mul _)),
      integral_add (f := fun ξ => 2 * a θ * x * √(1 - a θ ^ 2) * ξ)
        (g := fun ξ => (1 - a θ ^ 2) * ξ ^ 2) (i1.const_mul _) (i2.const_mul _),
      integral_const_mul, integral_const_mul, m1, m2, integral_const]
    simp; ring
  simp only [T, this, integral_mul_const]

end RTS.Schemes
