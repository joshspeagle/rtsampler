import Mathlib

/-!
# Splitting constants, Langevin-limit cost and full-refresh autoregression
(paper: `res:schemes`, `prop:ceiling`, `thm:records`)
-/

open Finset Filter Topology MeasureTheory ProbabilityTheory

namespace RTS.Schemes

/-- The two forms of `κ` in `res:schemes`. -/
theorem kappa_forms {ι : Type*} (s : Finset ι) (n l Δ : ι → ℝ) :
    12 * ∑ e ∈ s, n e ^ 2 * (l e / 3 - Δ e / 2) =
      ∑ e ∈ s, n e ^ 2 * l e - 6 * ∑ e ∈ s, n e ^ 2 * (Δ e - l e / 2) := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ => by ring

/-- Drift time minus kick time on entering evaluation `e`, for drifts `d 0, …, d K` that alternate
with kicks `l 0, …, l (K - 1)`. -/
def lead (d l : ℕ → ℝ) (e : ℕ) : ℝ := ∑ j ∈ range (e + 1), d j - ∑ j ∈ range e, l j

/-- In a palindromic step, `Δ_e - λ_e / 2` changes sign under `e ↦ K - 1 - e`. -/
theorem lead_mirror {K : ℕ} {d l : ℕ → ℝ} (hd : ∀ j ≤ K, d (K - j) = d j)
    (hl : ∀ j < K, l (K - 1 - j) = l j) (ht : ∑ j ∈ range (K + 1), d j = ∑ j ∈ range K, l j)
    {e : ℕ} (he : e < K) :
    lead d l (K - 1 - e) - l (K - 1 - e) / 2 = -(lead d l e - l e / 2) := by
  have h1 : ∑ j ∈ range (K - 1 - e + 1), d j =
      ∑ j ∈ range (K + 1), d j - ∑ j ∈ range (e + 1), d j := by
    have a : ∑ j ∈ range (K - 1 - e + 1), d j = ∑ j ∈ Ico (e + 1) (K + 1), d j := by
      rw [sum_Ico_eq_sum_range, ← sum_range_reflect]
      refine sum_congr (by congr 1; omega) fun j hj => ?_
      have := mem_range.mp hj
      rw [← hd (e + 1 + j) (by omega)]; congr 1; omega
    rw [a, sum_Ico_eq_sub _ (by omega)]
  have h2 : ∑ j ∈ range (K - 1 - e), l j = ∑ j ∈ range K, l j - ∑ j ∈ range (e + 1), l j := by
    have a : ∑ j ∈ range (K - 1 - e), l j = ∑ j ∈ Ico (e + 1) K, l j := by
      rw [sum_Ico_eq_sum_range, ← sum_range_reflect]
      refine sum_congr (by congr 1; omega) fun j hj => ?_
      have := mem_range.mp hj
      rw [← hl (e + 1 + j) (by omega)]; congr 1; omega
    rw [a, sum_Ico_eq_sub _ (by omega)]
  rw [lead, lead, h1, h2, hl e he, ht, sum_range_succ l e]; ring

/-- `res:schemes`: a palindromic step has `κ = ∑ n_e² λ_e`. -/
theorem kappa_palindromic {K : ℕ} {d l n : ℕ → ℝ} (hd : ∀ j ≤ K, d (K - j) = d j)
    (hl : ∀ j < K, l (K - 1 - j) = l j) (hn : ∀ j < K, n (K - 1 - j) = n j)
    (ht : ∑ j ∈ range (K + 1), d j = ∑ j ∈ range K, l j) :
    12 * ∑ e ∈ range K, n e ^ 2 * (l e / 3 - lead d l e / 2) = ∑ e ∈ range K, n e ^ 2 * l e := by
  have h0 : ∑ e ∈ range K, n e ^ 2 * (lead d l e - l e / 2) = 0 := by
    have h := sum_range_reflect (fun e => n e ^ 2 * (lead d l e - l e / 2)) K
    have h' : ∑ e ∈ range K, n (K - 1 - e) ^ 2 * (lead d l (K - 1 - e) - l (K - 1 - e) / 2) =
        -∑ e ∈ range K, n e ^ 2 * (lead d l e - l e / 2) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun e he => ?_
      have he := mem_range.mp he
      rw [lead_mirror hd hl ht he, hn e he]; ring
    linarith
  rw [kappa_forms, h0]; ring

/-! ### Cost in the Langevin limit -/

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

/-- `prop:ceiling`: the cost `σ₁² τ / (2 γₙ)` with `τ = 2 γ`. -/
theorem langevin_cost {σ2 γ γn : ℝ} (h : γn ≠ 0) :
    σ2 * (2 * γ) / (2 * γn) = γ / γn * σ2 ∧ (γ = γn → σ2 * (2 * γ) / (2 * γn) = σ2) :=
  ⟨by field_simp, fun e => by rw [e]; field_simp⟩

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

theorem T_const_mul (r : ℝ) (f : ℝ → ℝ) : T Λ a (fun x => r * f x) = fun x => r * T Λ a f x := by
  funext x; simp only [T, integral_const_mul]

/-- An eigenfunction has geometric autocovariances `E[f(X₀) f(X_k)] = rᵏ E f²`. -/
theorem geometric {f : ℝ → ℝ} {r : ℝ} (h : T Λ a f = fun x => r * f x) (k : ℕ) (μ : Measure ℝ) :
    ∫ x, f x * ((T Λ a)^[k] f) x ∂μ = r ^ k * ∫ x, f x ^ 2 ∂μ := by
  have hk : (T Λ a)^[k] f = fun x => r ^ k * f x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, T_const_mul, h]
      funext x; ring
  rw [hk, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => by ring)

/-- `thm:records`: both autoregressions. -/
theorem records (ha : ∀ θ, a θ ^ 2 ≤ 1) (k : ℕ) (μ : Measure ℝ) :
    ∫ x, x * ((T Λ a)^[k] fun x => x) x ∂μ = (∫ θ, a θ ∂Λ) ^ k * ∫ x, x ^ 2 ∂μ ∧
      ∫ x, (x ^ 2 - 1) * ((T Λ a)^[k] fun x => x ^ 2 - 1) x ∂μ =
        (∫ θ, a θ ^ 2 ∂Λ) ^ k * ∫ x, (x ^ 2 - 1) ^ 2 ∂μ :=
  ⟨geometric T_id k μ, geometric (T_sq ha) k μ⟩

end RTS.Schemes
