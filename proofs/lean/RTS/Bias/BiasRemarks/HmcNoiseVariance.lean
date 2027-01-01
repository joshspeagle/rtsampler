import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The variance that noise adds in HMC with quarter turns (paper: text before `eq:f-line-hmc`, Online Supplement)

On `N(0, I)` a coordinate follows `x' = v`, `v' = -x`, and the errors of the scores add variance to the velocity at the rate `q = κ_γ σ² h` per unit of
time. Let `a`, `c` and `d` be the variance of `x`, the covariance and the variance of `v` that the noise has added. They solve `a' = 2c`, `c' = d - a`, `d' = -2c + q`. A
trajectory starts with a new velocity, which carries no added variance, so `a = b` and `c = d = 0` at its start (`Added`).

* `solution`, `unique`: this initial value problem has exactly one solution.
* `variance`: `a(t) = b cos² t + q ∫₀ᵗ sin² r dr`.
* `quarter_turn`: after a quarter turn the added variance is `π q/4` for every start `b`. So `b = π q/4` is the only stationary value.
* `mean_variance`: at this value the mean over the quarter turn is `q (π/4 - 1/(2π)) = (1 - 2/π²) b`, which is between `0.797 b` and `0.798 b`.
* `line_hmc`: the mean of `L = |x|²/2` in `D` coordinates moves by one at `σ² = 2/(κ_γ (π/4 - 1/(2π)) D h)`.

The value `κ_γ = 7/8` for steps whose version is drawn by a fair coin is `ShelConst.mean_kgam`. The equations describe the limit of small steps.
For the chain of steps with one version, where `κ_γ = 1`, `HmcSmallStep.small_step` proves that the noise adds `π q/4` up to terms of the order `σ² h³` to the
exact stationary variance.
-/

open Real intervalIntegral

namespace RTS.HmcNoiseVariance

/-- **The second moments that the noise adds along a trajectory**: `a` for the position, `c` for the covariance and `d` for the velocity. The noise
has the rate `q`, and the added variance of the position at the start is `b`. -/
structure Added (q b : ℝ) (a c d : ℝ → ℝ) : Prop where
  pos : ∀ t, HasDerivAt a (2 * c t) t
  cov : ∀ t, HasDerivAt c (d t - a t) t
  vel : ∀ t, HasDerivAt d (-(2 * c t) + q) t
  start : a 0 = b ∧ c 0 = 0 ∧ d 0 = 0

variable {q b : ℝ} {a c d : ℝ → ℝ}

/-- The solution in closed form. -/
theorem solution (q b : ℝ) : Added q b (fun t => b * cos t ^ 2 + q * ((t - sin t * cos t) / 2)) (fun t => -(b * (sin t * cos t)) + q * (sin t ^ 2 / 2))
    (fun t => b * sin t ^ 2 + q * ((t + sin t * cos t) / 2)) where
  pos t := by
    refine ((((hasDerivAt_cos t).pow 2).const_mul b).add ((((hasDerivAt_id t).sub ((hasDerivAt_sin t).mul (hasDerivAt_cos t))).div_const 2).const_mul q)).congr_deriv ?_
    push_cast; linear_combination (-q / 2) * sin_sq_add_cos_sq t
  cov t := by
    refine ((((hasDerivAt_sin t).mul (hasDerivAt_cos t)).const_mul b).neg.add ((((hasDerivAt_sin t).pow 2).div_const 2).const_mul q)).congr_deriv ?_
    push_cast; ring
  vel t := by
    refine ((((hasDerivAt_sin t).pow 2).const_mul b).add ((((hasDerivAt_id t).add ((hasDerivAt_sin t).mul (hasDerivAt_cos t))).div_const 2).const_mul q)).congr_deriv ?_
    push_cast; linear_combination (q / 2) * sin_sq_add_cos_sq t
  start := by simp

/-- Two solutions are equal, because the sum `(a - a')² + 2 (c - c')² + (d - d')²` is constant. -/
theorem unique {a' c' d' : ℝ → ℝ} (A : Added q b a c d) (A' : Added q b a' c' d') : a = a' ∧ c = c' ∧ d = d' := by
  have dd : ∀ t, HasDerivAt (fun t => (a t - a' t) ^ 2 + 2 * (c t - c' t) ^ 2 + (d t - d' t) ^ 2) 0 t := fun t => by
    refine (((((A.pos t).sub (A'.pos t)).pow 2).add ((((A.cov t).sub (A'.cov t)).pow 2).const_mul 2)).add (((A.vel t).sub (A'.vel t)).pow 2)).congr_deriv ?_
    simp only [Pi.sub_apply]; push_cast; ring
  have z : ∀ t, (a t - a' t) ^ 2 + 2 * (c t - c' t) ^ 2 + (d t - d' t) ^ 2 = 0 := fun t => by
    have k := is_const_of_deriv_eq_zero (fun s => (dd s).differentiableAt) (fun s => (dd s).deriv) t 0
    simpa [A.start, A'.start] using k
  refine ⟨funext fun t => ?_, funext fun t => ?_, funext fun t => ?_⟩ <;>
    nlinarith [z t, sq_nonneg (a t - a' t), sq_nonneg (c t - c' t), sq_nonneg (d t - d' t)]

/-- **The added variance of the position at the time `t` of a trajectory** is `b cos² t + q ∫₀ᵗ sin² r dr`. -/
theorem variance (A : Added q b a c d) (t : ℝ) : a t = b * cos t ^ 2 + q * ∫ r in (0 : ℝ)..t, sin r ^ 2 := by
  rw [(unique A (solution q b)).1, integral_sin_sq]; simp only [sin_zero, zero_mul, zero_sub, sub_zero]; ring

/-- **The stationary value.** After a quarter turn the added variance is `π q/4` for every value `b` at the start. So the start value of the next
trajectory is equal to `b` exactly for `b = π q/4`. -/
theorem quarter_turn (A : Added q b a c d) : a (π / 2) = π / 4 * q ∧ (a (π / 2) = b ↔ b = π / 4 * q) := by
  have e : a (π / 2) = π / 4 * q := by rw [(unique A (solution q b)).1]; simp; ring
  exact ⟨e, by rw [e, eq_comm]⟩

/-- **The mean of the added variance over a quarter turn in the stationary chain** is `q (π/4 - 1/(2π))`. This is `1 - 2/π²` times the value `b = π
q/4` at the ends of the trajectories, and the factor is between `0.797` and `0.798`. -/
theorem mean_variance (A : Added q b a c d) (stat : a (π / 2) = b) :
    2 / π * ∫ t in (0 : ℝ)..π / 2, a t = q * (π / 4 - 1 / (2 * π)) ∧
    2 / π * ∫ t in (0 : ℝ)..π / 2, a t = (1 - 2 / π ^ 2) * b ∧ 0.797 < 1 - 2 / π ^ 2 ∧ 1 - 2 / π ^ 2 < 0.798 := by
  have hb := (quarter_turn A).2.mp stat
  have p := pi_pos
  have I : ∫ t in (0 : ℝ)..π / 2, a t = b * (π / 4) + q * (π ^ 2 / 16 - 1 / 4) := by
    rw [(unique A (solution q b)).1]
    have h1 : ∫ t in (0 : ℝ)..π / 2, sin t * cos t = 1 / 2 := by rw [integral_sin_mul_cos₁]; simp
    have i1 : IntervalIntegrable (fun t => b * cos t ^ 2) MeasureTheory.volume 0 (π / 2) := Continuous.intervalIntegrable (by fun_prop) _ _
    have i2 : IntervalIntegrable (fun t => q * ((t - sin t * cos t) / 2)) MeasureTheory.volume 0 (π / 2) := Continuous.intervalIntegrable (by fun_prop) _ _
    have i3 : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume 0 (π / 2) := Continuous.intervalIntegrable (by fun_prop) _ _
    have i4 : IntervalIntegrable (fun t => sin t * cos t) MeasureTheory.volume 0 (π / 2) := Continuous.intervalIntegrable (by fun_prop) _ _
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, integral_div, integral_sub i3 i4, h1, integral_cos_sq, integral_id]
    simp; ring
  have l := pi_gt_d4
  have u := pi_lt_d4
  refine ⟨by rw [I, hb]; field_simp; ring, by rw [I, hb]; field_simp; ring, ?_, ?_⟩
  · have : 2 / π ^ 2 < 0.203 := by rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  · have : 0.202 < 2 / π ^ 2 := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith

/-- **The line of HMC in the figure.** With the rate `q = κ σ² h`, where `κ` is `κ_γ`, the noise raises the mean of `L = |x|²/2` over the stationary
quarter turns by `D/2` times the mean added variance. This is equal to one exactly for `σ² = 2/(κ (π/4 - 1/(2π)) D h)`. -/
theorem line_hmc {κ σ h D : ℝ} (κ0 : 0 < κ) (h0 : 0 < h) (D0 : 0 < D) (A : Added (κ * σ ^ 2 * h) b a c d) (stat : a (π / 2) = b) :
    D / 2 * (2 / π * ∫ t in (0 : ℝ)..π / 2, a t) = 1 ↔ σ ^ 2 = 2 / (κ * (π / 4 - 1 / (2 * π)) * D * h) := by
  have f0 : 0 < π / 4 - 1 / (2 * π) := by
    have := pi_gt_three
    have : 1 / (2 * π) < 1 / 6 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  rw [(mean_variance A stat).1, eq_div_iff (by positivity)]
  constructor <;> intro k <;> linarith

end RTS.HmcNoiseVariance
