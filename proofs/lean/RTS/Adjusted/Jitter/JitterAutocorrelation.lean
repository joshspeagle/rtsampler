import RTS.Adjusted.Jitter.TrajectoryJitter
import RTS.Dynamics.GaussianEnergy.HmcEnergyLimit

/-!
# Autocorrelations under random trajectory angles (paper: `prop:jitter`(ii))
-/

open Real MeasureTheory ProbabilityTheory

namespace RTS.JitterLaw

/-- One trajectory of a harmonic mode with a random angle of law `Λ`, followed by a full refresh,
acting on functions of the endpoint. -/
noncomputable def T (Λ : Measure ℝ) (w : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ ϑ, ∫ v, f (cos (w * ϑ) * x + sin (w * ϑ) * v) ∂gaussianReal 0 1 ∂Λ

variable (Λ : Measure ℝ) [IsProbabilityMeasure Λ] (w : ℝ)

/-- Correlations of `x` and of `x²` over one trajectory. -/
noncomputable def ρ₁ : ℝ := ∫ ϑ, cos (w * ϑ) ∂Λ
noncomputable def ρ₂ : ℝ := ∫ ϑ, cos (w * ϑ) ^ 2 ∂Λ

theorem inner_one (c s x : ℝ) : ∫ v, (c * x + s * v) ∂gaussianReal 0 1 = c * x := by
  have i1 : Integrable (fun v : ℝ => v) (gaussianReal 0 1) := by simpa using HMCLimit.integrable_pow 1
  rw [integral_add (integrable_const (c * x)) (i1.const_mul s), integral_const_mul s, HMCLimit.moments.1]
  simp

theorem inner_two (c s x : ℝ) :
    ∫ v, ((c * x + s * v) ^ 2 - 1) ∂gaussianReal 0 1 = c ^ 2 * x ^ 2 + s ^ 2 - 1 := by
  have i1 : Integrable (fun v : ℝ => v) (gaussianReal 0 1) := by simpa using HMCLimit.integrable_pow 1
  have i2 := HMCLimit.integrable_pow 2
  have e : ∀ v : ℝ, (c * x + s * v) ^ 2 - 1 = (c ^ 2 * x ^ 2 - 1) + (2 * c * x * s * v + s ^ 2 * v ^ 2) :=
    fun v => by ring
  simp only [e]
  have s1 := integral_add (integrable_const (μ := gaussianReal 0 1) (c ^ 2 * x ^ 2 - 1))
    ((i1.const_mul (2 * c * x * s)).add (i2.const_mul (s ^ 2)))
  simp only [Pi.add_apply] at s1
  rw [s1, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul,
    HMCLimit.moments.1, HMCLimit.moments.2.1]
  simp; ring

theorem T_one (a : ℝ) : T Λ w (fun x => a * x) = fun x => a * ρ₁ Λ w * x := by
  funext x
  have e : ∀ ϑ, ∫ v, a * (cos (w * ϑ) * x + sin (w * ϑ) * v) ∂gaussianReal 0 1 =
      cos (w * ϑ) * (a * x) := fun ϑ => by rw [integral_const_mul, inner_one]; ring
  simp only [T, e, integral_mul_const, ρ₁]
  ring

theorem integrable_cos (k : ℕ) : Integrable (fun ϑ => cos (w * ϑ) ^ k) Λ :=
  (integrable_const (1:ℝ)).mono' (by fun_prop) (.of_forall fun ϑ => by
    rw [norm_pow, norm_eq_abs]; exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _))

theorem T_two (a : ℝ) :
    T Λ w (fun x => a * (x ^ 2 - 1)) = fun x => a * ρ₂ Λ w * (x ^ 2 - 1) := by
  funext x
  have e : ∀ ϑ, ∫ v, a * ((cos (w * ϑ) * x + sin (w * ϑ) * v) ^ 2 - 1) ∂gaussianReal 0 1 =
      cos (w * ϑ) ^ 2 * (a * (x ^ 2 - 1)) := fun ϑ => by
    rw [integral_const_mul, inner_two, sin_sq]; ring
  simp only [T, e, integral_mul_const, ρ₂]
  ring

/-- `prop:jitter`(ii): the autocorrelations at lag `j` are the powers `ρ₁ʲ` and `ρ₂ʲ`. -/
theorem autocorrelation (j : ℕ) :
    (∫ x, x * ((T Λ w)^[j] fun x => x) x ∂gaussianReal 0 1) / ∫ x, x ^ 2 ∂gaussianReal 0 1 = ρ₁ Λ w ^ j ∧
    (∫ x, (x ^ 2 - 1) * ((T Λ w)^[j] fun x => x ^ 2 - 1) x ∂gaussianReal 0 1) /
      ∫ x, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = ρ₂ Λ w ^ j := by
  have h1 : ∀ j : ℕ, (T Λ w)^[j] (fun x => x) = fun x => ρ₁ Λ w ^ j * x := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, T_one, pow_succ]
  have h2 : ∀ j : ℕ, (T Λ w)^[j] (fun x => x ^ 2 - 1) = fun x => ρ₂ Λ w ^ j * (x ^ 2 - 1) := fun j => by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, T_two, pow_succ]
  have m2 := HMCLimit.moments.2.1
  have m4 : ∫ x, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
    have e : ∀ x : ℝ, (x ^ 2 - 1) ^ 2 = x ^ 4 - (2 * x ^ 2 - 1) := fun x => by ring
    simp only [e]
    have s1 := integral_sub (HMCLimit.integrable_pow 4) (((HMCLimit.integrable_pow 2).const_mul 2).sub
      (integrable_const (1:ℝ)))
    simp only [Pi.sub_apply] at s1
    rw [s1, integral_sub ((HMCLimit.integrable_pow 2).const_mul 2) (integrable_const _),
      integral_const_mul, HMCLimit.moments.2.1, HMCLimit.moments.2.2.2]
    norm_num
  constructor
  · rw [h1]
    have e : ∀ x : ℝ, x * (ρ₁ Λ w ^ j * x) = ρ₁ Λ w ^ j * x ^ 2 := fun x => by ring
    simp only [e]
    rw [integral_const_mul, m2]; simp
  · rw [h2]
    have e : ∀ x : ℝ, (x ^ 2 - 1) * (ρ₂ Λ w ^ j * (x ^ 2 - 1)) = ρ₂ Λ w ^ j * (x ^ 2 - 1) ^ 2 :=
      fun x => by ring
    simp only [e]
    rw [integral_const_mul, m4]; norm_num

/-- `ρ₂ = (1 + E cos 2wϑ) / 2`. -/
theorem ρ₂_eq : ρ₂ Λ w = (1 + ρ₁ Λ (2 * w)) / 2 := by
  have e : ∀ ϑ, cos (w * ϑ) ^ 2 = 1 / 2 + cos (2 * w * ϑ) / 2 := fun ϑ => by
    rw [cos_sq, mul_assoc]
  simp only [ρ₂, ρ₁, e]
  have i := integrable_cos Λ (2 * w) 1
  simp only [pow_one] at i
  rw [integral_add (integrable_const _) (i.div_const _), integral_const, probReal_univ, one_smul,
    integral_div]
  ring

/-- The uniform law on `[(1 - r) ϑ, (1 + r) ϑ]`. -/
noncomputable def unif (ϑ r : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (2 * r * ϑ))⁻¹ • volume.restrict (Set.Ioc ((1 - r) * ϑ) ((1 + r) * ϑ))

variable {ϑ r : ℝ}

theorem unif_prob (h : 0 < ϑ) (hr : 0 < r) : IsProbabilityMeasure (unif ϑ r) := by
  constructor
  rw [unif, Measure.smul_apply, Measure.restrict_apply_univ, volume_Ioc, smul_eq_mul,
    show (1 + r) * ϑ - (1 - r) * ϑ = 2 * r * ϑ by ring]
  exact ENNReal.inv_mul_cancel (by simp; positivity) ENNReal.ofReal_ne_top

/-- `eq:jitter-sinc`. -/
theorem ρ₁_unif (h : 0 < ϑ) (hr : 0 < r) {w : ℝ} (hw : w ≠ 0) :
    ρ₁ (unif ϑ r) w = cos (w * ϑ) * sinc (r * w * ϑ) := by
  have h0 : r * w * ϑ ≠ 0 := by positivity
  rw [ρ₁, unif, integral_smul_measure, ← intervalIntegral.integral_of_le (by nlinarith),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    intervalIntegral.integral_comp_mul_left (fun x => cos x) hw, integral_cos, smul_eq_mul,
    sinc_of_ne_zero h0]
  have e1 : w * ((1 + r) * ϑ) = w * ϑ + r * w * ϑ := by ring
  have e2 : w * ((1 - r) * ϑ) = w * ϑ - r * w * ϑ := by ring
  rw [e1, e2, sin_add, sin_sub]
  field_simp; ring

theorem abs_sinc_lt {y : ℝ} (hy : y ≠ 0) : |sinc y| < 1 := by
  rw [sinc_of_ne_zero hy, abs_div, div_lt_one (abs_pos.mpr hy)]
  exact abs_sin_lt_abs hy

/-- `prop:jitter`(ii): uniform jitter keeps the correlations away from one at every frequency. -/
theorem bounds (h : 0 < ϑ) (hr : 0 < r) {w : ℝ} (hw : 0 < w) :
    |ρ₁ (unif ϑ r) w| < 1 ∧ 0 ≤ ρ₂ (unif ϑ r) w ∧ ρ₂ (unif ϑ r) w < 1 ∧
      ρ₂ (unif ϑ r) w = (1 + cos (2 * w * ϑ) * sinc (2 * r * w * ϑ)) / 2 := by
  have := unif_prob h hr
  have b : ∀ w : ℝ, 0 < w → |ρ₁ (unif ϑ r) w| < 1 := fun w hw => by
    rw [ρ₁_unif h hr hw.ne', abs_mul]
    calc |cos (w * ϑ)| * |sinc (r * w * ϑ)| ≤ 1 * |sinc (r * w * ϑ)| :=
          mul_le_mul_of_nonneg_right (abs_cos_le_one _) (abs_nonneg _)
      _ < 1 := by rw [one_mul]; exact abs_sinc_lt (by positivity)
  have h2 := abs_lt.mp (b (2 * w) (by linarith))
  refine ⟨b w hw, ?_, ?_, ?_⟩
  · rw [ρ₂_eq]; linarith [h2.1]
  · rw [ρ₂_eq]; linarith [h2.2]
  · rw [ρ₂_eq, ρ₁_unif h hr (by positivity : 2 * w ≠ 0)]
    congr 4; ring

end RTS.JitterLaw
