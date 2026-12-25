import Mathlib

/-!
# Means under two laws with close densities (paper: `thm:large-data`, the posterior)

The posterior and its Gaussian approximation have densities proportional to `exp (-V)` and `exp (-Q)`. This module has the parts of the comparison that do not
use the form of `V` and `Q`.

* `mean_tilted`: a mean under a law with density proportional to `exp (-V)` as a quotient of two integrals. A constant in `V` has no effect.
* `ratio`: if `∫ w |p - q| ≤ δ`, the means of every function `|f| ≤ w` under the laws with densities proportional to `p` and `q` are close.
* `int_poly_exp`: `(1 + |x|) ^ k exp (-a |x|)` is integrable.
* `int_scale`, `integral_scale`: the substitution `u = s (x - m)`.
-/

open MeasureTheory Measure Real Filter Topology

namespace RTS.BigPostLaw

section ratio

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A mean under the law with density proportional to `exp (-V)`. The constant `c` has no effect. -/
theorem mean_tilted (V f : X → ℝ) (c : ℝ) :
    ∫ x, f x ∂(μ.tilted fun x => -V x) = (∫ x, f x * exp (-(V x - c)) ∂μ) / ∫ x, exp (-(V x - c)) ∂μ := by
  have e : ∀ x, exp (-(V x - c)) = exp c * exp (-V x) := fun x => by rw [← exp_add]; congr 1; ring
  have e1 : (fun x => f x * exp (-(V x - c))) = fun x => exp c * (f x * exp (-V x)) := funext fun x => by rw [e]; ring
  rw [integral_tilted, e1]
  simp only [e, integral_const_mul, smul_eq_mul]
  rw [mul_div_mul_left _ _ (exp_pos c).ne', ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

/-- **Means under two laws with close densities.** The densities are proportional to `p` and `q`, and the function `f` is at most `w`. -/
theorem ratio {p q w f : X → ℝ} (p0 : ∀ x, 0 ≤ p x) (w1 : ∀ x, 1 ≤ w x) (mf : AEStronglyMeasurable f μ) (mp : AEStronglyMeasurable p μ)
    (mq : AEStronglyMeasurable q μ) (hf : ∀ x, |f x| ≤ w x) (ip : Integrable (fun x => w x * p x) μ) (iq : Integrable (fun x => w x * |p x - q x|) μ)
    {z M δ : ℝ} (z0 : 0 < z) (zp : z ≤ ∫ x, p x ∂μ) (zq : z ≤ ∫ x, q x ∂μ) (hM : ∫ x, w x * p x ∂μ ≤ M) (hδ : ∫ x, w x * |p x - q x| ∂μ ≤ δ) :
    |(∫ x, f x * p x ∂μ) / (∫ x, p x ∂μ) - (∫ x, f x * q x ∂μ) / ∫ x, q x ∂μ| ≤ δ / z + M * δ / z ^ 2 := by
  have w0 : ∀ x, 0 ≤ w x := fun x => zero_le_one.trans (w1 x)
  have i1 : Integrable (fun x => f x * p x) μ := ip.mono' (mf.mul mp) (ae_of_all _ fun x => by
    rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (p0 x)]; exact mul_le_mul_of_nonneg_right (hf x) (p0 x))
  have b2 : ∀ x, ‖f x * (p x - q x)‖ ≤ w x * |p x - q x| := fun x => by
    rw [norm_mul, norm_eq_abs, norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hf x) (abs_nonneg _)
  have i2 : Integrable (fun x => f x * (p x - q x)) μ := iq.mono' (mf.mul (mp.sub mq)) (ae_of_all _ b2)
  have i3 : Integrable p μ := ip.mono' mp (ae_of_all _ fun x => by
    rw [norm_eq_abs, abs_of_nonneg (p0 x)]; exact le_mul_of_one_le_left (p0 x) (w1 x))
  have b4 : ∀ x, ‖p x - q x‖ ≤ w x * |p x - q x| := fun x => by rw [norm_eq_abs]; exact le_mul_of_one_le_left (abs_nonneg _) (w1 x)
  have i4 : Integrable (fun x => p x - q x) μ := iq.mono' (mp.sub mq) (ae_of_all _ b4)
  have i5 : Integrable q μ := (i3.sub i4).congr (ae_of_all _ fun x => by simp)
  have i6 : Integrable (fun x => f x * q x) μ := (i1.sub i2).congr (ae_of_all _ fun x => by simp; ring)
  have h1 : |(∫ x, f x * p x ∂μ) - ∫ x, f x * q x ∂μ| ≤ δ := by
    rw [← integral_sub i1 i6]
    refine le_trans ?_ hδ
    rw [← norm_eq_abs]
    exact norm_integral_le_of_norm_le iq (ae_of_all _ fun x => by rw [← mul_sub]; exact b2 x)
  have h2 : |(∫ x, p x ∂μ) - ∫ x, q x ∂μ| ≤ δ := by
    rw [← integral_sub i3 i5]
    refine le_trans ?_ hδ
    rw [← norm_eq_abs]
    exact norm_integral_le_of_norm_le iq (ae_of_all _ b4)
  have h3 : |∫ x, f x * p x ∂μ| ≤ M := by
    refine le_trans ?_ hM
    rw [← norm_eq_abs]
    exact norm_integral_le_of_norm_le ip (ae_of_all _ fun x => by
      rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_nonneg (p0 x)]; exact mul_le_mul_of_nonneg_right (hf x) (p0 x))
  generalize (∫ x, f x * p x ∂μ) = A at *
  generalize (∫ x, f x * q x ∂μ) = B at *
  generalize (∫ x, p x ∂μ) = P at *
  generalize (∫ x, q x ∂μ) = R at *
  have P0 : 0 < P := z0.trans_le zp
  have R0 : 0 < R := z0.trans_le zq
  have d0 : 0 ≤ δ := (abs_nonneg _).trans h1
  have M0 : 0 ≤ M := (abs_nonneg _).trans h3
  have e : A / P - B / R = (A - B) / R + A * (R - P) / (P * R) := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos R0]
    exact div_le_div₀ d0 h1 z0 zq
  · rw [abs_div, abs_mul, abs_of_pos (mul_pos P0 R0), abs_sub_comm R P, sq]
    exact div_le_div₀ (mul_nonneg M0 d0) (mul_le_mul h3 h2 (abs_nonneg _) M0) (mul_pos z0 z0) (mul_le_mul zp zq z0.le P0.le)

end ratio

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- `(1 + |x|) ^ k exp (-a |x|)` is integrable. -/
theorem int_poly_exp {a : ℝ} (a0 : 0 < a) (k : ℕ) : Integrable (fun x : E => (1 + ‖x‖) ^ k * exp (-(a * ‖x‖))) := by
  set n : ℕ := Module.finrank ℝ E + 1 with hn
  have h1 : Integrable (fun x : E => (1 + ‖x‖) ^ (-(n : ℝ))) := integrable_one_add_norm (by rw [hn]; push_cast; linarith)
  refine (h1.const_mul ((k + n).factorial / a ^ (k + n) * exp a)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  have x0 : 0 < 1 + ‖x‖ := by positivity
  have h2 := pow_div_factorial_le_exp (a * (1 + ‖x‖)) (by positivity) (k + n)
  have h3 : exp (a * (1 + ‖x‖)) * exp (-(a * ‖x‖)) = exp a := by rw [← exp_add]; congr 1; ring
  have h4 : (1 + ‖x‖) ^ (k + n) ≤ (k + n).factorial / a ^ (k + n) * exp (a * (1 + ‖x‖)) := by
    rw [mul_pow, div_le_iff₀ (by positivity)] at h2
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [norm_eq_abs, abs_of_nonneg (by positivity), rpow_neg x0.le, rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc (1 + ‖x‖) ^ k * exp (-(a * ‖x‖)) * (1 + ‖x‖) ^ n = (1 + ‖x‖) ^ (k + n) * exp (-(a * ‖x‖)) := by rw [pow_add]; ring
    _ ≤ (k + n).factorial / a ^ (k + n) * exp (a * (1 + ‖x‖)) * exp (-(a * ‖x‖)) := mul_le_mul_of_nonneg_right h4 (exp_pos _).le
    _ = (k + n).factorial / a ^ (k + n) * exp a := by rw [mul_assoc, h3]

theorem int_scale {F : E → ℝ} (hF : Integrable F) {s : ℝ} (s0 : s ≠ 0) (m : E) : Integrable fun x => F (s • (x - m)) :=
  (hF.comp_smul s0).comp_sub_right m

/-- The substitution `u = s (x - m)`. -/
theorem integral_scale (F : E → ℝ) (s : ℝ) (m : E) :
    ∫ x, F (s • (x - m)) = |(s ^ Module.finrank ℝ E)⁻¹| * ∫ x, F x := by
  rw [integral_sub_right_eq_self (fun x => F (s • x)) m, integral_comp_smul, smul_eq_mul]

end RTS.BigPostLaw
