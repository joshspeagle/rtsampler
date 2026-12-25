import RTS.Dynamics.GaussianEnergy.EnergyIdentity

/-!
# The hyperbolic tangent as a bijection onto `(-1, 1)`
-/

open Real Filter Topology

namespace RTS

theorem tanh_sq_lt_one (x : ℝ) : tanh x ^ 2 < 1 := by
  rw [tanh_eq_sinh_div_cosh, div_pow, div_lt_one (by have := cosh_pos x; positivity), cosh_sq]
  linarith

theorem abs_tanh_lt_one (x : ℝ) : |tanh x| < 1 := by
  rw [← sq_lt_one_iff_abs_lt_one]; exact tanh_sq_lt_one x

theorem continuous_tanh : Continuous tanh :=
  continuous_iff_continuousAt.mpr fun x => (EnergyIdentity.hasDerivAt_tanh x).continuousAt

theorem tanh_strictMono : StrictMono tanh :=
  strictMono_of_deriv_pos fun x => by
    rw [(EnergyIdentity.hasDerivAt_tanh x).deriv, EnergyIdentity.p1]
    linarith [tanh_sq_lt_one x]

theorem tanh_injective : Function.Injective tanh := tanh_strictMono.injective

theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  simpa using tanh_strictMono hx

/-- Inverse of `tanh`. -/
noncomputable def atanh (y : ℝ) : ℝ := log ((1 + y) / (1 - y)) / 2

theorem tanh_atanh {y : ℝ} (hy : |y| < 1) : tanh (atanh y) = y := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hy
  have a : 0 < 1 + y := by linarith
  have b : 0 < 1 - y := by linarith
  have hr : 0 < (1 + y) / (1 - y) := div_pos a b
  have e1 : exp (atanh y) ^ 2 = (1 + y) / (1 - y) := by
    rw [← exp_natCast_mul, atanh]; push_cast
    rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), exp_log hr]
  have p := exp_pos (atanh y)
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
  rw [eq_div_iff b.ne'] at e1
  field_simp
  linear_combination e1

theorem atanh_tanh (x : ℝ) : atanh (tanh x) = x :=
  tanh_injective (tanh_atanh (abs_tanh_lt_one x))

/-- `cosh δ` and `sinh δ` through `T = tanh (δ/2)`. -/
theorem cosh_of_half (δ : ℝ) : cosh δ * (1 - tanh (δ / 2) ^ 2) = 1 + tanh (δ / 2) ^ 2 := by
  have hc := (cosh_pos (δ / 2)).ne'
  have h := cosh_sq (δ / 2)
  have e : cosh δ = cosh (δ / 2) ^ 2 + sinh (δ / 2) ^ 2 := by
    rw [← cosh_two_mul]; congr 1; ring
  rw [e, tanh_eq_sinh_div_cosh]; field_simp
  linear_combination h

theorem sinh_of_half (δ : ℝ) : sinh δ * (1 - tanh (δ / 2) ^ 2) = 2 * tanh (δ / 2) := by
  have hc := (cosh_pos (δ / 2)).ne'
  have h := cosh_sq (δ / 2)
  have e : sinh δ = 2 * sinh (δ / 2) * cosh (δ / 2) := by
    rw [← sinh_two_mul]; congr 1; ring
  rw [e, tanh_eq_sinh_div_cosh]; field_simp
  linear_combination sinh (δ / 2) * h

end RTS
