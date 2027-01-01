import RTS.Dynamics.GaussianEnergy.EnergyIdentity

/-!
# The hyperbolic tangent as an increasing map into `(-1, 1)`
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
