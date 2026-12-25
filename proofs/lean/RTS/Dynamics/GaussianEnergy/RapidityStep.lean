import Mathlib

/-!
# One Gaussian DKD step in rapidity form (paper: `lem:beskos-step`)

`P = |y|²` at the kick point, `δ = h c √P`, midpoint rapidity `β`,
`A = cosh²(δ/2) + sinh² β`, and `p`, `p'` are `y · u` before and after the kick.
-/

open Real

namespace RTS

theorem cosh_mul_cosh_eq (δ β : ℝ) :
    cosh (β + δ / 2) * cosh (β - δ / 2) = cosh (δ / 2) ^ 2 + sinh β ^ 2 := by
  rw [cosh_add, cosh_sub]
  linear_combination (cosh (δ / 2) ^ 2) * cosh_sq β + (sinh β ^ 2) * cosh_sq (δ / 2)

/-- `lem:beskos-step`(a): the normalizer of the kick. -/
theorem rapidity_Z (δ β : ℝ) :
    cosh δ - tanh (β + δ / 2) * sinh δ = cosh (β - δ / 2) / cosh (β + δ / 2) := by
  have h := (cosh_pos (β + δ / 2)).ne'
  have e : β - δ / 2 = (β + δ / 2) - δ := by ring
  rw [tanh_eq_sinh_div_cosh, e, cosh_sub]
  field_simp

/-- `lem:beskos-step`(a): the kick lowers the rapidity of the direction by `δ`. -/
theorem rapidity_kick (δ β : ℝ) :
    (tanh (β + δ / 2) * cosh δ - sinh δ) / (cosh δ - tanh (β + δ / 2) * sinh δ) =
      tanh (β - δ / 2) := by
  have h := (cosh_pos (β + δ / 2)).ne'
  have h' := (cosh_pos (β - δ / 2)).ne'
  rw [rapidity_Z, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
  have e : sinh (β - δ / 2) = sinh (β + δ / 2) * cosh δ - cosh (β + δ / 2) * sinh δ := by
    rw [← sinh_sub]; congr 1; ring
  rw [e]
  field_simp

/-- `eq:beskos-step`: `p - p' = √P sinh δ / A`, hence `q' - q = h - √P sinh δ / A`. -/
theorem rapidity_dq (P δ β : ℝ) :
    √P * tanh (β + δ / 2) - √P * tanh (β - δ / 2) =
      √P * sinh δ / (cosh (δ / 2) ^ 2 + sinh β ^ 2) := by
  have h := (cosh_pos (β + δ / 2)).ne'
  have h' := (cosh_pos (β - δ / 2)).ne'
  have e : sinh δ = sinh (β + δ / 2) * cosh (β - δ / 2) - cosh (β + δ / 2) * sinh (β - δ / 2) := by
    rw [← sinh_sub]; congr 1; ring
  rw [← cosh_mul_cosh_eq, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, e]
  field_simp

/-- `eq:beskos-step`: `m' - m = p² - p'² = P sinh δ sinh 2β / A²`. -/
theorem rapidity_dm {P : ℝ} (hP : 0 ≤ P) (δ β : ℝ) :
    (√P * tanh (β + δ / 2)) ^ 2 - (√P * tanh (β - δ / 2)) ^ 2 =
      P * sinh δ * sinh (2 * β) / (cosh (δ / 2) ^ 2 + sinh β ^ 2) ^ 2 := by
  have h := (cosh_pos (β + δ / 2)).ne'
  have h' := (cosh_pos (β - δ / 2)).ne'
  have e : sinh δ = sinh (β + δ / 2) * cosh (β - δ / 2) - cosh (β + δ / 2) * sinh (β - δ / 2) := by
    rw [← sinh_sub]; congr 1; ring
  have e2 : sinh (2 * β) =
      sinh (β + δ / 2) * cosh (β - δ / 2) + cosh (β + δ / 2) * sinh (β - δ / 2) := by
    rw [← sinh_add]; congr 1; ring
  rw [← cosh_mul_cosh_eq, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh, e, e2, mul_pow, mul_pow,
    sq_sqrt hP]
  field_simp
  ring

/-- `lem:beskos-step`(c): the energy error of one step. With `|x|² = P - h p + h²/4`,
`|x'|² = P + h p' + h²/4` and `δ = h c √P`, `c = 1/(D-1)`. -/
theorem rapidity_energy {P h c : ℝ} (hc : c ≠ 0) (β : ℝ) :
    let δ := h * c * √P
    let p := √P * tanh (β + δ / 2)
    let p' := √P * tanh (β - δ / 2)
    ((P + h * p' + h ^ 2 / 4) - (P - h * p + h ^ 2 / 4)) / 2 +
        1 / c * log (cosh δ - tanh (β + δ / 2) * sinh δ) =
      1 / c * (δ / 2 * (tanh (β + δ / 2) + tanh (β - δ / 2)) -
        (log (cosh (β + δ / 2)) - log (cosh (β - δ / 2)))) := by
  intro δ p p'
  rw [rapidity_Z, log_div (cosh_pos _).ne' (cosh_pos _).ne']
  simp only [p, p', δ]
  field_simp
  ring

end RTS
