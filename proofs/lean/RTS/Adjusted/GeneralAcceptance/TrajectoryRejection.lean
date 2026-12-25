import RTS.Adjusted.GeneralAcceptance.AcceptanceDefs

/-!
# The rejection bound in the units of the target (paper: `thm:acceptance`)

The bound for a trajectory of `K` steps of arc `h` is `(a M^{3/2} + b N) K h³/D`. This module rewrites it, as an identity between real numbers, for
steps that are measured in the units of the target. No property of the sampler is used here.

* `length_of`: for the step `h = ℓ M^{-1/2} D^{1/4}` and a trajectory of length at most `ϑ (D/M)^{1/2}` the bound is at most
  `(a + b N M^{-3/2}) ϑ ℓ²`. The dimension cancels.
* `cost_of`: for a trajectory of length `ϑ (D/M)^{1/2}` in `K` steps the bound is `(a + b N M^{-3/2}) ϑ³ √D / K²`. So a number of steps of the order `D^{1/4}`
  is enough.
-/

open Real

namespace RTS.AccMainRun

/-- `M^{3/2} = (√M)³`. -/
theorem pow_eq {M : ℝ} (M0 : 0 ≤ M) : M ^ (3 / 2 : ℝ) = √M ^ 3 := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul M0]; norm_num

variable {M N a b : ℝ} (M0 : 0 < M)
include M0

/-- The step `h = ℓ M^{-1/2} D^{1/4}` satisfies `M h² = ℓ² √D`. -/
theorem step_sq {D ℓ h : ℝ} (hD : 0 < D) (hh : h = ℓ * M ^ (-(1 / 2) : ℝ) * D ^ (1 / 4 : ℝ)) : M * h ^ 2 = ℓ ^ 2 * √D := by
  have m0 : 0 < √M := sqrt_pos.mpr M0
  have e1 : M ^ (-(1 / 2) : ℝ) = (√M)⁻¹ := by rw [rpow_neg M0.le, sqrt_eq_rpow]
  have e2 : (D ^ (1 / 4 : ℝ)) ^ 2 = √D := by rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hD.le]; norm_num
  have mm : √M ^ 2 = M := sq_sqrt M0.le
  rw [hh, mul_pow, mul_pow, e1, e2, inv_pow, mm]
  field_simp

/-- A trajectory of at most `ϑ D^{1/4} / ℓ` such steps has a length of at most `ϑ (D/M)^{1/2}`. -/
theorem number_of {D ℓ ϑ h : ℝ} (hD : 0 < D) (l0 : 0 < ℓ) (hh : h = ℓ * M ^ (-(1 / 2) : ℝ) * D ^ (1 / 4 : ℝ)) {K : ℕ}
    (hK : (K : ℝ) ≤ ϑ * D ^ (1 / 4 : ℝ) / ℓ) : K * h ≤ ϑ * √(D / M) := by
  have m0 : 0 < √M := sqrt_pos.mpr M0
  have q0 : 0 < D ^ (1 / 4 : ℝ) := rpow_pos_of_pos hD _
  have e1 : M ^ (-(1 / 2) : ℝ) = (√M)⁻¹ := by rw [rpow_neg M0.le, sqrt_eq_rpow]
  have e2 : (D ^ (1 / 4 : ℝ)) ^ 2 = √D := by rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul hD.le]; norm_num
  rw [sqrt_div hD.le, ← e2, hh, e1]
  calc (K : ℝ) * (ℓ * (√M)⁻¹ * D ^ (1 / 4 : ℝ)) ≤ ϑ * D ^ (1 / 4 : ℝ) / ℓ * (ℓ * (√M)⁻¹ * D ^ (1 / 4 : ℝ)) := by gcongr
    _ = _ := by field_simp

/-- **The bound in the units of the target.** -/
theorem length_of {D ℓ ϑ h : ℝ} (N0 : 0 ≤ N) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (hD : 0 < D) (hh : h = ℓ * M ^ (-(1 / 2) : ℝ) * D ^ (1 / 4 : ℝ)) {K : ℕ}
    (hK : K * h ≤ ϑ * √(D / M)) :
    (a * M ^ (3 / 2 : ℝ) + b * N) * K * h ^ 3 / D ≤ (a + b * (N * M ^ (-(3 / 2) : ℝ))) * ϑ * ℓ ^ 2 := by
  have m0 : 0 < √M := sqrt_pos.mpr M0
  have w0 : 0 < √D := sqrt_pos.mpr hD
  have e3 : M ^ (-(3 / 2) : ℝ) = (√M ^ 3)⁻¹ := by rw [rpow_neg M0.le, pow_eq M0.le]
  have mm : √M ^ 2 = M := sq_sqrt M0.le
  have dd : √D ^ 2 = D := sq_sqrt hD.le
  have sq : h ^ 2 = ℓ ^ 2 * √D / M := by rw [eq_div_iff M0.ne', ← step_sq M0 hD hh]; ring
  rw [sqrt_div hD.le] at hK
  rw [e3, pow_eq M0.le]
  calc (a * √M ^ 3 + b * N) * K * h ^ 3 / D = (a * √M ^ 3 + b * N) * (K * h) * h ^ 2 / D := by ring
    _ ≤ (a * √M ^ 3 + b * N) * (ϑ * (√D / √M)) * h ^ 2 / D := by gcongr
    _ = _ := by
      rw [sq]
      nth_rewrite 3 [← mm]
      nth_rewrite 3 [← dd]
      field_simp

/-- **The bound as a function of the number of steps** for a trajectory of length `ϑ (D/M)^{1/2}`. -/
theorem cost_of {D ϑ h : ℝ} (hD : 0 < D) {K : ℕ} (K1 : 1 ≤ K) (hh : h = ϑ * √(D / M) / K) :
    M * h ^ 2 = ϑ ^ 2 * D / K ^ 2 ∧ (a * M ^ (3 / 2 : ℝ) + b * N) * K * h ^ 3 / D = (a + b * (N * M ^ (-(3 / 2) : ℝ))) * ϑ ^ 3 * √D / K ^ 2 := by
  have k0 : (0 : ℝ) < K := by exact_mod_cast K1
  have m0 : 0 < √M := sqrt_pos.mpr M0
  have w0 : 0 < √D := sqrt_pos.mpr hD
  have e3 : M ^ (-(3 / 2) : ℝ) = (√M ^ 3)⁻¹ := by rw [rpow_neg M0.le, pow_eq M0.le]
  have mm : √M ^ 2 = M := sq_sqrt M0.le
  have dd : √D ^ 2 = D := sq_sqrt hD.le
  rw [sqrt_div hD.le] at hh
  constructor
  · rw [hh, div_pow, mul_pow, div_pow, mm, dd]; field_simp
  · rw [e3, pow_eq M0.le, hh]
    nth_rewrite 2 [← dd]
    field_simp

end RTS.AccMainRun
