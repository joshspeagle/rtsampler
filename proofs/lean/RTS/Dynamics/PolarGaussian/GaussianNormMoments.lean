import RTS.Dynamics.PolarGaussian.GaussianPolarStart
import RTS.Basics.Gaussian.ChiSquareAdaptiveRun
import RTS.Dynamics.Step.LyapunovOneStep

/-!
# Moments of a standard Gaussian vector with constants that do not depend on the dimension

Used in the proof of `thm:concentration`(iv): `‖ζ‖²/D - 1` and `⟪ζ, w⟫/√D` are `O(D^{-1/2})` in every
`L^p`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.NoiseMoments

open GaussianStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem lintegral_exp_sq {t : ℝ} (ht : t < 1 / 2) :
    ∫⁻ x : E, ENNReal.ofReal (exp (t * ‖x‖ ^ 2)) ∂stdGaussian E =
      ENNReal.ofReal ((1 - 2 * t) ^ (-(Module.finrank ℝ E / 2 : ℝ))) := by
  have hb : 0 < 1 / 2 - t := by linarith
  have I := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) hb
  have pp : 0 < (π / (1 / 2 - t)) ^ (Module.finrank ℝ E / 2 : ℝ) := by positivity
  have hi : Integrable (fun x : E => exp (-(1 / 2 - t) * ‖x‖ ^ 2)) :=
    Integrable.of_integral_ne_zero (by rw [I]; exact pp.ne')
  have m := measurable_L0 (E := E)
  rw [← withDensity_L0, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have e : ∀ x : E, ENNReal.ofReal (exp (-L0 x)) * ENNReal.ofReal (exp (t * ‖x‖ ^ 2)) =
      ENNReal.ofReal ((2 * π) ^ (-(Module.finrank ℝ E / 2 : ℝ)) *
        exp (-(1 / 2 - t) * ‖x‖ ^ 2)) := by
    intro x
    rw [← ENNReal.ofReal_mul (exp_pos _).le, exp_L0, mul_assoc, ← exp_add]
    congr 3; ring
  simp only [Pi.mul_apply, e]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) (.of_forall fun x => by positivity),
    integral_const_mul, I]
  congr 1
  rw [rpow_neg (by positivity), rpow_neg (by linarith), ← inv_rpow (by positivity),
    ← mul_rpow (by positivity) (by positivity), ← inv_rpow (by linarith)]
  congr 1; field_simp

/-- `E e^{|Y|} ≤ 2 e⁴` for `Y = (‖ζ‖² - D)/√D`, `D ≥ 16`. -/
theorem exp_abs_sq (hD : 16 ≤ Module.finrank ℝ E) :
    ∫⁻ x : E, ENNReal.ofReal (exp |(‖x‖ ^ 2 - Module.finrank ℝ E) / √(Module.finrank ℝ E)|)
      ∂stdGaussian E ≤ ENNReal.ofReal (2 * exp 4) := by
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Module.finrank ℝ E := ⟨_, rfl⟩
  have hD' : (16 : ℝ) ≤ d := by rw [hd]; exact_mod_cast hD
  rw [← hd]
  have d0 : 0 < d := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = √d := ⟨_, rfl⟩
  have s2 : s ^ 2 = d := by rw [hs]; exact sq_sqrt d0.le
  have s4 : 4 ≤ s := by rw [hs]; exact le_sqrt_of_sq_le (by linarith)
  rw [← hs]
  have one : ∀ t : ℝ, |t| = 1 / s → ∫⁻ x : E, ENNReal.ofReal (exp (t * (‖x‖ ^ 2 - d)))
      ∂stdGaussian E ≤ ENNReal.ofReal (exp 4) := by
    intro t ht
    have t4 : |t| ≤ 1 / 4 := by rw [ht]; exact one_div_le_one_div_of_le (by norm_num) s4
    have tt := abs_le.mp t4
    have e : ∀ x : E, ENNReal.ofReal (exp (t * (‖x‖ ^ 2 - d))) =
        ENNReal.ofReal (exp (-(t * d))) * ENNReal.ofReal (exp (t * ‖x‖ ^ 2)) := by
      intro x; rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
    simp only [e]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_sq (by linarith [tt.2]), ← hd,
      ← ENNReal.ofReal_mul (exp_pos _).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have p : 0 < 1 - 2 * t := by linarith [tt.2]
    rw [rpow_def_of_pos p, ← exp_add]
    refine exp_le_exp.mpr ?_
    have L := LyapunovStep.log_bound (z := -2 * t) (by rw [abs_mul]; norm_num; linarith)
    rw [show 1 + -2 * t = 1 - 2 * t by ring] at L
    have q : 2 * |(-2 * t) * (-2 * t)| = 8 * t ^ 2 := by
      rw [show (-2 * t) * (-2 * t) = 4 * t ^ 2 by ring, abs_of_nonneg (by positivity)]; ring
    rw [q] at L
    have td : t ^ 2 * d = 1 := by rw [← sq_abs, ht, ← s2]; field_simp
    have := mul_le_mul_of_nonneg_left (abs_le.mp L).1 (by positivity : 0 ≤ d / 2)
    nlinarith
  have s0 : 0 < s := by linarith
  calc _ ≤ ∫⁻ x : E, (ENNReal.ofReal (exp (1 / s * (‖x‖ ^ 2 - d))) +
        ENNReal.ofReal (exp (-(1 / s) * (‖x‖ ^ 2 - d)))) ∂stdGaussian E := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show 1 / s * (‖x‖ ^ 2 - d) = (‖x‖ ^ 2 - d) / s by ring,
          show -(1 / s) * (‖x‖ ^ 2 - d) = -((‖x‖ ^ 2 - d) / s) by ring]
        rcases abs_cases ((‖x‖ ^ 2 - d) / s) with h | h <;> rw [h.1] <;>
          linarith [exp_pos ((‖x‖ ^ 2 - d) / s), exp_pos (-((‖x‖ ^ 2 - d) / s))]
    _ ≤ ENNReal.ofReal (exp 4) + ENNReal.ofReal (exp 4) := by
        rw [lintegral_add_left (by fun_prop)]
        exact add_le_add (one _ (abs_of_pos (by positivity)))
          (one _ (by rw [abs_neg]; exact abs_of_pos (by positivity)))
    _ = _ := by rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]; congr 1; ring

theorem law_inner {w : E} (hw : ‖w‖ = 1) :
    (stdGaussian E).map (fun x => ⟪w, x⟫) = gaussianReal 0 1 := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) (innerSL ℝ w)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm, hw] at h
  simpa using h

theorem exp_abs_inner {w : E} (hw : ‖w‖ = 1) :
    ∫⁻ x : E, ENNReal.ofReal (exp |⟪w, x⟫|) ∂stdGaussian E ≤ ENNReal.ofReal (2 * exp 4) := by
  have L := law_inner hw
  have h : ∀ a : ℝ, ∫⁻ x : E, ENNReal.ofReal (exp (a * ⟪w, x⟫)) ∂stdGaussian E =
      ENNReal.ofReal (exp (a ^ 2 / 2)) := by
    intro a
    have G := lintegral_exp_gaussian a
    rw [← L, lintegral_map (by fun_prop) (by fun_prop)] at G
    have e : ∀ x : E, ENNReal.ofReal (exp (a * ⟪w, x⟫)) =
        ENNReal.ofReal (exp (a ^ 2 / 2)) * ENNReal.ofReal (exp (a * ⟪w, x⟫ - a ^ 2 / 2)) := by
      intro x; rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
    simp only [e]
    rw [lintegral_const_mul _ (by fun_prop), G, mul_one]
  calc _ ≤ ∫⁻ x : E, (ENNReal.ofReal (exp (1 * ⟪w, x⟫)) + ENNReal.ofReal (exp (-1 * ⟪w, x⟫)))
        ∂stdGaussian E := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [one_mul, neg_one_mul]
        rcases abs_cases ⟪w, x⟫ with h | h <;> rw [h.1] <;>
          linarith [exp_pos ⟪w, x⟫, exp_pos (-⟪w, x⟫)]
    _ = ENNReal.ofReal (exp (1 / 2)) + ENNReal.ofReal (exp (1 / 2)) := by
        rw [lintegral_add_left (by fun_prop), h, h]; norm_num
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have : exp (1 / 2) ≤ exp 4 := exp_le_exp.mpr (by norm_num)
        linarith

/-- An exponential moment bounds every `L^n` norm. -/
theorem eLpNorm_of_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ} {B : ℝ}
    (hY : AEStronglyMeasurable Y μ)
    (h : ∫⁻ ω, ENNReal.ofReal (exp |Y ω|) ∂μ ≤ ENNReal.ofReal B) {n : ℕ} (hn : n ≠ 0) :
    eLpNorm Y n μ ≤ ENNReal.ofReal (n ! * B) ^ (1 / (n : ℝ)) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hn) (by simp) hY]
  simp only [ENNReal.toReal_natCast]
  gcongr
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal (n ! : ℝ) * ENNReal.ofReal (exp |Y ω|) ∂μ := by
        refine lintegral_mono fun ω => ?_
        rw [← ENNReal.ofReal_mul (by positivity), ENNReal.rpow_natCast, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_pow (abs_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := pow_div_factorial_le_exp _ (abs_nonneg (Y ω)) n
        rwa [div_le_iff₀' (by positivity)] at this
    _ = ENNReal.ofReal (n ! : ℝ) * ∫⁻ ω, ENNReal.ofReal (exp |Y ω|) ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := by rw [ENNReal.ofReal_mul (by positivity)]; gcongr

end RTS.NoiseMoments
