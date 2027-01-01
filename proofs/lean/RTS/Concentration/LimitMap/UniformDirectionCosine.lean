import RTS.Concentration.Coordinates.AnisotropicNoiseMoments
import RTS.Dynamics.PolarGaussian.GaussianNormMoments
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# The cosine between a fixed vector and a uniform direction (paper: `hyp:L`)

For `u` uniform on the unit sphere of a space of dimension `D` and a unit vector `e`, every moment of `|u·e|` is of order
`D^{-p/2}` (`cos_moment`), and `P(|u·e| ≥ d) ≤ √2 e^{-D d²/4}` for every `d ≥ 0` (`cos_tail`). Both follow from the independence
of the norm and the direction of a standard Gaussian vector.
-/

open MeasureTheory Measure Real ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusCos

open Sampler SphereMoments

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The even moments of a standard normal variable. -/
noncomputable def mN (p : ℕ) : ℝ := ∫ x, x ^ (2 * p) ∂gaussianReal 0 1

theorem mN_nonneg (p : ℕ) : 0 ≤ mN p := integral_nonneg fun x => by
  change 0 ≤ x ^ (2 * p); rw [pow_mul]; positivity

theorem norm_pow_ge (p : ℕ) : (Module.finrank ℝ E : ℝ) ^ p ≤ ∫ x : E, ‖x‖ ^ (2 * p) ∂stdGaussian E := by
  have i1 : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) := by
    simpa using (IsGaussian.memLp_id (stdGaussian E) (2 : ℕ) (by simp)).integrable_norm_pow (by norm_num)
  have i2 : Integrable (fun x : E => (‖x‖ ^ 2) ^ p) (stdGaussian E) := by
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · have := (IsGaussian.memLp_id (stdGaussian E) ((2 * p : ℕ) : ℝ≥0∞) (ENNReal.natCast_ne_top _)).integrable_norm_pow
          (by omega)
      simpa [pow_mul] using this
  have := (convexOn_pow p).map_integral_le (μ := stdGaussian E) (f := fun x : E => ‖x‖ ^ 2) (by fun_prop) isClosed_Ici
    (ae_of_all _ fun x => by simp) i1 i2
  rw [norm_moments.1] at this
  simpa only [pow_mul] using this

/-- **Every moment of the cosine.** -/
theorem cos_moment [Nontrivial E] (a : E) (p : ℕ) :
    ∫ u : Dir E, ⟪(u : E), a⟫ ^ (2 * p) ∂unif E ≤ mN p * ‖a‖ ^ (2 * p) / (Module.finrank ℝ E : ℝ) ^ p := by
  have D0 : 0 < (Module.finrank ℝ E : ℝ) := by exact_mod_cast Module.finrank_pos
  have m := moment a p
  have g : ∫ x : E, ⟪x, a⟫ ^ (2 * p) ∂stdGaussian E = mN p * ‖a‖ ^ (2 * p) := by
    rcases eq_or_ne a 0 with rfl | ha
    · rcases eq_or_ne p 0 with rfl | hp
      · simp [mN]
      · simp [hp]
    · have n0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr ha
      have hu : ‖‖a‖⁻¹ • a‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
      have e : ∀ x : E, ⟪x, a⟫ ^ (2 * p) = ‖a‖ ^ (2 * p) * ⟪x, ‖a‖⁻¹ • a⟫ ^ (2 * p) := fun x => by
        rw [real_inner_smul_right, mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ n0, one_pow, one_mul]
      simp only [e]
      rw [integral_const_mul, mul_comm]
      congr 1
      have L := (unit_law hu).map_eq
      rw [mN, ← L, integral_map (by fun_prop) (by fun_prop)]
  rw [le_div_iff₀ (by positivity), ← g, ← m]
  refine mul_le_mul_of_nonneg_left (norm_pow_ge p) (integral_nonneg fun u => ?_)
  change 0 ≤ ⟪(u : E), a⟫ ^ (2 * p); rw [pow_mul]; positivity

/-- The `p`-th absolute moment, as a lower integral, with `d² = D`. -/
theorem cos_abs [Nontrivial E] (a : E) (p : ℕ) {d : ℝ} (hd : 0 < d) (hD : d ^ 2 = Module.finrank ℝ E) :
    ∫⁻ u : Dir E, ENNReal.ofReal (|⟪(u : E), a⟫| ^ p) ∂unif E ≤ ENNReal.ofReal (√(mN p) * (‖a‖ * (1 / d)) ^ p) := by
  have c1 : Continuous fun u : Dir E => |⟪(u : E), a⟫| ^ p := by fun_prop
  have c2 : Continuous fun u : Dir E => (|⟪(u : E), a⟫| ^ p) ^ 2 := by fun_prop
  have i1 := integrable_dir c1
  have i2 := integrable_dir c2
  rw [← ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ fun u => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have J := (convexOn_pow 2).map_integral_le (μ := unif E) (f := fun u : Dir E => |⟪(u : E), a⟫| ^ p) (by fun_prop) isClosed_Ici
    (ae_of_all _ fun u => by simp) i1 i2
  have e : ∀ u : Dir E, (|⟪(u : E), a⟫| ^ p) ^ 2 = ⟪(u : E), a⟫ ^ (2 * p) := fun u => by
    rw [← pow_mul, mul_comm p 2, pow_mul, sq_abs, ← pow_mul]
  simp only [e] at J
  have m := J.trans (cos_moment a p)
  refine le_of_sq_le_sq (m.trans (le_of_eq ?_)) (by positivity)
  have e2 : ((‖a‖ * (1 / d)) ^ p) ^ 2 = ‖a‖ ^ (2 * p) / (d ^ 2) ^ p := by
    rw [← pow_mul, mul_comm p 2, mul_one_div, div_pow, pow_mul d]
  rw [mul_pow, sq_sqrt (mN_nonneg p), ← hD, e2, mul_div_assoc]

/-- **The tail of the cosine**: `P(|u·e| ≥ d) ≤ √2 e^{-D d²/4}` for a uniform direction `u` and a unit vector `e`. -/
theorem cos_tail [Nontrivial E] {e : E} (he : ‖e‖ = 1) {d : ℝ} (d0 : 0 ≤ d) :
    unif E {u : Dir E | d ≤ |⟪(u : E), e⟫|} ≤ ENNReal.ofReal (√2 * exp (-(Module.finrank ℝ E * d ^ 2 / 4))) := by
  obtain ⟨B, hB⟩ : ∃ B : Set (Dir E), B = {u : Dir E | d ≤ |⟪(u : E), e⟫|} := ⟨_, rfl⟩
  rw [← hB]
  rcases lt_or_ge 1 d with d1 | d1
  · have : B = ∅ := eq_empty_of_forall_notMem fun u hu => by
      rw [hB, mem_ofPred_eq] at hu
      have := abs_real_inner_le_norm (u : E) e
      rw [norm_dir, he] at this; linarith
    rw [this, measure_empty]; exact zero_le
  obtain ⟨u₀⟩ := dir_nonempty (E := E)
  have mB : MeasurableSet B := by
    rw [hB]; exact measurableSet_le measurable_const (by fun_prop)
  -- the direction and the norm of a normal vector are independent
  have P := SphereMoments.polar u₀ (f := B.indicator 1) (measurable_one.indicator mB)
    (g := fun r => ENNReal.ofReal (exp (d ^ 2 / 4 * r ^ 2))) (by fun_prop)
  rw [lintegral_indicator_one mB, NoiseMoments.lintegral_exp_sq (by nlinarith)] at P
  have up : ∫⁻ x : E, B.indicator 1 (ProductStart.dir u₀ x) * ENNReal.ofReal (exp (d ^ 2 / 4 * ‖x‖ ^ 2)) ∂stdGaussian E ≤
      ENNReal.ofReal √2 :=
    calc _ ≤ ∫⁻ x : E, ENNReal.ofReal (exp (1 / 4 * ⟪x, e⟫ ^ 2)) ∂stdGaussian E := lintegral_mono fun x => by
          by_cases hx : ProductStart.dir u₀ x ∈ B
          · rw [indicator_of_mem hx, Pi.one_apply, one_mul]
            rw [hB, mem_ofPred_eq] at hx
            have e1 : ⟪x, e⟫ = ‖x‖ * ⟪(ProductStart.dir u₀ x : E), e⟫ := by rw [← real_inner_smul_left, norm_smul_dir]
            have h2 := pow_le_pow_left₀ d0 hx 2
            rw [sq_abs] at h2
            refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
            rw [e1, mul_pow]; nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖x‖)]
          · rw [indicator_of_notMem hx, zero_mul]; exact zero_le
      _ = ∫⁻ y, ENNReal.ofReal (exp (1 / 4 * y ^ 2)) ∂gaussianReal 0 1 := by
          rw [← (unit_law he).map_eq, lintegral_map (by fun_prop) (by fun_prop)]
      _ = ENNReal.ofReal √2 := by
          rw [CoordNoise.lint_one (by norm_num), rpow_neg (by norm_num), ← sqrt_eq_rpow, ← sqrt_inv]; norm_num
  rw [P] at up
  have b0 : 0 < 1 - 2 * (d ^ 2 / 4) := by nlinarith
  -- `(1 - d²/2)^{-D/2} ≥ e^{D d²/4}`
  have lo : exp (Module.finrank ℝ E * d ^ 2 / 4) ≤ (1 - 2 * (d ^ 2 / 4)) ^ (-(Module.finrank ℝ E / 2 : ℝ)) := by
    rw [rpow_def_of_pos b0]
    refine exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos b0) (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))]
  rw [exp_neg, ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos (exp_pos _),
    ENNReal.le_div_iff_mul_le (.inl (by simp [exp_pos])) (.inl ENNReal.ofReal_ne_top)]
  exact (mul_le_mul_right (ENNReal.ofReal_le_ofReal lo) _).trans up

end RTS.RadiusCos
