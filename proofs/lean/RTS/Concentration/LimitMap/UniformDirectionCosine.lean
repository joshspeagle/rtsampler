import RTS.Dynamics.PolarGaussian.GaussianNormMoments
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# The cosine between a fixed vector and a uniform direction (paper: `hyp:L`)

For `u` uniform on the unit sphere of a space of dimension `D` and a unit vector `e`, every moment of `|u·e|` is of order
`D^{-p/2}` (`cos_moment`), and `P(u·e > 1/2) ≤ 4 e^{-D/16}` for `D ≥ 16` (`cos_tail`). Both follow from the independence of the
norm and the direction of a standard Gaussian vector.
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

/-- **The tail of the cosine.** -/
theorem cos_tail [Nontrivial E] (hD : 16 ≤ Module.finrank ℝ E) {e : E} (he : ‖e‖ = 1) :
    unif E {u | 1 / 2 < ⟪(u : E), e⟫} ≤ ENNReal.ofReal (4 * exp (-(Module.finrank ℝ E / 16 : ℝ))) := by
  obtain ⟨D, hD'⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D16 : 16 ≤ D := by rw [hD']; exact_mod_cast hD
  obtain ⟨u₀⟩ := dir_nonempty (E := E)
  have mA : MeasurableSet {u : Dir E | 1 / 2 < ⟪(u : E), e⟫} := by
    have : Measurable fun u : Dir E => ⟪(u : E), e⟫ := by fun_prop
    exact measurableSet_lt measurable_const this
  have mB : MeasurableSet {r : ℝ | D / 2 ≤ r ^ 2 ∧ 0 ≤ r} :=
    (measurableSet_le measurable_const (measurable_id.pow_const 2)).inter (measurableSet_le measurable_const measurable_id)
  have P := SphereMoments.polar u₀ (f := {u : Dir E | 1 / 2 < ⟪(u : E), e⟫}.indicator 1) (measurable_one.indicator mA)
    (g := {r : ℝ | D / 2 ≤ r ^ 2 ∧ 0 ≤ r}.indicator 1) (measurable_one.indicator mB)
  rw [lintegral_indicator_one mA] at P
  -- the norm is at least `√(D/2)` with probability one half
  have half : ENNReal.ofReal (1 / 2) ≤ ∫⁻ x : E, {r : ℝ | D / 2 ≤ r ^ 2 ∧ 0 ≤ r}.indicator (1 : ℝ → ℝ≥0∞) ‖x‖ ∂stdGaussian E :=
      by
    have mC : MeasurableSet {x : E | D / 2 ≤ ‖x‖ ^ 2} := measurableSet_le measurable_const (measurable_norm.pow_const 2)
    have e1 : ∀ x : E, {r : ℝ | D / 2 ≤ r ^ 2 ∧ 0 ≤ r}.indicator (1 : ℝ → ℝ≥0∞) ‖x‖ =
        {x : E | D / 2 ≤ ‖x‖ ^ 2}.indicator 1 x := by
      intro x; simp [indicator]
    simp only [e1]
    rw [lintegral_indicator_one mC]
    have i2 : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) := by
      simpa using (IsGaussian.memLp_id (stdGaussian E) (2 : ℕ) (by simp)).integrable_norm_pow (by norm_num)
    have i4 : Integrable (fun x : E => ‖x‖ ^ 4) (stdGaussian E) := by
      simpa using (IsGaussian.memLp_id (stdGaussian E) (4 : ℕ) (by simp)).integrable_norm_pow (by norm_num)
    obtain ⟨n2, n4⟩ := norm_moments (E := E)
    rw [← hD'] at n2 n4
    have ie : ∀ x : E, (‖x‖ ^ 2 - D) ^ 2 = ‖x‖ ^ 4 - 2 * D * ‖x‖ ^ 2 + D ^ 2 := fun x => by ring
    have iq : Integrable (fun x : E => (‖x‖ ^ 2 - D) ^ 2) (stdGaussian E) := by
      simp only [ie]; exact (i4.sub (i2.const_mul _)).add (integrable_const _)
    have v : ∫ x : E, (‖x‖ ^ 2 - D) ^ 2 ∂stdGaussian E = 2 * D := by
      simp only [ie]
      have s1 := integral_add (μ := stdGaussian E) (f := fun x : E => ‖x‖ ^ 4 - 2 * D * ‖x‖ ^ 2) (g := fun _ => D ^ 2)
        (i4.sub (i2.const_mul _)) (integrable_const _)
      have s2 := integral_sub (μ := stdGaussian E) (f := fun x : E => ‖x‖ ^ 4) (g := fun x : E => 2 * D * ‖x‖ ^ 2) i4
        (i2.const_mul _)
      rw [s1, s2, integral_const_mul, n2, n4]; simp; ring
    have ch := mul_meas_ge_le_integral_of_nonneg (μ := stdGaussian E) (ae_of_all _ fun x : E => sq_nonneg (‖x‖ ^ 2 - D)) iq
      ((D / 2) ^ 2)
    rw [v] at ch
    have sub : {x : E | D / 2 ≤ ‖x‖ ^ 2}ᶜ ⊆ {x : E | (D / 2) ^ 2 ≤ (‖x‖ ^ 2 - D) ^ 2} := fun x hx => by
      have : ‖x‖ ^ 2 < D / 2 := not_le.mp hx
      change (D / 2) ^ 2 ≤ (‖x‖ ^ 2 - D) ^ 2
      nlinarith
    have b1 : (stdGaussian E).real {x : E | D / 2 ≤ ‖x‖ ^ 2}ᶜ ≤ 1 / 2 := by
      refine (measureReal_mono sub).trans ?_
      have : 0 < (D / 2) ^ 2 := by positivity
      by_contra hc
      push Not at hc
      nlinarith [mul_lt_mul_of_pos_left hc this]
    have b2 := measureReal_compl (μ := stdGaussian E) mC
    rw [probReal_univ] at b2
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- a large cosine with a large norm is a large normal variable
  have big : ∫⁻ x : E, {u : Dir E | 1 / 2 < ⟪(u : E), e⟫}.indicator (1 : Dir E → ℝ≥0∞) (ProductStart.dir u₀ x) *
      {r : ℝ | D / 2 ≤ r ^ 2 ∧ 0 ≤ r}.indicator (1 : ℝ → ℝ≥0∞) ‖x‖ ∂stdGaussian E ≤ ENNReal.ofReal (exp (-(D / 16))) := by
    obtain ⟨s, hs⟩ : ∃ s, s = √(D / 2) / 2 := ⟨_, rfl⟩
    have s0 : 0 < s := by rw [hs]; positivity
    have s2 : s ^ 2 = D / 8 := by rw [hs, div_pow, sq_sqrt (by positivity)]; ring
    calc _ ≤ ∫⁻ x : E, ENNReal.ofReal (exp (-(s * s))) * ENNReal.ofReal (exp (s * ⟪x, e⟫)) ∂stdGaussian E := by
          refine lintegral_mono fun x => ?_
          by_cases h1 : ProductStart.dir u₀ x ∈ {u : Dir E | 1 / 2 < ⟪(u : E), e⟫}
          · by_cases h2 : ‖x‖ ∈ {r : ℝ | D / 2 ≤ r ^ 2 ∧ 0 ≤ r}
            · rw [indicator_of_mem h1, indicator_of_mem h2, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
              simp only [Pi.one_apply, mul_one]
              rw [← ENNReal.ofReal_one]
              refine ENNReal.ofReal_le_ofReal (one_le_exp ?_)
              have h1 : 1 / 2 < ⟪(ProductStart.dir u₀ x : E), e⟫ := h1
              have r1 : √(D / 2) ≤ ‖x‖ := (sqrt_le_left h2.2).mpr h2.1
              have e2 : ⟪x, e⟫ = ‖x‖ * ⟪(ProductStart.dir u₀ x : E), e⟫ := by
                rw [← real_inner_smul_left, norm_smul_dir]
              have : s ≤ ⟪x, e⟫ := by
                rw [e2, hs]
                have := sqrt_nonneg (D / 2)
                nlinarith
              nlinarith
            · rw [indicator_of_notMem h2, mul_zero]; exact zero_le
          · rw [indicator_of_notMem h1, zero_mul]; exact zero_le
      _ = ENNReal.ofReal (exp (-(s * s))) * ∫⁻ x : E, ENNReal.ofReal (exp (s * ⟪x, e⟫)) ∂stdGaussian E :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (exp (-(s * s))) * ENNReal.ofReal (exp (s ^ 2 / 2)) := by
          congr 1
          have L := (unit_law (E := E) he).map_eq
          have a1 : ∫⁻ x : E, ENNReal.ofReal (exp (s * ⟪x, e⟫)) ∂stdGaussian E =
              ∫⁻ y, ENNReal.ofReal (exp (s * y)) ∂gaussianReal 0 1 := by
            rw [← L, lintegral_map (by fun_prop) (by fun_prop)]
          rw [a1, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal s)
              (ae_of_all _ fun y => (exp_pos _).le)]
          congr 1
          have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) s
          simp only [mgf, id] at this
          rw [this]; congr 1; norm_num
      _ = _ := by
          rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
          congr 2
          rw [show s * s = s ^ 2 by ring, s2]; ring
  have key : unif E {u | 1 / 2 < ⟪(u : E), e⟫} * ENNReal.ofReal (1 / 2) ≤ ENNReal.ofReal (exp (-(D / 16))) := by
    refine le_trans ?_ (P.symm.le.trans big)
    gcongr
  have two : ENNReal.ofReal (1 / 2) * ENNReal.ofReal 2 = 1 := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one]; congr 1; norm_num
  rw [← hD']
  calc unif E {u | 1 / 2 < ⟪(u : E), e⟫} = unif E {u | 1 / 2 < ⟪(u : E), e⟫} * ENNReal.ofReal (1 / 2) * ENNReal.ofReal 2 := by
        rw [mul_assoc, two, mul_one]
    _ ≤ ENNReal.ofReal (exp (-(D / 16))) * ENNReal.ofReal 2 := by gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (exp_pos _).le]
        exact ENNReal.ofReal_le_ofReal (by nlinarith [exp_pos (-(D / 16))])

end RTS.RadiusCos
