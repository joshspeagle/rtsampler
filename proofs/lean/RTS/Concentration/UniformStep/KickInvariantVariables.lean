import RTS.Concentration.UniformStep.KickCoefficients
import RTS.Concentration.UniformStep.NearConstantVariables
import RTS.Concentration.FixedStep.NoisyStepMoments
import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments

/-!
# The exact kick in invariant variables, and the Gaussian moments that enter one step
(`lem:unif-step`, used for `thm:uniform`)
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.DstarMoments

open Sampler NoisyStep NoiseMoments DstarSmooth DstarNear StepMoments

section kick
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any component of the direction after a kick by `W`. -/
theorem inner_KK (v W : E) (u : Dir E) : ⟪v, (KK W u : E)⟫ =
    ⟪v, (u : E)⟫ * At ⟪(u : E), W⟫ (‖W‖ ^ 2) + ⟪v, W⟫ * Bt ⟪(u : E), W⟫ (‖W‖ ^ 2) := by
  rcases eq_or_ne W 0 with rfl | hW
  · rw [KK_zero, inner_zero_right, inner_zero_right, norm_zero]
    simp [At, Zt]
  have d0 : 0 < ‖W‖ := norm_pos_iff.mpr hW
  have x0 : 0 < ‖W‖ ^ 2 := by positivity
  have hs : √(‖W‖ ^ 2) = ‖W‖ := sqrt_sq d0.le
  have e : (KK W u : E) = kick ‖W‖ (‖W‖⁻¹ • W) (u : E) := rfl
  have hZ : Z ‖W‖ (‖W‖⁻¹ • W) (u : E) = Zt ⟪(u : E), W⟫ (‖W‖ ^ 2) := by
    rw [Z, Zt, S_one x0, S_two x0, LyapunovStep.a1, LyapunovStep.a2, hs, inner_smul_right]
    field_simp; ring
  rw [e, kick, hZ, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right, At, Bt,
    S_one x0, S_two x0, LyapunovStep.a1, LyapunovStep.a2, hs]
  field_simp

end kick

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem mom_of_exp {Y : E → ℝ} (mY : Measurable Y) {B : ℝ} (B0 : 0 ≤ B)
    (h : ∫⁻ ζ, ENNReal.ofReal (exp |Y ζ|) ∂stdGaussian E ≤ ENNReal.ofReal B) (j : ℕ) :
    Integrable (fun ζ => Y ζ ^ (2 * j)) (stdGaussian E) ∧ ∫ ζ, Y ζ ^ (2 * j) ∂stdGaussian E ≤ (2 * j)! * B := by
  have f0 : ∀ ζ, 0 ≤ Y ζ ^ (2 * j) := fun ζ => by rw [pow_mul]; positivity
  have key : ∫⁻ ζ, ENNReal.ofReal (Y ζ ^ (2 * j)) ∂stdGaussian E ≤ ENNReal.ofReal ((2 * j)! * B) := by
    calc _ ≤ ∫⁻ ζ, ENNReal.ofReal ((2 * j)! : ℝ) * ENNReal.ofReal (exp |Y ζ|) ∂stdGaussian E := by
          refine lintegral_mono fun ζ => ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := pow_le_exp (Y ζ) (2 * j)
          rwa [pow_mul, sq_abs, ← pow_mul] at this
      _ = ENNReal.ofReal ((2 * j)! : ℝ) * ∫⁻ ζ, ENNReal.ofReal (exp |Y ζ|) ∂stdGaussian E :=
          lintegral_const_mul _ (by fun_prop)
      _ ≤ _ := by rw [ENNReal.ofReal_mul (by positivity)]; gcongr
  have hi : Integrable (fun ζ => Y ζ ^ (2 * j)) (stdGaussian E) :=
    ⟨(mY.pow_const _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall f0)).mpr
      (key.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall f0)] at key
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp key

noncomputable def MM (j : ℕ) : ℝ := (2 * j)! * (2 * exp 4)

theorem MM_nonneg (j : ℕ) : 0 ≤ MM j := by unfold MM; positivity

theorem inner_pow (h16 : 16 ≤ Module.finrank ℝ E) {v : E} (hv : ‖v‖ ≤ 1) (j : ℕ) :
    Integrable (fun ζ => ⟪v, ζ⟫ ^ (2 * j)) (stdGaussian E) ∧ ∫ ζ, ⟪v, ζ⟫ ^ (2 * j) ∂stdGaussian E ≤ MM j := by
  refine mom_of_exp (by fun_prop) (by positivity) ?_ j
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨w, hw, hl⟩ : ∃ w : E, ‖w‖ = 1 ∧ ∀ ζ, |⟪v, ζ⟫| ≤ |⟪w, ζ⟫| := by
    rcases eq_or_ne v 0 with rfl | h
    · obtain ⟨w, hw⟩ := exists_norm_eq E (zero_le_one' ℝ)
      exact ⟨w, hw, fun ζ => by simp⟩
    · have n0 : 0 < ‖v‖ := norm_pos_iff.mpr h
      refine ⟨‖v‖⁻¹ • v, by simp [norm_smul, h], fun ζ => ?_⟩
      rw [inner_smul_left, conj_trivial, abs_mul, abs_of_pos (inv_pos.mpr n0)]
      exact le_mul_of_one_le_left (abs_nonneg _) ((one_le_inv₀ n0).mpr hv)
  refine (lintegral_mono fun ζ => ?_).trans (exp_abs_inner hw)
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (hl ζ))

theorem Yn_pow {d : ℝ} (hd : 0 ≤ d) (hD : d ^ 2 = Module.finrank ℝ E) (h16 : 16 ≤ Module.finrank ℝ E) (j : ℕ) :
    Integrable (fun ζ : E => StepNoise.Yn d ζ ^ (2 * j)) (stdGaussian E) ∧
      ∫ ζ : E, StepNoise.Yn d ζ ^ (2 * j) ∂stdGaussian E ≤ MM j := by
  refine mom_of_exp (measurable_Yn d) (by positivity) ?_ j
  have hY := exp_abs_sq h16
  have e : √(Module.finrank ℝ E) = d := by rw [← hD]; exact sqrt_sq hd
  rw [e, ← hD] at hY
  exact hY

/-- The size of the noise in one kick or refresh. -/
noncomputable def GG (d : ℝ) (u v w ζ : E) : ℝ := ⟪u, ζ⟫ ^ 2 + ⟪v, ζ⟫ ^ 2 + ⟪w, ζ⟫ ^ 2 + StepNoise.Yn d ζ ^ 2
noncomputable def MG (j : ℕ) : ℝ := 4 ^ j * (4 * MM j)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem GG_nonneg (d : ℝ) (u v w ζ : E) : 0 ≤ GG d u v w ζ := by unfold GG; positivity

omit [FiniteDimensional ℝ E] in
theorem measurable_GG (d : ℝ) (u v w : E) : Measurable (GG d u v w) := by
  have := measurable_Yn (E := E) d
  unfold GG; fun_prop

theorem GG_mom {d : ℝ} (hd : 0 ≤ d) (hD : d ^ 2 = Module.finrank ℝ E) (h16 : 16 ≤ Module.finrank ℝ E) {u v w : E}
    (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hw : ‖w‖ ≤ 1) (j : ℕ) : Integrable (fun ζ => GG d u v w ζ ^ j) (stdGaussian E) ∧
      ∫ ζ, GG d u v w ζ ^ j ∂stdGaussian E ≤ MG j := by
  obtain ⟨i1, m1⟩ := inner_pow h16 hu j
  obtain ⟨i2, m2⟩ := inner_pow h16 hv j
  obtain ⟨i3, m3⟩ := inner_pow h16 hw j
  obtain ⟨i4, m4⟩ := Yn_pow hd hD h16 j
  have i12 : Integrable (fun ζ => ⟪u, ζ⟫ ^ (2 * j) + ⟪v, ζ⟫ ^ (2 * j)) (stdGaussian E) := i1.add i2
  have i123 : Integrable (fun ζ => ⟪u, ζ⟫ ^ (2 * j) + ⟪v, ζ⟫ ^ (2 * j) + ⟪w, ζ⟫ ^ (2 * j)) (stdGaussian E) := i12.add i3
  have i1234 : Integrable (fun ζ => ⟪u, ζ⟫ ^ (2 * j) + ⟪v, ζ⟫ ^ (2 * j) + ⟪w, ζ⟫ ^ (2 * j) +
    StepNoise.Yn d ζ ^ (2 * j)) (stdGaussian E) := i123.add i4
  have pt : ∀ ζ, GG d u v w ζ ^ j ≤ 4 ^ j * (⟪u, ζ⟫ ^ (2 * j) + ⟪v, ζ⟫ ^ (2 * j) + ⟪w, ζ⟫ ^ (2 * j) +
      StepNoise.Yn d ζ ^ (2 * j)) := fun ζ => by
    simp only [pow_mul, GG]
    have k : ∀ z : ℝ, 0 ≤ z → ⟪u, ζ⟫ ^ 2 ≤ z → ⟪v, ζ⟫ ^ 2 ≤ z → ⟪w, ζ⟫ ^ 2 ≤ z → StepNoise.Yn d ζ ^ 2 ≤ z →
        (⟪u, ζ⟫ ^ 2 + ⟪v, ζ⟫ ^ 2 + ⟪w, ζ⟫ ^ 2 + StepNoise.Yn d ζ ^ 2) ^ j ≤ 4 ^ j * z ^ j := fun z hz a b c e => by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) j
    have p1 : 0 ≤ (⟪u, ζ⟫ ^ 2) ^ j := by positivity
    have p2 : 0 ≤ (⟪v, ζ⟫ ^ 2) ^ j := by positivity
    have p3 : 0 ≤ (⟪w, ζ⟫ ^ 2) ^ j := by positivity
    have p4 : 0 ≤ (StepNoise.Yn d ζ ^ 2) ^ j := by positivity
    have q : (0 : ℝ) < 4 ^ j := by positivity
    have a0 : 0 ≤ ⟪u, ζ⟫ ^ 2 := sq_nonneg _
    generalize ⟪u, ζ⟫ ^ 2 = a at *
    generalize ⟪v, ζ⟫ ^ 2 = b at *
    generalize ⟪w, ζ⟫ ^ 2 = c at *
    generalize StepNoise.Yn d ζ ^ 2 = e at *
    obtain ⟨z, hz⟩ : ∃ z, z = max a (max b (max c e)) := ⟨_, rfl⟩
    have cz : z = a ∨ z = b ∨ z = c ∨ z = e := by
      rw [hz]
      rcases max_choice a (max b (max c e)) with h | h
      · exact .inl h
      rw [h]
      rcases max_choice b (max c e) with h | h
      · exact .inr (.inl h)
      rw [h]
      rcases max_choice c e with h | h
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr h))
    have z0 : 0 ≤ z := a0.trans (hz ▸ le_max_left a (max b (max c e)))
    refine (k z z0 (by simp [hz]) (by simp [hz]) (by simp [hz]) (by simp [hz])).trans ?_
    gcongr
    rcases cz with h | h | h | h <;> rw [h] <;> linarith
  have i0 : Integrable (fun ζ => GG d u v w ζ ^ j) (stdGaussian E) := by
    refine (i1234.const_mul (4 ^ j)).mono' ((measurable_GG d u v w).pow_const j).aestronglyMeasurable (.of_forall fun ζ => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (GG_nonneg _ _ _ _ _) _)]; exact pt ζ
  refine ⟨i0, (integral_mono i0 (i1234.const_mul (4 ^ j)) pt).trans ?_⟩
  rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2, MG]
  gcongr
  linarith

theorem mean_inner (v : E) : Integrable (fun ζ => ⟪v, ζ⟫) (stdGaussian E) ∧ ∫ ζ, ⟪v, ζ⟫ ∂stdGaussian E = 0 :=
  ⟨((ChiMoments.integrable_norm (E := E) 1).const_mul ‖v‖).mono' (by fun_prop) (.of_forall fun ζ => by
    rw [pow_one, Real.norm_eq_abs]; exact abs_real_inner_le_norm v ζ), integral_strongDual_stdGaussian (innerSL ℝ v)⟩

theorem mean_sq {d : ℝ} (hD : d ^ 2 = Module.finrank ℝ E) (h16 : 16 ≤ Module.finrank ℝ E) :
    Integrable (fun ζ : E => ‖ζ‖ ^ 2 - d ^ 2) (stdGaussian E) ∧ ∫ ζ : E, (‖ζ‖ ^ 2 - d ^ 2) ∂stdGaussian E = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨u, hu⟩ := exists_norm_eq E (zero_le_one' ℝ)
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℝ E = n + 1 := ⟨Module.finrank ℝ E - 1, by omega⟩
  have i2 := ChiMoments.integrable_norm (E := E) 2
  have h1 := (ChiMoments.across hn hu).1
  have h2 := ChiMoments.along hn hu
  rw [integral_sub i2 (ChiMoments.integrable_inner_sq u), h2] at h1
  refine ⟨i2.sub (integrable_const _), ?_⟩
  rw [integral_sub i2 (integrable_const _), hD, hn]
  simp only [integral_const, probReal_univ, one_smul]
  push_cast; linarith

end RTS.DstarMoments
