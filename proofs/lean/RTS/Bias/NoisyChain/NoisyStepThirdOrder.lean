import RTS.Bias.NoisyChain.NoisyStepMeanWeight
import RTS.Bias.RadialTargets.NoisyTrajectoryBounds
import RTS.Bias.RadialTargets.BiasSourceTerm
import RTS.Bias.AveragedStep.NoiseSource
import RTS.Bias.Shadow.ShadowEnergyThirdOrder

/-!
# The mean weight of one noisy step to third order (paper: `thm:averaged`(ii), `res:state-noise`(i))

On bounded sets the mean weight of a DKD step of size `t` with the noise level `σ` and the score factor `1 + τ` is
`1 - t³ F₃ + (c σ² t³ / 12 - t τ) u·s + O(t⁴)` for `τ = O(t²)` (`one_local`). The noise level may depend on the position. The step evaluates it at the
midpoint, and the derivative of `σ²` does not enter (`state_local`). The noise term is `AvgSource.inv_word`, read backwards in time (`dens_link`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.BiasOne

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasKernel BiasTame AvgKick AvgGauss BiasPath

theorem exp2 (x : ℝ) : |exp (-x) - 1 + x| ≤ |x| ^ 2 * exp |x| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-x : ℝ) : ℂ) 2
  have e : Complex.exp ((-x : ℝ) : ℂ) - ∑ k ∈ Finset.range 2, ((-x : ℝ) : ℂ) ^ k / k.factorial = ((exp (-x) - 1 + x : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast; ring
  rw [e, Complex.norm_real, Complex.norm_real, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

section flips

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem ZK_flip (w : E) (u : Dir E) : ZK (-w) (-u) = ZK w u := by
  simp [ZK, Z, inner_neg_left, inner_neg_right]

theorem KK_flip (w : E) (u : Dir E) : KK (-w) (-u) = -KK w u := by rw [KK_neg_left, neg_neg]

end flips

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- The averaged density of one DKD step at the reversed velocity is `e^{-L}` times the mean weight. -/
theorem dens_link (c σ t : ℝ) (z : Phase E) : AvgStep.dens c σ (scr L) (AvgStep.dkd t) (AvgSource.rho0 L) (Sampler.flip z) =
    exp (-L z.1) * ∫ ζ, exp (-e1 L t z (c • (scr L (z.1 + (t / 2) • (z.2 : E)) + σ • ζ))) ∂stdGaussian E := by
  obtain ⟨x, u⟩ := z
  have h := AvgGauss.integral_neg fun ζ : E => exp (-e1 L t (x, u) (c • (scr L (x + (t / 2) • (u : E)) + σ • ζ)))
  change _ = exp (-L x) * ∫ ζ, exp (-e1 L t (x, u) (c • (scr L (x + (t / 2) • (u : E)) + σ • ζ))) ∂stdGaussian E
  rw [← h, ← integral_const_mul]
  simp only [AvgStep.dens, AvgStep.dkd, DKD, List.map, List.foldl, AvgStep.trf_drift, AvgStep.trf_kick, AvgStep.mkD, Sampler.flip, AvgSource.rho0]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  have eu : ((-u : Dir E) : E) = -(u : E) := rfl
  have ey : x - (t / 2) • ((-u : Dir E) : E) = x + (t / 2) • (u : E) := by rw [eu]; module
  simp only [ey]
  obtain ⟨y, hy⟩ : ∃ y, y = x + (t / 2) • (u : E) := ⟨_, rfl⟩
  rw [← hy]
  have ew : -(t * c) • scr L y + (t * c * (σ * 1)) • ζ = -(t • (c • (scr L y + σ • -ζ))) := by module
  rw [ew, KK_flip, AvgExpand.jac, ZK_flip, ← exp_add, ← exp_add]
  congr 1
  have ek : ∀ v : Dir E, y - (t / 2) • ((-v : Dir E) : E) = y + (t / 2) • (v : E) := fun v => by
    rw [show ((-v : Dir E) : E) = -(v : E) from rfl]; module
  simp only [e1, ek, ← hy]
  ring

theorem mE_link (t τ σ : ℝ) (z : Phase E) :
    AvgStep.dens (nn⁻¹ * (1 + τ)) σ (scr L) (AvgStep.dkd t) (fun z : Phase E => exp (-L z.1)) (Sampler.flip z) =
    exp (-L z.1) * mE L t τ σ z := dens_link _ _ _ _

theorem mE_neg (t τ σ : ℝ) (z : Phase E) : mE L t τ (-σ) z = mE L t τ σ z := by
  have h := AvgGauss.integral_neg fun ζ : E => exp (-e1 L t z ((nn⁻¹ * (1 + τ)) • (scr L (z.1 + (t / 2) • (z.2 : E)) + σ • ζ)))
  rw [mE, mE, ← h]
  refine integral_congr_ae (.of_forall fun ζ => ?_)
  simp only [neg_smul, smul_neg]

theorem mE_abs (t τ σ : ℝ) (z : Phase E) : mE L t τ |σ| z = mE L t τ σ z := by
  rcases abs_choice σ with h | h <;> rw [h]
  exact mE_neg t τ σ z

theorem mE_zero (t : ℝ) (z : Phase E) : mE L t 0 0 z = exp (-(L (st (fld (scr L)) (DKD t) z).1 - L z.1 + nn * lt (fld (scr L)) (DKD t) z)) := by
  rw [e1_st, mE]
  have e : ∀ ζ : E, exp (-e1 L t z ((nn⁻¹ * (1 + 0)) • (scr L (z.1 + (t / 2) • (z.2 : E)) + (0 : ℝ) • ζ))) =
      exp (-e1 L t z (fld (scr L) (z.1 + (t / 2) • (z.2 : E)))) := fun ζ => by rw [zero_smul, add_zero, add_zero, mul_one, fld]
  simp only [e, integral_const, probReal_univ, one_smul]

theorem exp_L_bdd (h : Tame L m b M Γ γ) (R : ℝ) : ∃ P, 0 ≤ P ∧ ∀ x : E, ‖x‖ ≤ R → exp (L x) ≤ P := by
  obtain ⟨P, hP⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn (f := fun x => exp (L x)) h.smooth.continuous.rexp.continuousOn
  refine ⟨|P|, abs_nonneg _, fun x hx => ?_⟩
  have := hP x (by rwa [Metric.mem_closedBall, dist_zero_right])
  rw [Real.norm_of_nonneg (exp_pos _).le] at this
  exact this.trans (le_abs_self P)

/-- The noise and the factor `1 + τ` change the mean weight by `(c σ² t³ / 12 - t τ) u·s`, up to `O(t⁴ + |τ| t²)`. -/
theorem noise_local (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (R Sg : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (z : Phase E) (t τ σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ t → t ≤ 1 → |τ| ≤ 1 → |σ| ≤ Sg →
      |mE L t τ σ z - mE L t 0 0 z - (nn⁻¹ * σ ^ 2 * t ^ 3 / 12 - t * τ) * ⟪scr L z.1, (z.2 : E)⟫| ≤ C * (t ^ 4 + |τ| * t ^ 2) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hL : ContDiff ℝ 5 L := h.smooth.of_le (by norm_num)
  obtain ⟨D, H⟩ := AvgSource.inv_word hL hD (AvgStep.dkd 1) (AvgWord.inv_base hL)
  obtain ⟨C, C0, hC⟩ := H.near R Sg
  obtain ⟨C', C0', hC'⟩ := AvgSource.fam_eta H.fam R
  obtain ⟨P, P0, hP⟩ := exp_L_bdd h R
  have hk : ksum (AvgSource.sub (AvgStep.dkd 1)) = 1 := by simp [AvgSource.sub, AvgStep.dkd, DKD, ksum]
  refine ⟨P * (C * Sg ^ 2 + C'), by positivity, fun z t τ σ hz t0 t1 hτ hσ => ?_⟩
  have Sg0 : 0 ≤ Sg := (abs_nonneg σ).trans hσ
  have hz' : ‖(Sampler.flip z).1‖ ≤ R := hz
  have k1 := hC (Sampler.flip z) t τ |σ| hz' t0 t1 hτ (abs_nonneg _) hσ
  have k2 := hC (Sampler.flip z) t 0 0 hz' t0 t1 (by simp) le_rfl Sg0
  have k4 := hC' (Sampler.flip z).1 (Sampler.flip z).2 t τ hz' (by rwa [abs_of_nonneg t0]) hτ
  simp only [AvgSource.sw_dkd] at k1 k2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero] at k2
  have k3 := sub_eq_zero.mp (abs_nonpos_iff.mp k2)
  have k3' : AvgStep.dens nn⁻¹ 0 (scr L) (AvgStep.dkd t) (fun z : Phase E => exp (-L z.1)) (Sampler.flip z) = exp (-L z.1) * mE L t 0 0 z := by
    rw [← mE_link, add_zero, mul_one]
  rw [mul_one, k3'] at k3
  rw [mE_link, mE_abs, sub_zero, AvgSource.kap_dkd, sq_abs, zero_add] at k1
  rw [← k3, hk, zero_add, mul_one] at k4
  have es : AvgWord.src L (Sampler.flip z).1 (Sampler.flip z).2 = -(⟪scr L z.1, (z.2 : E)⟫ * exp (-L z.1)) := by
    change ⟪scr L z.1, ((-z.2 : Dir E) : E)⟫ * exp (-L z.1) = _
    rw [show ((-z.2 : Dir E) : E) = -(z.2 : E) from rfl, inner_neg_right]; ring
  rw [es] at k1 k4
  obtain ⟨d, hd⟩ : ∃ d, d = D (((Sampler.flip z).1, ((Sampler.flip z).2 : E)), (t, τ)) := ⟨_, rfl⟩
  rw [← hd] at k1 k4
  obtain ⟨i, hi⟩ : ∃ i, i = ⟪scr L z.1, (z.2 : E)⟫ := ⟨_, rfl⟩
  rw [← hi] at k1 k4 ⊢
  have ee : exp (L z.1) * exp (-L z.1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have e : mE L t τ σ z - mE L t 0 0 z - (nn⁻¹ * σ ^ 2 * t ^ 3 / 12 - t * τ) * i =
      exp (L z.1) * ((exp (-L z.1) * mE L t τ σ z - d + nn⁻¹ * σ ^ 2 * t ^ 3 * (1 / 12) * -(i * exp (-L z.1))) +
        (d - exp (-L z.1) * mE L t 0 0 z - t * (τ * -(i * exp (-L z.1))))) := by
    linear_combination (-(mE L t τ σ z - mE L t 0 0 z - (nn⁻¹ * σ ^ 2 * t ^ 3 / 12 - t * τ) * i)) * ee
  rw [e, abs_mul, abs_of_pos (exp_pos _)]
  have t2 : |t| ^ 2 = t ^ 2 := sq_abs t
  rw [t2] at k4
  have q : |(exp (-L z.1) * mE L t τ σ z - d + nn⁻¹ * σ ^ 2 * t ^ 3 * (1 / 12) * -(i * exp (-L z.1))) +
      (d - exp (-L z.1) * mE L t 0 0 z - t * (τ * -(i * exp (-L z.1))))| ≤ (C * Sg ^ 2 + C') * (t ^ 4 + |τ| * t ^ 2) := by
    refine (abs_add_le _ _).trans ((add_le_add k1 k4).trans ?_)
    have s2 : σ ^ 2 ≤ Sg ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
    have a0 := abs_nonneg τ
    have t3 : t ^ 3 ≤ t ^ 2 := pow_le_pow_of_le_one t0 t1 (by norm_num)
    have p1 : C * σ ^ 2 * t ^ 3 * (t + |τ|) ≤ C * Sg ^ 2 * (t ^ 4 + |τ| * t ^ 2) := by
      calc C * σ ^ 2 * t ^ 3 * (t + |τ|) = C * σ ^ 2 * (t ^ 4 + |τ| * t ^ 3) := by ring
        _ ≤ C * Sg ^ 2 * (t ^ 4 + |τ| * t ^ 2) := by gcongr
    have p2 : 0 ≤ C' * t ^ 4 := by positivity
    calc _ ≤ C * Sg ^ 2 * (t ^ 4 + |τ| * t ^ 2) + C' * |τ| * t ^ 2 := add_le_add p1 le_rfl
      _ ≤ C * Sg ^ 2 * (t ^ 4 + |τ| * t ^ 2) + (C' * |τ| * t ^ 2 + C' * t ^ 4) := by linarith
      _ = _ := by ring
  calc _ ≤ P * ((C * Sg ^ 2 + C') * (t ^ 4 + |τ| * t ^ 2)) := mul_le_mul (hP z.1 hz) q (abs_nonneg _) P0
    _ = _ := by ring

theorem F3_cont (h : Tame L m b M Γ γ) : Continuous (ShadowThird.F3 L) := by
  have hs : ContDiff ℝ 2 (scr L) := contDiff_score h.smooth (by norm_num)
  have e : ShadowThird.F3 L = fun z : Phase E => ShadowWord.alpha (DKD 1) * q11 (scr L) z.1 z.2 +
      (ShadowWord.alpha (DKD 1) - ShadowWord.beta (DKD 1)) * q12 (scr L) z.1 z.2 - ShadowWord.beta (DKD 1) * q22 (scr L) z.1 z.2 :=
    funext fun z => (ShadowThird.F3_eq h.smooth z).symm
  rw [e]
  exact (((c_q11 hs).const_mul _).add ((c_q12 hs).const_mul _)).sub ((c_q22 hs).const_mul _)

theorem phase_bdd {f : Phase E → ℝ} (cf : Continuous f) (R : ℝ) : ∃ B, 0 ≤ B ∧ ∀ z : Phase E, ‖z.1‖ ≤ R → |f z| ≤ B := by
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : E) R).prod (isCompact_univ (X := Dir E))).exists_bound_of_continuousOn cf.continuousOn
  exact ⟨|B|, abs_nonneg _, fun z hz => (hB z ⟨by rwa [Metric.mem_closedBall, dist_zero_right], mem_univ _⟩).trans (le_abs_self B)⟩

/-- The clean step. -/
theorem clean_local (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (R : ℝ) : ∃ C, 0 ≤ C ∧
    ∀ (z : Phase E) (t : ℝ), ‖z.1‖ ≤ R → 0 ≤ t → t ≤ 1 → |mE L t 0 0 z - 1 + t ^ 3 * ShadowThird.F3 L z| ≤ C * t ^ 4 := by
  obtain ⟨C, C0, hC⟩ := ShadowThird.energy_DKD_third h.smooth hD ((isCompact_closedBall (0 : E) R).prod (isCompact_univ (X := Dir E)))
  obtain ⟨B, B0, hB⟩ := phase_bdd (F3_cont h) R
  refine ⟨(B + C) ^ 2 * exp (B + C) + C, by positivity, fun z t hz t0 t1 => ?_⟩
  have k := hC t (by rwa [abs_of_nonneg t0]) z ⟨by rwa [Metric.mem_closedBall, dist_zero_right], mem_univ _⟩
  rw [ShadowThird.defect_rho0, abs_of_nonneg t0] at k
  rw [mE_zero]
  obtain ⟨w, hw⟩ : ∃ w, w = L (st (fld (scr L)) (DKD t) z).1 - L z.1 + nn * lt (fld (scr L)) (DKD t) z := ⟨_, rfl⟩
  rw [← hw] at k ⊢
  have t43 : t ^ 4 ≤ t ^ 3 := pow_le_pow_of_le_one t0 t1 (by norm_num)
  have t30 : 0 ≤ t ^ 3 := by positivity
  have wb : |w| ≤ t ^ 3 * (B + C) := by
    have e : w = (w - t ^ 3 * ShadowThird.F3 L z) + t ^ 3 * ShadowThird.F3 L z := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg t30]
    have := mul_le_mul_of_nonneg_left (hB z hz) t30
    have := mul_le_mul_of_nonneg_left t43 C0
    linarith
  have t31 : t ^ 3 ≤ 1 := pow_le_one₀ t0 t1
  have wb1 : |w| ≤ B + C := wb.trans (mul_le_of_le_one_left (by positivity) t31)
  have t64 : t ^ 6 ≤ t ^ 4 := pow_le_pow_of_le_one t0 t1 (by norm_num)
  have p := exp2 w
  have p2 : |w| ^ 2 * exp |w| ≤ (B + C) ^ 2 * exp (B + C) * t ^ 4 := by
    calc |w| ^ 2 * exp |w| ≤ (t ^ 3 * (B + C)) ^ 2 * exp (B + C) := by gcongr
      _ = (B + C) ^ 2 * exp (B + C) * t ^ 6 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left t64 (by positivity)
  have e : exp (-w) - 1 + t ^ 3 * ShadowThird.F3 L z = (exp (-w) - 1 + w) - (w - t ^ 3 * ShadowThird.F3 L z) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have := p.trans p2
  linarith

/-- **The mean weight of one noisy step to third order.** -/
theorem one_local (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (R Sg : ℝ) {X : ℝ} (X0 : 0 ≤ X) : ∃ C, 0 ≤ C ∧
    ∀ (z : Phase E) (t τ σ : ℝ), ‖z.1‖ ≤ R → 0 ≤ t → t ≤ 1 → |τ| ≤ 1 → |τ| ≤ X * t ^ 2 → |σ| ≤ Sg →
      |mE L t τ σ z - 1 - (-(t ^ 3 * ShadowThird.F3 L z) + (nn⁻¹ * σ ^ 2 * t ^ 3 / 12 - t * τ) * ⟪scr L z.1, (z.2 : E)⟫)| ≤ C * t ^ 4 := by
  obtain ⟨C, C0, hC⟩ := noise_local h hD R Sg
  obtain ⟨C', C0', hC'⟩ := clean_local h hD R
  refine ⟨C * (1 + X) + C', by positivity, fun z t τ σ hz t0 t1 hτ hX hσ => ?_⟩
  have k1 := hC z t τ σ hz t0 t1 hτ hσ
  have k2 := hC' z t hz t0 t1
  obtain ⟨i, hi⟩ : ∃ i, i = (nn⁻¹ * σ ^ 2 * t ^ 3 / 12 - t * τ) * ⟪scr L z.1, (z.2 : E)⟫ := ⟨_, rfl⟩
  rw [← hi] at k1 ⊢
  have e : mE L t τ σ z - 1 - (-(t ^ 3 * ShadowThird.F3 L z) + i) = (mE L t τ σ z - mE L t 0 0 z - i) + (mE L t 0 0 z - 1 + t ^ 3 * ShadowThird.F3 L z) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add k1 k2).trans ?_)
  have : |τ| * t ^ 2 ≤ X * t ^ 4 := by
    calc _ ≤ X * t ^ 2 * t ^ 2 := by gcongr
      _ = _ := by ring
  calc _ ≤ C * (t ^ 4 + X * t ^ 4) + C' * t ^ 4 := by gcongr
    _ = _ := by ring

/-- The rate of the mean weight at `z` for the noise level `sg` and the score factor `1 + χ t²`. -/
noncomputable def rate (L : E → ℝ) (sg : E → ℝ) (χ : ℝ) (z : Phase E) : ℝ :=
  -ShadowThird.F3 L z + (nn⁻¹ / 12 * sg z.1 ^ 2 - χ) * ⟪scr L z.1, (z.2 : E)⟫

/-- **A noise level that depends on the position** (`res:state-noise`(i)). Only the value of `σ²` at the start enters, and no derivative of `σ²`. -/
theorem state_local (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (R : ℝ) {sb Ls X : ℝ} (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (X0 : 0 ≤ X) :
    ∃ C, 0 ≤ C ∧ ∀ sg : E → ℝ, Lev sg sb Ls → ∀ χ, |χ| ≤ X → ∀ (z : Phase E) (t : ℝ), ‖z.1‖ ≤ R → 0 ≤ t → t ≤ 1 → X * t ^ 2 ≤ 1 →
      |mE L t (χ * t ^ 2) (sg (z.1 + (t / 2) • (z.2 : E))) z - 1 - t ^ 3 * rate L sg χ z| ≤ C * t ^ 4 := by
  obtain ⟨C, C0, hC⟩ := one_local h hD R sb X0
  have ci : Continuous fun z : Phase E => ⟪scr L z.1, (z.2 : E)⟫ :=
    (h.contScr.continuous.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd)
  obtain ⟨B, B0, hB⟩ := phase_bdd ci R
  obtain ⟨c0, cp, c1, cc⟩ := cod_facts (E := E) hD
  refine ⟨C + sb * Ls * B, by positivity, fun sg hs χ hχ z t hz t0 t1 ht => ?_⟩
  have t2 : 0 ≤ t ^ 2 := by positivity
  have τX : |χ * t ^ 2| ≤ X * t ^ 2 := by rw [abs_mul, abs_of_nonneg t2]; exact mul_le_mul_of_nonneg_right hχ t2
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = sg (z.1 + (t / 2) • (z.2 : E)) := ⟨_, rfl⟩
  have k := hC z t (χ * t ^ 2) σ hz t0 t1 (τX.trans ht) τX (by rw [hσ]; exact hs.bd _)
  rw [← hσ]
  have k' := hB z hz
  obtain ⟨i, hi⟩ : ∃ i, i = ⟪scr L z.1, (z.2 : E)⟫ := ⟨_, rfl⟩
  rw [rate]
  simp only [← hi] at k k' ⊢
  have ds : |σ - sg z.1| ≤ Ls * (t / 2) := by
    rw [hσ]
    refine (hs.lip _ _).trans (le_of_eq ?_)
    rw [add_sub_cancel_left, norm_smul, norm_dir, mul_one, Real.norm_of_nonneg (by positivity)]
  have ds2 : |σ ^ 2 - sg z.1 ^ 2| ≤ sb * Ls * t := by
    rw [sq_sub_sq, abs_mul]
    have h1 : |σ + sg z.1| ≤ sb + sb := (abs_add_le _ _).trans (add_le_add (by rw [hσ]; exact hs.bd _) (hs.bd _))
    calc _ ≤ (sb + sb) * (Ls * (t / 2)) := mul_le_mul h1 ds (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have e : mE L t (χ * t ^ 2) σ z - 1 - t ^ 3 * (-ShadowThird.F3 L z + (nn⁻¹ / 12 * sg z.1 ^ 2 - χ) * i) =
      (mE L t (χ * t ^ 2) σ z - 1 - (-(t ^ 3 * ShadowThird.F3 L z) + (nn⁻¹ * σ ^ 2 * t ^ 3 / 12 - t * (χ * t ^ 2)) * i)) +
        nn⁻¹ / 12 * t ^ 3 * ((σ ^ 2 - sg z.1 ^ 2) * i) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add k ?_).trans (le_of_eq (by ring : C * t ^ 4 + sb * Ls * B * t ^ 4 = _)))
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ nn⁻¹ / 12 * t ^ 3), abs_mul]
  calc nn⁻¹ / 12 * t ^ 3 * (|σ ^ 2 - sg z.1 ^ 2| * |i|) ≤ 1 * t ^ 3 * (sb * Ls * t * B) := by
        gcongr; linarith
    _ = _ := by ring

end RTS.BiasOne
