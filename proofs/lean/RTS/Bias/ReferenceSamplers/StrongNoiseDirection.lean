import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Bias.AveragedStep.NoisyKickOnDensities
import RTS.Dynamics.GaussianEnergy.KdkGeneralTargets

/-!
# The direction after a kick with strong noise (used for `app:state`)

`K(κ(s + σζ))u` is the direction after a kick with score `s`, noise level `σ` and arc times bending constant `κ`. When `σ` is
large against `|s|`, it is close to the direction `ζ/|ζ|` of the noise on average, uniformly in the old direction `u` (`far`).
The dimension is at least two.
-/

open MeasureTheory Measure Real ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal

namespace RTS.TextDirFar

open Sampler ProductStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A kick turns `u` towards `w/|w|`: `|K(w)u - w/|w||² (1 + u·w/|w|) ≤ 8 e^{-2|w|}`. -/
theorem kick_far {w : E} (hw : w ≠ 0) (u : Dir E) :
    ‖(KK w u : E) - ‖w‖⁻¹ • w‖ ^ 2 * (1 + ⟪(u : E), ‖w‖⁻¹ • w⟫) ≤ 8 * exp (-(2 * ‖w‖)) := by
  have he : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have hu := norm_dir u
  have hk : ‖(KK w u : E)‖ = 1 := norm_dir _
  have hi : ⟪(KK w u : E), ‖w‖⁻¹ • w⟫ = (⟪(u : E), ‖w‖⁻¹ • w⟫ * cosh ‖w‖ + sinh ‖w‖) / Z ‖w‖ (‖w‖⁻¹ • w) (u : E) :=
    inner_kick _ he
  have hZ : 0 < Z ‖w‖ (‖w‖⁻¹ • w) (u : E) := Z_pos _ he hu
  have h1 : |⟪(u : E), ‖w‖⁻¹ • w⟫| ≤ 1 := by simpa only [he, hu, mul_one] using abs_real_inner_le_norm (u : E) (‖w‖⁻¹ • w)
  rw [norm_sub_sq_real, hk, he, hi]
  unfold Z at hZ ⊢
  generalize ⟪(u : E), ‖w‖⁻¹ • w⟫ = a at *
  generalize ‖w‖ = T at *
  obtain ⟨a1, a2⟩ := abs_le.mp h1
  have p0 := exp_pos T
  have q0 := exp_pos (-T)
  have pq : exp T * exp (-T) = 1 := by rw [← exp_add]; simp
  have q2 : exp (-(2 * T)) = exp (-T) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [cosh_eq, sinh_eq] at hZ ⊢
  rw [q2]
  generalize exp T = p at *
  generalize exp (-T) = q at *
  have e1 : (1 ^ 2 - 2 * ((a * ((p + q) / 2) + (p - q) / 2) / ((p + q) / 2 + a * ((p - q) / 2))) + 1 ^ 2) * (1 + a) =
      2 * (1 - a) * (1 + a) * q / ((p + q) / 2 + a * ((p - q) / 2)) := by
    have c := div_mul_cancel₀ (a * ((p + q) / 2) + (p - q) / 2) hZ.ne'
    rw [eq_div_iff hZ.ne']
    linear_combination (-2 * (1 + a)) * c
  rw [e1, div_le_iff₀ hZ]
  have e2 : 8 * q ^ 2 * ((p + q) / 2 + a * ((p - q) / 2)) = 4 * q * (1 + a) * (p * q) + 4 * (1 - a) * q ^ 3 := by ring
  rw [e2, pq]
  have : 0 ≤ (1 + a) ^ 2 * q := by positivity
  have : 0 ≤ (1 - a) * q ^ 3 := mul_nonneg (by linarith) (by positivity)
  nlinarith

/-- `|a/|a| - b/|b|| ≤ 2|a - b|/|b|`. -/
theorem unit_sub {a b : E} (ha : a ≠ 0) (hb : b ≠ 0) : ‖‖a‖⁻¹ • a - ‖b‖⁻¹ • b‖ ≤ 2 * ‖a - b‖ / ‖b‖ := by
  have a0 := norm_pos_iff.mpr ha
  have b0 := norm_pos_iff.mpr hb
  have e : ‖a‖⁻¹ • a - ‖b‖⁻¹ • b = ‖b‖⁻¹ • (a - b) + (‖a‖⁻¹ - ‖b‖⁻¹) • a := by module
  have h1 : ‖(‖a‖⁻¹ - ‖b‖⁻¹) • a‖ ≤ ‖a - b‖ / ‖b‖ := by
    have : ‖a‖⁻¹ - ‖b‖⁻¹ = (‖b‖ - ‖a‖) / (‖a‖ * ‖b‖) := by field_simp
    rw [norm_smul, this, norm_div, norm_eq_abs, norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖a‖ * ‖b‖), div_mul_eq_mul_div,
      div_le_div_iff₀ (by positivity) b0]
    have := abs_norm_sub_norm_le b a
    rw [norm_sub_rev] at this
    calc |‖b‖ - ‖a‖| * ‖a‖ * ‖b‖ ≤ ‖a - b‖ * ‖a‖ * ‖b‖ := by gcongr
      _ = _ := by ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_inv, norm_norm]
  calc ‖b‖⁻¹ * ‖a - b‖ + ‖(‖a‖⁻¹ - ‖b‖⁻¹) • a‖ ≤ ‖b‖⁻¹ * ‖a - b‖ + ‖a - b‖ / ‖b‖ := by gcongr
    _ = _ := by ring

/-- The kick and the noise have nearly the same direction when `|(s + σζ)·e| > tσ` for a unit vector `e ⊥ u`. -/
theorem good {κ σ t m : ℝ} (κ0 : 0 < κ) (σ0 : 0 < σ) (t0 : 0 < t) (t1 : t ≤ 1) (m0 : 0 < m) {s e ζ : E} (he : ‖e‖ = 1)
    {u : Dir E}
    (hue : ⟪(u : E), e⟫ = 0) (hs : ‖s‖ ≤ t * σ / 2) (h1 : t * σ < |⟪s + σ • ζ, e⟫|) (h2 : ‖ζ‖ ≤ m) (e₀ : Dir E) :
    ‖(KK (κ • (s + σ • ζ)) u : E) - dir e₀ ζ‖ ≤ 4 * (1 + m) / (κ * t ^ 2 * σ) + 4 * ‖s‖ / (t * σ) := by
  have tσ : 0 < t * σ := by positivity
  obtain ⟨v, hv⟩ : ∃ v, v = s + σ • ζ := ⟨_, rfl⟩
  rw [← hv] at h1 ⊢
  have v1 : t * σ < ‖v‖ := by
    have := abs_real_inner_le_norm v e
    rw [he, mul_one] at this; linarith
  have v0 : v ≠ 0 := norm_pos_iff.mp (tσ.trans v1)
  have v2 : ‖v‖ ≤ σ * (1 + m) := by
    rw [hv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_of_nonneg σ0.le]
    nlinarith [mul_le_mul_of_nonneg_left h2 σ0.le]
  have ζ1 : t * σ / 2 ≤ ‖σ • ζ‖ := by
    have : ‖v‖ ≤ ‖s‖ + ‖σ • ζ‖ := by rw [hv]; exact norm_add_le _ _
    linarith
  have ζ0 : σ • ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  have ζ2 : ζ ≠ 0 := fun h => ζ0 (by simp [h])
  have w0 : κ • v ≠ 0 := smul_ne_zero κ0.ne' v0
  have uw : ‖κ • v‖⁻¹ • (κ • v) = ‖v‖⁻¹ • v := by
    rw [norm_smul, norm_of_nonneg κ0.le, smul_smul]; congr 1; field_simp
  have uζ : (dir e₀ ζ : E) = ‖σ • ζ‖⁻¹ • (σ • ζ) := by
    rw [dir_of e₀ ζ2, norm_smul, norm_of_nonneg σ0.le, smul_smul]; congr 1; field_simp
  obtain ⟨y, hy⟩ : ∃ y, y = ‖v‖⁻¹ • v := ⟨_, rfl⟩
  have y1 : ‖y‖ = 1 := by rw [hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr v0)]
  have K := kick_far w0 u
  rw [uw, ← hy] at K
  have wn : κ * (t * σ) ≤ ‖κ • v‖ := by rw [norm_smul, norm_of_nonneg κ0.le]; gcongr
  -- the kick is not close to the antipode
  have ye : t / (1 + m) ≤ |⟪y, e⟫| := by
    rw [hy, inner_smul_left, abs_mul, RCLike.conj_to_real, abs_inv, abs_norm, inv_mul_eq_div, div_le_div_iff₀ (by positivity)
      (tσ.trans v1)]
    nlinarith [mul_le_mul_of_nonneg_left v2 t0.le, mul_le_mul_of_nonneg_right h1.le (by linarith : 0 ≤ 1 + m)]
  have bes : ⟪y, e⟫ ^ 2 + ⟪(u : E), y⟫ ^ 2 ≤ 1 := by
    have h := sq_nonneg ‖y - (⟪y, e⟫ • e + ⟪(u : E), y⟫ • (u : E))‖
    rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_left,
      inner_smul_right,
      norm_smul, norm_smul, he, norm_dir u, y1, real_inner_comm (u : E) e, hue, real_inner_comm y (u : E)] at h
    simp only [norm_eq_abs, mul_one, sq_abs, RCLike.conj_to_real, mul_zero, add_zero] at h
    rw [real_inner_comm y (u : E)]
    nlinarith
  have ua : |⟪(u : E), y⟫| ≤ 1 := by simpa only [y1, norm_dir u, mul_one] using abs_real_inner_le_norm (u : E) y
  have a1 : (t / (1 + m)) ^ 2 / 2 ≤ 1 + ⟪(u : E), y⟫ := by
    have := pow_le_pow_left₀ (by positivity) ye 2
    rw [sq_abs] at this
    nlinarith [abs_le.mp ua]
  have first : ‖(KK (κ • v) u : E) - y‖ ≤ 4 * (1 + m) / (κ * t ^ 2 * σ) := by
    have x0 : 0 < κ * (t * σ) := by positivity
    have e1 : exp (-(2 * ‖κ • v‖)) ≤ (1 / (κ * (t * σ))) ^ 2 := by
      have q : exp (-(κ * (t * σ))) ≤ 1 / (κ * (t * σ)) := by
        rw [exp_neg, one_div]
        exact inv_anti₀ x0 (by linarith [add_one_le_exp (κ * (t * σ))])
      calc exp (-(2 * ‖κ • v‖)) ≤ exp (-(2 * (κ * (t * σ)))) := by gcongr
        _ = exp (-(κ * (t * σ))) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
        _ ≤ _ := by gcongr
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have c0 : 0 < (t / (1 + m)) ^ 2 / 2 := by positivity
    have : ‖(KK (κ • v) u : E) - y‖ ^ 2 * ((t / (1 + m)) ^ 2 / 2) ≤ 8 * (1 / (κ * (t * σ))) ^ 2 := by
      calc _ ≤ ‖(KK (κ • v) u : E) - y‖ ^ 2 * (1 + ⟪(u : E), y⟫) := by gcongr
        _ ≤ 8 * exp (-(2 * ‖κ • v‖)) := K
        _ ≤ _ := by gcongr
    rw [← le_div_iff₀ c0] at this
    refine this.trans_eq ?_
    field_simp
    ring
  have second : ‖y - (dir e₀ ζ : E)‖ ≤ 4 * ‖s‖ / (t * σ) := by
    rw [hy, uζ]
    refine (unit_sub v0 ζ0).trans ?_
    have : v - σ • ζ = s := by rw [hv]; abel
    rw [this, div_le_div_iff₀ (by linarith) tσ]
    nlinarith [mul_le_mul_of_nonneg_left ζ1 (norm_nonneg s)]
  calc ‖(KK (κ • v) u : E) - dir e₀ ζ‖ ≤ ‖(KK (κ • v) u : E) - y‖ + ‖y - (dir e₀ ζ : E)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add first second

/-- An interval of half-length `t` has standard normal probability at most `t`. -/
theorem ball_le {t : ℝ} (t0 : 0 ≤ t) (q : ℝ) : (gaussianReal 0 1).real {x | |x - q| ≤ t} ≤ t := by
  have hs : {x : ℝ | |x - q| ≤ t} = Icc (q - t) (q + t) := by
    ext x; simp only [mem_setOf_eq, mem_Icc, abs_le]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
  have h2 : (2 : ℝ) ≤ √(2 * π) := by
    rw [show (2 : ℝ) = √(2 ^ 2) by rw [sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by rw [sqrt_sq (by norm_num)]; nlinarith [pi_gt_three])
  have pdf : ∀ x, gaussianPDF 0 1 x ≤ ENNReal.ofReal (1 / 2) := fun x => by
    refine ENNReal.ofReal_le_ofReal ?_
    unfold gaussianPDFReal
    have : exp (-(x - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := exp_le_one_iff.mpr (by
      have := sq_nonneg (x - 0); rw [NNReal.coe_one]; linarith [neg_div (2 * (1 : ℝ)) ((x - 0) ^ 2), div_nonneg this
        (by norm_num : (0 : ℝ) ≤ 2 * 1)])
    rw [NNReal.coe_one, mul_one]
    calc (√(2 * π))⁻¹ * _ ≤ 2⁻¹ * 1 := by
          refine mul_le_mul (inv_anti₀ (by norm_num) h2) (by simpa using this) (exp_pos _).le (by norm_num)
      _ = 1 / 2 := by norm_num
  rw [hs, Measure.real]
  refine ENNReal.toReal_le_of_le_ofReal t0 ?_
  rw [gaussianReal_apply 0 (one_ne_zero)]
  calc ∫⁻ x in Icc (q - t) (q + t), gaussianPDF 0 1 x ≤ ∫⁻ _ in Icc (q - t) (q + t), ENNReal.ofReal (1 / 2) := lintegral_mono pdf
    _ = ENNReal.ofReal t := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring

section mean

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_kick (κ σ : ℝ) (s : E) (u : Dir E) : Measurable fun ζ : E => KK (κ • (s + σ • ζ)) u := by
  have c : Continuous fun w : E => KK w u := continuous_induced_rng.mpr (AvgNoise.continuous_KK_left u)
  have h : Continuous fun ζ : E => κ • (s + σ • ζ) := by fun_prop
  exact (c.comp h).measurable

omit [MeasurableSpace E] [BorelSpace E] in
theorem exists_orth (hD : 2 ≤ Module.finrank ℝ E) (v : E) : ∃ n : E, ‖n‖ = 1 ∧ ⟪v, n⟫ = 0 := by
  obtain ⟨w, w0, hw⟩ := GeneralTargets.exists_orthogonal hD v
  exact ⟨‖w‖⁻¹ • w, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr w0)],
    by rw [inner_smul_right, hw, mul_zero]⟩

theorem integrable_sq : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : (fun x : E => ‖x‖ ^ 2) = fun _ => (0 : ℝ) := funext fun x => by rw [Subsingleton.elim x 0]; simp
    rw [this]; exact integrable_const _
  · by_contra h
    have h1 := (SphereMoments.norm_moments (E := E)).1
    rw [integral_undef h] at h1
    have : 0 < Module.finrank ℝ E := Module.finrank_pos
    exact absurd h1 (by positivity)

/-- The event of a small component along `e` is rare. -/
theorem rare {σ t : ℝ} (σ0 : 0 < σ) (t0 : 0 ≤ t) {s e : E} (he : ‖e‖ = 1) :
    (stdGaussian E).real {ζ | |⟪s + σ • ζ, e⟫| ≤ t * σ} ≤ t := by
  have L := SphereMoments.unit_law he
  have hs : {ζ : E | |⟪s + σ • ζ, e⟫| ≤ t * σ} = (fun x : E => ⟪x, e⟫) ⁻¹' {x | |x - (-(⟪s, e⟫ / σ))| ≤ t} := by
    ext ζ
    simp only [mem_setOf_eq, mem_preimage]
    have : ⟪s + σ • ζ, e⟫ = (⟪ζ, e⟫ - -(⟪s, e⟫ / σ)) * σ := by
      rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]; field_simp; ring
    rw [this, abs_mul, abs_of_pos σ0, mul_le_mul_iff_left₀ σ0]
  have m : MeasurableSet {x : ℝ | |x - (-(⟪s, e⟫ / σ))| ≤ t} := measurableSet_le (by fun_prop) (by fun_prop)
  rw [hs, Measure.real, ← Measure.map_apply_of_aemeasurable L.aemeasurable m, L.map_eq]
  exact ball_le t0 _

/-- The mean distance between the direction after the kick and the direction of the noise. -/
theorem mean_far (hD : 2 ≤ Module.finrank ℝ E) {κ σ t m : ℝ} (κ0 : 0 < κ) (σ0 : 0 < σ) (t0 : 0 < t) (t1 : t ≤ 1) (m0 : 0 < m)
    {s : E}
    (hs : ‖s‖ ≤ t * σ / 2) (u e₀ : Dir E) :
    ∫ ζ, ‖(KK (κ • (s + σ • ζ)) u : E) - dir e₀ ζ‖ ∂stdGaussian E ≤
      2 * t + 2 * Module.finrank ℝ E / m ^ 2 + (4 * (1 + m) / (κ * t ^ 2 * σ) + 4 * ‖s‖ / (t * σ)) := by
  obtain ⟨e, he, hue⟩ := exists_orth hD (u : E)
  obtain ⟨C, hC⟩ : ∃ C, C = 4 * (1 + m) / (κ * t ^ 2 * σ) + 4 * ‖s‖ / (t * σ) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by rw [hC]; positivity
  obtain ⟨A, hA⟩ : ∃ A : Set E, A = {ζ | |⟪s + σ • ζ, e⟫| ≤ t * σ} := ⟨_, rfl⟩
  have mA : MeasurableSet A := by rw [hA]; exact measurableSet_le (by fun_prop) (by fun_prop)
  have mk := measurable_kick κ σ s u
  have md := dir_meas (E := E) e₀
  have two : ∀ ζ, ‖(KK (κ • (s + σ • ζ)) u : E) - dir e₀ ζ‖ ≤ 2 := fun ζ => by
    have := norm_sub_le (KK (κ • (s + σ • ζ)) u : E) (dir e₀ ζ : E)
    rw [norm_dir, norm_dir] at this; linarith
  have pt : ∀ ζ, ‖(KK (κ • (s + σ • ζ)) u : E) - dir e₀ ζ‖ ≤ A.indicator (fun _ => (2 : ℝ)) ζ + 2 / m ^ 2 * ‖ζ‖ ^ 2 + C :=
    fun ζ => by
    have i0 : 0 ≤ A.indicator (fun _ => (2 : ℝ)) ζ := indicator_nonneg (fun _ _ => by norm_num) _
    have z0 : 0 ≤ 2 / m ^ 2 * ‖ζ‖ ^ 2 := by positivity
    by_cases h1 : ζ ∈ A
    · rw [indicator_of_mem h1]; linarith [two ζ]
    by_cases h2 : ‖ζ‖ ≤ m
    · have h3 : t * σ < |⟪s + σ • ζ, e⟫| := by rw [hA] at h1; simpa using h1
      have := good κ0 σ0 t0 t1 m0 he hue hs h3 h2 e₀
      rw [← hC] at this; linarith
    · have : 1 ≤ ‖ζ‖ ^ 2 / m ^ 2 := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ m0.le (not_le.mp h2).le 2
      have e1 : 2 / m ^ 2 * ‖ζ‖ ^ 2 = 2 * (‖ζ‖ ^ 2 / m ^ 2) := by ring
      linarith [two ζ]
  have i1 : Integrable (A.indicator (fun _ => (2 : ℝ))) (stdGaussian E) := (integrable_const _).indicator mA
  have i2 : Integrable (fun ζ : E => 2 / m ^ 2 * ‖ζ‖ ^ 2) (stdGaussian E) := integrable_sq.const_mul _
  have i3 : Integrable (fun ζ : E => A.indicator (fun _ => (2 : ℝ)) ζ + 2 / m ^ 2 * ‖ζ‖ ^ 2) (stdGaussian E) := i1.add i2
  have i0 : Integrable (fun ζ => ‖(KK (κ • (s + σ • ζ)) u : E) - dir e₀ ζ‖) (stdGaussian E) :=
    Integrable.of_bound (by fun_prop) 2 (.of_forall fun ζ => by rw [norm_norm]; exact two ζ)
  calc _ ≤ ∫ ζ, (A.indicator (fun _ => (2 : ℝ)) ζ + 2 / m ^ 2 * ‖ζ‖ ^ 2 + C) ∂stdGaussian E :=
        integral_mono i0 (i3.add (integrable_const C)) pt
    _ = 2 * (stdGaussian E).real A + 2 / m ^ 2 * Module.finrank ℝ E + C := by
        rw [integral_add i3 (integrable_const C), integral_add i1 i2, integral_indicator_const _ mA, integral_const_mul,
          SphereMoments.norm_moments.1, integral_const, probReal_univ, one_smul, smul_eq_mul, mul_comm]
    _ ≤ _ := by
        have := rare (s := s) σ0 t0.le he
        rw [← hA] at this
        rw [← hC]
        have e2 : 2 / m ^ 2 * (Module.finrank ℝ E : ℝ) = 2 * Module.finrank ℝ E / m ^ 2 := by ring
        rw [e2]; linarith

/-- **Strong noise fixes the direction.** For a score of length at most `ρ` and a noise level above `(8Dk⁴/κ + 4k²) ρ⁴` the
direction after the kick differs from the direction of the noise by at most `6/(kρ)` on average, for every old direction `u`. -/
theorem far (hD : 2 ≤ Module.finrank ℝ E) {κ k ρ σ : ℝ} (κ0 : 0 < κ) (k1 : 1 ≤ k) (ρ1 : 1 ≤ ρ) {s : E} (hs : ‖s‖ ≤ ρ)
    (hσ : (8 * Module.finrank ℝ E * k ^ 4 / κ + 4 * k ^ 2) * ρ ^ 4 ≤ σ) (u e₀ : Dir E) :
    ∫ ζ, ‖(KK (κ • (s + σ • ζ)) u : E) - dir e₀ ζ‖ ∂stdGaussian E ≤ 6 / (k * ρ) := by
  obtain ⟨D, hD'⟩ : ∃ D : ℝ, D = Module.finrank ℝ E := ⟨_, rfl⟩
  have D1 : 1 ≤ D := by rw [hD']; exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)
  rw [← hD'] at hσ
  have k0 : 0 < k := by linarith
  have ρ0 : 0 < ρ := by linarith
  have kρ : 1 ≤ k * ρ := one_le_mul_of_one_le_of_one_le k1 ρ1
  have ρ2 : 1 ≤ ρ ^ 2 := one_le_pow₀ ρ1
  have σ1 : 8 * D * k ^ 4 / κ * ρ ^ 4 ≤ σ := by
    refine le_trans ?_ hσ
    have : 0 ≤ 4 * k ^ 2 * ρ ^ 4 := by positivity
    linarith [add_mul (8 * D * k ^ 4 / κ) (4 * k ^ 2) (ρ ^ 4)]
  have σ2 : 4 * k ^ 2 * ρ ^ 4 ≤ σ := by
    refine le_trans ?_ hσ
    have : 0 ≤ 8 * D * k ^ 4 / κ * ρ ^ 4 := by positivity
    linarith [add_mul (8 * D * k ^ 4 / κ) (4 * k ^ 2) (ρ ^ 4)]
  have σ0 : 0 < σ := lt_of_lt_of_le (by positivity) σ2
  have κσ : 8 * D * k ^ 4 * ρ ^ 4 ≤ κ * σ := by
    have := mul_le_mul_of_nonneg_left σ1 κ0.le
    calc _ = κ * (8 * D * k ^ 4 / κ * ρ ^ 4) := by field_simp
      _ ≤ _ := this
  have t0 : 0 < 1 / (k * ρ) := by positivity
  have hs' : ‖s‖ ≤ 1 / (k * ρ) * σ / 2 := by
    refine hs.trans ?_
    rw [show 1 / (k * ρ) * σ / 2 = σ / (2 * (k * ρ)) by field_simp, le_div_iff₀ (by positivity)]
    calc ρ * (2 * (k * ρ)) = 2 * k * ρ ^ 2 * 1 := by ring
      _ ≤ 4 * k ^ 2 * ρ ^ 2 * ρ ^ 2 := by gcongr <;> nlinarith
      _ ≤ σ := by linarith [show 4 * k ^ 2 * ρ ^ 2 * ρ ^ 2 = 4 * k ^ 2 * ρ ^ 4 by ring]
  have M := mean_far hD κ0 σ0 t0 (by rw [div_le_one (by positivity)]; exact kρ) (by positivity : 0 < D * k * ρ) hs' u e₀
  rw [← hD'] at M
  refine M.trans ?_
  have b1 : 2 * D / (D * k * ρ) ^ 2 ≤ 2 / (k * ρ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 1 ≤ D * (k * ρ) := one_le_mul_of_one_le_of_one_le D1 kρ
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * D * (k * ρ))]
  have b2 : 4 * (1 + D * k * ρ) / (κ * (1 / (k * ρ)) ^ 2 * σ) ≤ 1 / (k * ρ) := by
    have e1 : 4 * (1 + D * k * ρ) / (κ * (1 / (k * ρ)) ^ 2 * σ) = 4 * (1 + D * k * ρ) * (k * ρ) ^ 2 / (κ * σ) := by field_simp
    rw [e1, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : 1 ≤ D * k * ρ := by rw [mul_assoc]; exact one_le_mul_of_one_le_of_one_le D1 kρ
    calc 4 * (1 + D * k * ρ) * (k * ρ) ^ 2 * (k * ρ) ≤ 4 * (D * k * ρ + D * k * ρ) * (k * ρ) ^ 2 * (k * ρ) := by gcongr
      _ = 8 * D * k ^ 4 * ρ ^ 4 := by ring
      _ ≤ _ := κσ
  have b3 : 4 * ‖s‖ / (1 / (k * ρ) * σ) ≤ 1 / (k * ρ) := by
    have e1 : 4 * ‖s‖ / (1 / (k * ρ) * σ) = 4 * ‖s‖ * (k * ρ) / σ := by field_simp
    rw [e1, div_le_div_iff₀ σ0 (by positivity), one_mul]
    calc 4 * ‖s‖ * (k * ρ) * (k * ρ) ≤ 4 * ρ * (k * ρ) * (k * ρ) * 1 := by rw [mul_one]; gcongr
      _ ≤ 4 * ρ * (k * ρ) * (k * ρ) * ρ := by gcongr
      _ = 4 * k ^ 2 * ρ ^ 4 := by ring
      _ ≤ _ := σ2
  have e3 : 2 * (1 / (k * ρ)) + 2 / (k * ρ) + (1 / (k * ρ) + 1 / (k * ρ)) = 6 / (k * ρ) := by ring
  linarith

/-- Every open set has positive probability under the standard Gaussian law. -/
theorem open_pos {A : Set E} (hA : IsOpen A) (h : A.Nonempty) : 0 < stdGaussian E A := by
  have ac : (volume : Measure E) ≪ stdGaussian E := by
    rw [← GaussianStart.withDensity_L0]
    exact withDensity_absolutelyContinuous'
      (GaussianStart.measurable_L0.neg.exp.ennreal_ofReal.aemeasurable)
      (.of_forall fun x => by simpa using exp_pos _)
  exact pos_iff_ne_zero.mpr fun h0 => (hA.measure_pos volume h).ne' (ac h0)

/-- **The kick reaches a neighbourhood of every direction.** From every state the new direction has an inner product above
`1/2` with a given unit vector `e` with positive probability. -/
theorem reach (hD : 2 ≤ Module.finrank ℝ E) {κ σ : ℝ} (κ0 : 0 < κ) (σ0 : σ ≠ 0) (s : E) (u : Dir E) {e : E} (he : ‖e‖ = 1) :
    0 < stdGaussian E {ζ | 1 / 2 < ⟪(KK (κ • (s + σ • ζ)) u : E), e⟫} := by
  -- a target direction that is not antipodal to `u`
  obtain ⟨f, hf, hfe, hfu⟩ : ∃ f : E, ‖f‖ = 1 ∧ 4 / 5 ≤ ⟪f, e⟫ ∧ 0 < 1 + ⟪(u : E), f⟫ := by
    have ue : |⟪(u : E), e⟫| ≤ 1 := by simpa only [he, norm_dir u, mul_one] using abs_real_inner_le_norm (u : E) e
    rcases (abs_le.mp ue).1.lt_or_eq with h | h
    · exact ⟨e, he, by rw [real_inner_self_eq_norm_sq, he]; norm_num, by linarith⟩
    · obtain ⟨n, hn, hen⟩ := exists_orth hD e
      have ee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he]; norm_num
      have hu : (u : E) = -e := by
        have h0 : ‖(u : E) + e‖ ^ 2 = 0 := by rw [norm_add_sq_real, norm_dir u, he, ← h]; norm_num
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h0))
      refine ⟨(4 / 5 : ℝ) • e + (3 / 5 : ℝ) • n, ?_, ?_, ?_⟩
      · have : ‖(4 / 5 : ℝ) • e + (3 / 5 : ℝ) • n‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hen, he, hn]
          simp only [norm_eq_abs, RCLike.conj_to_real]; norm_num
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
      · rw [inner_add_left, inner_smul_left, inner_smul_left, real_inner_comm e n, hen, ee]; simp
      · rw [hu, inner_neg_left, inner_add_right, inner_smul_right, inner_smul_right, hen, ee]; norm_num
  obtain ⟨T, hT⟩ : ∃ T, T = 64 / (1 + ⟪(u : E), f⟫) := ⟨_, rfl⟩
  have T0 : 0 < T := by rw [hT]; positivity
  have nT : ‖T • f‖ = T := by rw [norm_smul, hf, mul_one, norm_of_nonneg T0.le]
  have w0 : T • f ≠ 0 := norm_pos_iff.mp (by rw [nT]; exact T0)
  have K := kick_far w0 u
  rw [nT, smul_smul, inv_mul_cancel₀ T0.ne', one_smul] at K
  have near : ‖(KK (T • f) u : E) - f‖ ≤ 1 / 4 := by
    have x1 : exp (-(2 * T)) ≤ 1 / (2 * T) := by
      rw [exp_neg, one_div]
      exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp (2 * T)])
    have x2 : 8 * (1 / (2 * T)) = (1 / 4) ^ 2 * (1 + ⟪(u : E), f⟫) := by rw [hT]; field_simp; norm_num
    have : ‖(KK (T • f) u : E) - f‖ ^ 2 ≤ (1 / 4) ^ 2 :=
      le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left x1 (by norm_num : (0 : ℝ) ≤ 8)]) hfu
    exact abs_le_of_sq_le_sq' this (by norm_num) |>.2
  have val : 1 / 2 < ⟪(KK (T • f) u : E), e⟫ := by
    have h1 := abs_real_inner_le_norm ((KK (T • f) u : E) - f) e
    rw [he, mul_one, inner_sub_left] at h1
    linarith [(abs_le.mp h1).1]
  have ct : Continuous fun ζ : E => ⟪(KK (κ • (s + σ • ζ)) u : E), e⟫ :=
    ((AvgNoise.continuous_KK_left u).comp (by fun_prop : Continuous fun ζ : E => κ • (s + σ • ζ))).inner continuous_const
  refine open_pos (isOpen_lt continuous_const ct) ⟨σ⁻¹ • (κ⁻¹ • (T • f) - s), ?_⟩
  have : κ • (s + σ • σ⁻¹ • (κ⁻¹ • (T • f) - s)) = T • f := by
    rw [smul_smul, mul_inv_cancel₀ σ0, one_smul, add_sub_cancel, smul_smul, mul_inv_cancel₀ κ0.ne', one_smul]
  change 1 / 2 < ⟪(KK (κ • (s + σ • σ⁻¹ • (κ⁻¹ • (T • f) - s))) u : E), e⟫
  rw [this]; exact val

/-- The direction of the noise is centred, and its component along `b` has the variance `1/D`. -/
theorem noise_mean [Nontrivial E] (e₀ : Dir E) (b : E) : ∫ ζ, ⟪b, (dir e₀ ζ : E)⟫ ∂stdGaussian E = 0 := by
  have h1 : ∫ ζ, ⟪b, (dir e₀ ζ : E)⟫ ∂stdGaussian E = ∫ u : Dir E, ⟪b, (u : E)⟫ ∂unif E := by
    rw [← dir_law e₀, integral_map (dir_meas e₀).aemeasurable (by fun_prop)]
  have h2 : ∫ u : Dir E, ⟪b, (u : E)⟫ ∂unif E = ∫ u : Dir E, ⟪b, ((-u : Dir E) : E)⟫ ∂unif E := by
    conv_lhs => rw [← (unif_neg (E := E)).map_eq]
    rw [integral_map (unif_neg (E := E)).measurable.aemeasurable (by fun_prop)]
  have h3 : ∫ u : Dir E, ⟪b, ((-u : Dir E) : E)⟫ ∂unif E = -∫ u : Dir E, ⟪b, (u : E)⟫ ∂unif E := by
    rw [← integral_neg]; exact integral_congr_ae (.of_forall fun u => by simp)
  rw [h1]; linarith

end mean

end RTS.TextDirFar
