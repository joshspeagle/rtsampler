import RTS.Concentration.Coordinates.AnisotropicNoiseDrift

/-!
# Concentration for anisotropic kick noise (paper: `ass:C`(iii))

The chain on `N(0, I_D)` with kick noise `σ K ζ`, `tr KᵀK = D` and `‖K‖² ≤ c`. The scalars `(|x|²/D, x·u/√D)` see the noise
only through `|Kζ|²/D → 1`, so they concentrate at the fixed point `(R_σ, 0)` of the isotropic limit map. The step `h₀` and
the point `R_σ` do not depend on `K` or `c`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

set_option linter.unusedSectionVars false

namespace RTS.CoordConcentration

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift AdaptedDistance LimitMap CoordNoise CoordPath CoordDrift

variable {h σ T : ℝ}

/-- The size condition behind the factor `1/2` with `t = θd/(4h)`. -/
theorem half_coeff (h0 : 0 < h) {x c : ℝ} (hx : 400 ≤ x) (hc : 20 * BK c ≤ x) :
    exp (-(x / (4 * h) * h / 10)) + 4 * BK c * exp (2 * (x / (4 * h)) * h - x) ≤ 1 / 2 := by
  have e1 : x / (4 * h) * h / 10 = x / 40 := by field_simp; ring
  have e2 : 2 * (x / (4 * h)) * h - x = -(x / 2) := by field_simp; ring
  rw [e1, e2]
  have k : ∀ y : ℝ, 0 ≤ y → exp (-y) ≤ 1 / (1 + y) := fun y hy => by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp y])
  have a1 : exp (-(x / 40)) ≤ 1 / 11 := (k _ (by linarith)).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have b0 := BK_pos c
  have a2 : 4 * BK c * exp (-(x / 2)) ≤ 2 / 5 := by
    refine (mul_le_mul_of_nonneg_left (k (x / 2) (by linarith)) (by positivity)).trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

/-- The parameters of the drift condition. -/
noncomputable def θT (T : ℝ) : ℝ := 1 / (20 * (T + 1))

theorem θT_pos (hT : 0 ≤ T) : 0 < θT T := by unfold θT; positivity

/-- `D₀` for the drift condition. -/
noncomputable def D1 (T c : ℝ) : ℝ := max (4 * c) (max (400 / θT T) (20 * BK c / θT T))

theorem D1_le (hT : 0 ≤ T) {c d : ℝ} (hd : D1 T c ≤ d) : 4 * c ≤ d ∧ 400 ≤ θT T * d ∧ 20 * BK c ≤ θT T * d := by
  have p := θT_pos hT
  refine ⟨(le_max_left _ _).trans hd, ?_, ?_⟩
  · have := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
    rwa [div_le_iff₀' p] at this
  · have := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
    rwa [div_le_iff₀' p] at this

/-- **Drift.** Two steps with `t = θ√D/(4h)`. -/
theorem drift (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (c : ℝ) : ∃ rs, 0 ≤ rs ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D1 T c ≤ d →
      ∀ s : E × Dir E, (Op (stepK h σ d κ ν K) (NL E))^[2] (fun s => ENNReal.ofReal (exp (θT T / (4 * h) * d * ‖s.1‖))) s ≤
        ENNReal.ofReal (exp (θT T / (4 * h) * d * rs)) + 2⁻¹ * ENNReal.ofReal (exp (θT T / (4 * h) * d * ‖s.1‖)) := by
  have θ0 := θT_pos hT
  have θ1 : (T + 1) * θT T ≤ 1 / 20 := by unfold θT; exact le_of_eq (by field_simp)
  obtain ⟨rs, r0, H⟩ := two_step_drift (T := T) h0 hσ (θT T) c
  refine ⟨rs + 2 * h, by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν K P hK hd s
  obtain ⟨h4, hd1, hd2⟩ := D1_le hT hd
  have d0 : 0 < d := by linarith [P.d4]
  obtain ⟨t, ht⟩ : ∃ t, t = θT T / (4 * h) * d := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; positivity
  rw [← ht]
  rcases le_or_gt rs ‖s.1‖ with hs | hs
  · refine (H E d κ ν K P hK h4 θ0 θ1 t t0 s hs).trans (le_add_left ?_)
    have e : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
    rw [e, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    rw [ht, show θT T / (4 * h) * d = θT T * d / (4 * h) by ring]
    exact half_coeff h0 hd1 hd2
  · refine le_add_right ?_
    rw [Function.iterate_succ_apply', Function.iterate_one]
    refine Op_le fun ω => Op_le fun ω' => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ t0))
    have a := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s (K ω.1, ω.2)).1
    have b := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 (step h σ d κ ν s (K ω.1, ω.2)) (K ω'.1, ω'.2)).1
    change ‖(step h σ d κ ν (step h σ d κ ν s (K ω.1, ω.2)) (K ω'.1, ω'.2)).1‖ ≤ _
    linarith

/-- A stationary law integrates the Lyapunov function of a drift condition. -/
theorem stat_moment {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω}
    [IsProbabilityMeasure N]
    (mΦ : Measurable Φ) {μ : Measure S} [IsProbabilityMeasure μ] (hμ : Stat Φ N μ) {G : S → ℝ≥0∞} (mG : Measurable G)
    (Gf : ∀ s, G s ≠ ∞) {b : ℝ≥0∞} (hb : b ≠ ∞) (m : ℕ) (dr : ∀ s, (Op Φ N)^[m] G s ≤ b + 2⁻¹ * G s) :
    ∫⁻ s, G s ∂μ ≤ 2 * b := by
  have := drift_stationary (μ := μ) mG Gf (q := 2⁻¹) (b := b) (by simp) hb (by
    intro n
    have mn : Measurable fun s => min (G s) (n : ℝ≥0∞) := mG.min measurable_const
    have it : ∀ j, ∫⁻ s, (Op Φ N)^[j] (fun s => min (G s) (n : ℝ≥0∞)) s ∂μ = ∫⁻ s, min (G s) (n : ℝ≥0∞) ∂μ := fun j => by
      rw [← lint_iter mΦ mn, hμ.iter]
    rw [← it m]
    refine lintegral_mono fun s => le_min ?_ ?_
    · refine (CoordExist.Op_iter_mono (fun s => min_le_left _ _) m s).trans ((dr s).trans_eq (add_comm _ _))
    · have c : ∀ j, (Op Φ N)^[j] (fun _ => (n : ℝ≥0∞)) = fun _ => (n : ℝ≥0∞) := fun j => Function.iterate_fixed (Op_const _) j
      refine (CoordExist.Op_iter_mono (g := fun _ => (n : ℝ≥0∞)) (fun s => min_le_right _ _) m s).trans_eq ?_
      rw [c])
  refine this.trans_eq ?_
  rw [ENNReal.div_eq_inv_mul, ENNReal.one_sub_inv_two, inv_inv]

/-- Exponential moments of the radius under every stationary law. -/
theorem exp_moment (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (c : ℝ) : ∃ rs, 0 ≤ rs ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D1 T c ≤ d →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
        ∫⁻ s, ENNReal.ofReal (exp (θT T / (4 * h) * d * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal (2 * exp (θT T / (4 * h) * d * rs)) := by
  obtain ⟨rs, r0, H⟩ := drift h0 hσ hT c
  refine ⟨rs, r0, ?_⟩
  intro E _ _ _ _ _ d κ ν K P hK hd μ _ hμ
  refine (stat_moment measurable_stepK hμ (by fun_prop) (fun _ => ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top 2
    (H E d κ ν K P hK hd)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num)]; simp

/-- From the exponential moment at scale `√D` to any fixed exponent. -/
theorem fixed_moment {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {r : S → ℝ}
    {t a rs : ℝ} (t0 : 0 ≤ t) (ta : t ≤ a) (H : ∫⁻ s, ENNReal.ofReal (exp (a * r s)) ∂μ ≤ ENNReal.ofReal (2 * exp (a * rs))) :
    ∫⁻ s, ENNReal.ofReal (exp (t * r s)) ∂μ ≤ ENNReal.ofReal (3 * exp (t * rs)) := by
  have p : ∀ s, ENNReal.ofReal (exp (t * r s)) ≤ ENNReal.ofReal (exp (t * rs)) +
      ENNReal.ofReal (exp (t * rs - a * rs)) * ENNReal.ofReal (exp (a * r s)) := fun s => by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add (exp_pos _).le (by positivity), ← exp_add]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total (r s) rs with h | h
    · have := exp_le_exp.mpr (mul_le_mul_of_nonneg_left h t0)
      linarith [exp_pos (t * rs - a * rs + a * r s)]
    · have : exp (t * r s) ≤ exp (t * rs - a * rs + a * r s) := exp_le_exp.mpr (by nlinarith)
      linarith [exp_pos (t * rs)]
  refine (lintegral_mono p).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ,
    mul_one]
  refine (add_le_add_right (mul_le_mul_right H _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_add (exp_pos _).le (by positivity)]
  congr 1
  rw [exp_sub]; field_simp; ring

theorem W_unit (F : ℝ × ℝ → ℝ × ℝ) (c : ℝ × ℝ) (n : ℕ) (z : ℝ × ℝ) :
    CoordRate.W (fun _ : Unit => F) c n z = dist (F^[n] z) c := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, ← ih]
    exact le_antisymm (CoordRate.W_le fun _ => le_rfl) (CoordRate.W_step (F := fun _ : Unit => F) n () z)

/-- **Rate.** The moments of the excess of the distance to the fixed point over `Cp |ν²D - T|` are of order `D^{-p/2}`. -/
theorem rate (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) {z₀ : ℝ × ℝ}
    (hc : ∀ M, ∃ n, n ≠ 0 ∧ ∀ z ∈ XM M, dist ((Fl h σ T)^[n] z) z₀ ≤ 2⁻¹ * dist z z₀) (c : ℝ) {p : ℕ} (hp : p ≠ 0) :
    ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D₀ ≤ d →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
        ∫⁻ s, ENNReal.ofReal ((max (dist (obs s) z₀ - Cp * |ν ^ 2 * d ^ 2 - T|) 0) ^ p) ∂μ ≤
          ENNReal.ofReal (Cp * (1 / d) ^ p) := by
  obtain ⟨rs, rs0, EM⟩ := exp_moment h0 hσ hT c
  have M0 : 0 ≤ rs + 1 := by positivity
  obtain ⟨C, C0, HC⟩ := planar_close (T := T) h0 hσ hT M0
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = C + 2 * ((rs + 1 + h) ^ 2 + (rs + 1 + h)) := ⟨_, rfl⟩
  have C20 : 0 ≤ C2 := by rw [hC2]; positivity
  have KN0 := KN_nonneg c p
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = C2 + (C2 * (T + 1)) ^ p * KN c p := ⟨_, rfl⟩
  have C31 : C2 ≤ C3 := by rw [hC3]; exact le_add_of_nonneg_right (by positivity)
  have C32 : (C2 * (T + 1)) ^ p * KN c p ≤ C3 := by rw [hC3]; exact le_add_of_nonneg_left C20
  have η0 : 0 < θT T / (4 * h) := div_pos (θT_pos hT) (by positivity)
  obtain ⟨Cp, Cp0, D₀, H⟩ := CoordRate.rate (A := Unit) (F := fun _ => Fl h σ T) (c := z₀) h0.le
    (fun _ => ConcentrationRate.measurable_Fl) (fun _ z hz => ⟨Fl_mem h0 hσ hT hz, Fl_radius h0 hσ hz⟩)
    (fun M => by
      obtain ⟨L, hL⟩ := iter_lip (T := T) h0 hσ hT 1 M
      exact ⟨L, L.2, fun _ z hz w hw => by simpa using hL.dist_le_mul z hz w hw⟩)
    (fun M => by obtain ⟨n, hn, k⟩ := hc M; exact ⟨n, hn, fun z hz => by rw [W_unit]; exact k z hz⟩)
    rs0 η0 (C20.trans C31) hp
  refine ⟨Cp, Cp0, max D₀ (D1 T c), ?_⟩
  intro E _ _ _ _ _ d κ ν K P hK hd μ _ hμ
  have hd1 := (le_max_right _ _).trans hd
  have h4 := (D1_le hT hd1).1
  have r1 : ∀ s : E × Dir E, √(obs s).1 = ‖s.1‖ := fun s => sqrt_sq (norm_nonneg _)
  refine H (E × Dir E) (E × E) (stepK h σ d κ ν K) (NL E) obs (fun _ => ()) d |ν ^ 2 * d ^ 2 - T| μ measurable_stepK
    measurable_obs obs_le (fun s ω => ?_) (fun s hs => ?_) (abs_nonneg _) ((le_max_left _ _).trans hd) hμ ?_
  · rw [r1, r1]; exact (step_radius h0 s _).1
  · rw [r1] at hs
    have := one_step_moment P hK h4 M0 C0 HC p s hs
    rw [← hC2] at this
    refine le_trans (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_max_right _ _) ?_ p))
      (this.trans (ENNReal.ofReal_le_ofReal ?_))
    · refine max_le_max ?_ le_rfl
      have := mul_le_mul_of_nonneg_right C31 (abs_nonneg (ν ^ 2 * d ^ 2 - T))
      linarith
    · rw [mul_pow (C2 * (T + 1)), mul_right_comm]
      exact mul_le_mul_of_nonneg_right C32 (by have := P.d4; positivity)
  · simp only [r1]; exact EM E d κ ν K P hK hd1 μ inferInstance hμ

/-- From the excess to the distance. -/
theorem moment_of_excess {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {f : S → ℝ} (f0 : ∀ s, 0 ≤ f s)
    {C d ε : ℝ} (C0 : 0 ≤ C) (d0 : 0 < d) (ε0 : 0 ≤ ε) (p : ℕ)
    (H : ∫⁻ s, ENNReal.ofReal ((max (f s - C * ε) 0) ^ p) ∂μ ≤ ENNReal.ofReal (C * (1 / d) ^ p)) :
    ∫⁻ s, ENNReal.ofReal (f s ^ p) ∂μ ≤ ENNReal.ofReal (2 ^ p * (C + C ^ p) * (1 / d + ε) ^ p) := by
  have q : ∀ s, ENNReal.ofReal (f s ^ p) ≤ ENNReal.ofReal (2 ^ p * (C * ε) ^ p) +
      ENNReal.ofReal (2 ^ p) * ENNReal.ofReal ((max (f s - C * ε) 0) ^ p) := fun s => by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a : 0 ≤ C * ε := by positivity
    have b := le_max_right (f s - C * ε) 0
    have c := le_max_left (f s - C * ε) 0
    rw [← mul_pow, ← mul_pow]
    rcases le_total (max (f s - C * ε) 0) (C * ε) with h | h
    · exact (pow_le_pow_left₀ (f0 s) (by linarith) p).trans (le_add_of_nonneg_right (by positivity))
    · exact (pow_le_pow_left₀ (f0 s) (by linarith) p).trans (le_add_of_nonneg_left (by positivity))
  refine (lintegral_mono q).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ,
    mul_one]
  refine (add_le_add_right (mul_le_mul_right H _) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have i0 : 0 < 1 / d := by positivity
  have a1 : ε ^ p ≤ (1 / d + ε) ^ p := pow_le_pow_left₀ ε0 (by linarith) p
  have a2 : (1 / d) ^ p ≤ (1 / d + ε) ^ p := pow_le_pow_left₀ (by positivity) (by linarith) p
  rw [mul_pow]
  have b1 := mul_le_mul_of_nonneg_left a1 (by positivity : 0 ≤ 2 ^ p * C ^ p)
  have b2 := mul_le_mul_of_nonneg_left a2 (by positivity : 0 ≤ 2 ^ p * C)
  linarith

/-- The probability of a fixed deviation. -/
theorem prob_of_excess {S : Type*} [MeasurableSpace S] {μ : Measure S} {f : S → ℝ} (mf : Measurable f)
    {C d ε η : ℝ} (C0 : 0 ≤ C) (d0 : 0 < d) (hη : 0 < η) (hε : C * ε ≤ η / 2) (p : ℕ)
    (H : ∫⁻ s, ENNReal.ofReal ((max (f s - C * ε) 0) ^ p) ∂μ ≤ ENNReal.ofReal (C * (1 / d) ^ p)) :
    μ {s | η ≤ f s} ≤ ENNReal.ofReal (C * (2 / η) ^ p * (1 / d) ^ p) := by
  have e0 : ENNReal.ofReal ((η / 2) ^ p) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  refine (CoordProb.mono_set μ (q := fun s => ENNReal.ofReal ((η / 2) ^ p) ≤ ENNReal.ofReal ((max (f s - C * ε) 0) ^ p))
    fun s hs => ?_).trans
      ((meas_ge_le_lintegral_div (((mf.sub_const _).max measurable_const).pow_const p).ennreal_ofReal.aemeasurable
      e0 ENNReal.ofReal_ne_top).trans ?_)
  · exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) ((by linarith : η / 2 ≤ f s - C * ε).trans
      (le_max_left _ _)) p)
  · refine (ENNReal.div_le_div_right H _).trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have : (2 / η) ^ p = ((η / 2) ^ p)⁻¹ := by rw [← inv_pow, inv_div]
    rw [this, div_eq_mul_inv]; ring

/-! ### Existence -/

section exist
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {d κ ν c : ℝ} {K : E →L[ℝ] E}

/-- `Kζ` has no atoms. -/
theorem gauss_pointK [Nontrivial E] (hK : K ≠ 0) (x : E) : ∀ᵐ ζ ∂stdGaussian E, K ζ ≠ x := by
  have ac : stdGaussian E ≪ (volume : Measure E) := by
    rw [← GaussianStart.withDensity_L0]; exact withDensity_absolutelyContinuous _ _
  suffices h : ∀ᵐ ζ ∂(volume : Measure E), K ζ ≠ x from ac.ae_le h
  by_cases hx : ∃ y, K y = x
  · obtain ⟨y, hy⟩ := hx
    obtain ⟨U, hU⟩ : ∃ U : Submodule ℝ E, U = LinearMap.ker (K : E →ₗ[ℝ] E) := ⟨_, rfl⟩
    have mU : ∀ v, v ∈ U ↔ K v = 0 := fun v => by rw [hU]; exact LinearMap.mem_ker
    have hs : AffineSubspace.mk' y U ≠ ⊤ := by
      intro h
      have := congrArg AffineSubspace.direction h
      rw [AffineSubspace.direction_mk', AffineSubspace.direction_top] at this
      refine hK (ContinuousLinearMap.ext fun v => (mU v).mp ?_)
      rw [this]; trivial
    have z := Measure.addHaar_affineSubspace (volume : Measure E) _ hs
    have sub : {ζ : E | K ζ = x} ⊆ (AffineSubspace.mk' y U : Set E) := fun ζ hζ => by
      have hζ : K ζ = x := hζ
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, mU, map_sub, hζ, hy, sub_self]
    have z' := measure_mono_null sub z
    rw [ae_iff]
    simpa using z'
  · exact Filter.Eventually.of_forall fun ζ hζ => hx ⟨ζ, hζ⟩

theorem K_ne [Nontrivial E] (hK : Nrm K c) : K ≠ 0 := by
  rintro rfl
  have := hK.tr
  have e : ((ContinuousLinearMap.adjoint (0 : E →L[ℝ] E) ∘L 0 : E →L[ℝ] E) : E →ₗ[ℝ] E) = 0 := by ext x; simp
  rw [e, map_zero] at this
  have p : 0 < Module.finrank ℝ E := Module.finrank_pos
  exact p.ne (by exact_mod_cast this)

/-- The step is continuous at every state for almost every value of the noise. -/
theorem ae_good [Nontrivial E] (P : Par E h σ T d κ ν) (hK : K ≠ 0) (s : E × Dir E) :
    ∀ᵐ ω ∂NL E, ContinuousAt (fun s => stepK h σ d κ ν K (s, ω)) s := by
  have d0 : 0 < d := by linarith [P.d4]
  have kh : 0 < κ * h := mul_pos (by linarith [P.k1.1]) P.h0
  have σd : 0 < σ / d := div_pos P.hσ d0
  have h1 : ∀ᵐ ω ∂NL E, (κ * h) • (-mid h s.1 s.2 + (σ / d) • K ω.1) ≠ 0 := by
    have : ∀ᵐ ζ ∂stdGaussian E, (κ * h) • (-mid h s.1 s.2 + (σ / d) • K ζ) ≠ 0 := by
      filter_upwards [gauss_pointK hK ((σ / d)⁻¹ • mid h s.1 s.2)] with ζ hζ h0
      apply hζ
      have := (smul_eq_zero.mp h0).resolve_left kh.ne'
      rw [neg_add_eq_zero] at this
      rw [this, smul_smul, inv_mul_cancel₀ σd.ne', one_smul]
    exact Measure.quasiMeasurePreserving_fst.ae this
  have h2 : ∀ᵐ ω ∂NL E, (dirK h σ d κ s.1 s.2 (K ω.1) : E) + ν • ω.2 ≠ 0 := by
    have m : Measurable fun ω : E × E => (dirK h σ d κ s.1 s.2 (K ω.1) : E) + ν • ω.2 :=
      (measurable_subtypeVal.comp ((MeanStep.measurable_dirK_right s).comp (K.continuous.measurable.comp measurable_fst))).add
        (measurable_snd.const_smul ν)
    have ms : MeasurableSet {ω : E × E | (dirK h σ d κ s.1 s.2 (K ω.1) : E) + ν • ω.2 ≠ 0} :=
      (m (measurableSet_singleton 0)).compl
    rw [NL, Measure.ae_prod_iff_ae_ae ms]
    refine .of_forall fun ζ => ?_
    have nu := unit_dir (dirK h σ d κ s.1 s.2 (K ζ))
    rcases eq_or_ne ν 0 with hν | hν
    · refine .of_forall fun ζ' h0 => ?_
      rw [hν, zero_smul, add_zero] at h0
      rw [h0, norm_zero] at nu; exact zero_ne_one nu
    · filter_upwards [Existence.gauss_point (-(ν⁻¹ • (dirK h σ d κ s.1 s.2 (K ζ) : E)))] with ζ' hζ h0
      apply hζ
      have : ν • ζ' = -(dirK h σ d κ s.1 s.2 (K ζ) : E) := (neg_eq_of_add_eq_zero_right h0).symm
      rw [← smul_neg, ← this, smul_smul, inv_mul_cancel₀ hν, one_smul]
  filter_upwards [h1, h2] with ω a b using Existence.continuousAt_step s (K ω.1, ω.2) a b

end exist

/-- Existence of a stationary law. -/
theorem exists_stationary (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (c : ℝ) : ∃ D₀, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D₀ ≤ d →
      ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stat (stepK h σ d κ ν K) (NL E) μ := by
  obtain ⟨rs, r0, H⟩ := drift h0 hσ hT c
  refine ⟨D1 T c, ?_⟩
  intro E _ _ _ _ _ d κ ν K P hK hd
  have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.h16)
  have d0 : 0 < d := by linarith [P.d4]
  obtain ⟨t, ht⟩ : ∃ t, t = θT T / (4 * h) * d := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; have := θT_pos hT; positivity
  have H := H E d κ ν K P hK hd
  rw [← ht] at H
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one' ℝ)
  have mG : Measurable fun s : E × Dir E => ENNReal.ofReal (exp (t * ‖s.1‖)) := by fun_prop
  refine CoordExist.exists_stat measurable_stepK (ae_good P (K_ne hK)) mG (fun n => ?_) two_ne_zero ENNReal.ofReal_ne_top H
    ((0 : E), (⟨v, by simp [hv]⟩ : Dir E)) (fun j hj => ?_)
  · refine ⟨Metric.closedBall 0 (n / t) ×ˢ Set.univ, (isCompact_closedBall _ _).prod isCompact_univ, fun s hs => ?_⟩
    rw [Set.mem_prod]
    refine ⟨?_, trivial⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀' t0]
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (exp_pos _).le] at hs
    linarith [add_one_le_exp (t * ‖s.1‖)]
  · interval_cases j
    · exact ENNReal.ofReal_ne_top
    · rw [Function.iterate_one]
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (exp (t * h))) ENNReal.ofReal_ne_top (Op_le fun ω =>
        ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ t0.le)))
      have := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 ((0 : E), (⟨v, by simp [hv]⟩ : Dir E)) (K ω.1, ω.2)).1
      rwa [norm_zero, zero_add] at this

/-- The midpoint scalars `(|y|²/D, y·u/√D)`. -/
noncomputable def mobs {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : ℝ) (s : E × Dir E) : ℝ × ℝ :=
  (‖mid h s.1 s.2‖ ^ 2, ⟪mid h s.1 s.2, (s.2 : E)⟫)

theorem mobs_dist {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h0 : 0 ≤ h) (s : E × Dir E) (R Q : ℝ) :
    dist (mobs h s) (R + h * Q + h ^ 2 / 4, Q + h / 2) ≤ (1 + h) * dist (obs s) (R, Q) := by
  have e1 : (mobs h s).1 = (obs s).1 + h * (obs s).2 + h ^ 2 / 4 := by rw [mobs, norm_mid_sq, rr]
  have e2 : (mobs h s).2 = (obs s).2 + h / 2 := by
    rw [mobs, mid, inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, unit_dir]; simp [obs]
  have a := le_max_left (|(obs s).1 - R|) (|(obs s).2 - Q|)
  have b := le_max_right (|(obs s).1 - R|) (|(obs s).2 - Q|)
  have m0 : 0 ≤ max (|(obs s).1 - R|) (|(obs s).2 - Q|) := (abs_nonneg _).trans a
  rw [Prod.dist_eq, Prod.dist_eq, dist_eq, dist_eq, dist_eq, dist_eq, e1, e2]
  simp only
  generalize max (|(obs s).1 - R|) (|(obs s).2 - Q|) = m at *
  refine max_le ?_ ?_
  · rw [show (obs s).1 + h * (obs s).2 + h ^ 2 / 4 - (R + h * Q + h ^ 2 / 4) = ((obs s).1 - R) + h * ((obs s).2 - Q) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h0]
    nlinarith [mul_le_mul_of_nonneg_left b h0]
  · rw [show (obs s).2 + h / 2 - (Q + h / 2) = (obs s).2 - Q by ring]
    nlinarith [mul_nonneg h0 m0]

/-- **Concentration for anisotropic noise** (`ass:C`(iii), scalars). One `h₀` and one limit `R_σ` serve every `K`, and for each
bound `c` on `‖K‖²` one set of constants serves every dimension, every `K` and every stationary law. -/
theorem concentration {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) :
    ∃ h0, 0 < h0 ∧ ∃ C₀, 0 ≤ C₀ ∧ ∀ h σ T : ℝ, 0 < h → h ≤ h0 → 0 < σ → σ ^ 2 * h = 2 * γn → 0 ≤ T →
      1 / √(1 + T) = 1 - γr * h → ∃ Rs, 0 < Rs ∧ |Rs - 1| ≤ C₀ * h ∧ Fl h σ T (Rs, 0) = (Rs, 0) ∧ ∀ c : ℝ,
      -- a stationary law exists
      (∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D₀ ≤ d →
          ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stat (stepK h σ d κ ν K) (NL E) μ) ∧
      -- exponential moments of `|x|/√D`
      (∀ t : ℝ, 0 < t → ∃ B D₀ : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν →
          Nrm K c → D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
            ∫⁻ s, ENNReal.ofReal (exp (t * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal B) ∧
      -- the rate in `L^p`
      (∀ p : ℕ, p ≠ 0 → ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E]
        [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
          Stat (stepK h σ d κ ν K) (NL E) μ → ∫⁻ s, ENNReal.ofReal (dist (obs s) (Rs, 0) ^ p) ∂μ ≤
            ENNReal.ofReal (Cp * (1 / d + |ν ^ 2 * d ^ 2 - T|) ^ p)) ∧
      -- the probability of a fixed deviation
      (∀ p : ℕ, p ≠ 0 → ∀ η : ℝ, 0 < η → ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∃ δ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E]
        [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ →
          ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
            μ {s | η ≤ dist (obs s) (Rs, 0)} ≤ ENNReal.ofReal (Cp * (1 / d) ^ p)) := by
  obtain ⟨h0, h00, C₀, C00, H⟩ := AdaptedDistance.halving hγ hr
  refine ⟨h0, h00, C₀, C00, fun h σ T hh hh0 hσ hσγ hT hTγ => ?_⟩
  obtain ⟨Rs, R0, R1, fix, hc⟩ := H h σ T hh hh0 hσ hσγ hT hTγ
  refine ⟨Rs, R0, R1, fix, fun c => ⟨exists_stationary hh hσ hT c, fun t ht => ?_, fun p hp => ?_, fun p hp η hη => ?_⟩⟩
  · obtain ⟨rs, -, EM⟩ := exp_moment hh hσ hT c
    have p := θT_pos hT
    refine ⟨3 * exp (t * rs), max (D1 T c) (t / (θT T / (4 * h))), ?_⟩
    intro E _ _ _ _ _ d κ ν K P hK hd μ _ hμ
    refine fixed_moment ht.le ?_ (EM E d κ ν K P hK ((le_max_left _ _).trans hd) μ inferInstance hμ)
    have := (le_max_right _ _).trans hd
    rwa [div_le_iff₀' (by positivity)] at this
  · obtain ⟨Cp, Cp0, D₀, HR⟩ := rate hh hσ hT hc c hp
    refine ⟨2 ^ p * (Cp + Cp ^ p), by positivity, D₀, ?_⟩
    intro E _ _ _ _ _ d κ ν K P hK hd μ _ hμ
    exact moment_of_excess (fun s => dist_nonneg) Cp0 (by linarith [P.d4]) (abs_nonneg _) p
      (HR E d κ ν K P hK hd μ inferInstance hμ)
  · obtain ⟨Cp, Cp0, D₀, HR⟩ := rate hh hσ hT hc c hp
    refine ⟨Cp * (2 / η) ^ p, by positivity, D₀, η / (2 * (Cp + 1)), by positivity, ?_⟩
    intro E _ _ _ _ _ d κ ν K P hK hd hδ μ _ hμ
    refine prob_of_excess (measurable_obs.dist measurable_const) Cp0 (by linarith [P.d4]) hη ?_ p
      (HR E d κ ν K P hK hd μ inferInstance hμ)
    calc Cp * |ν ^ 2 * d ^ 2 - T| ≤ (Cp + 1) * (η / (2 * (Cp + 1))) := by gcongr; linarith
      _ = η / 2 := by field_simp

end RTS.CoordConcentration
