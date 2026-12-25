import RTS.Concentration.FixedStep.ConditionalStepMean

/-!
# The mean radius to order `1/D` (paper: `thm:concentration`(iv))
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.MeanRate

open Sampler LyapunovStep PlanarStep NoisyStep StepNoise StepMoments StepDrift LimitMap AdaptedDistance
  Concentration ConcentrationRate SecondOrder MeanStep

variable {h σ T M : ℝ}

theorem Fl_smooth2 (h0 : 0 < h) (hσ : 0 < σ) {z : ℝ × ℝ} (hz : z.2 ^ 2 ≤ z.1) :
    ContDiffAt ℝ 2 (Fl h σ T) z := by
  have hs : 0 < σ ^ 2 * h ^ 2 := by positivity
  have x0 := xx_pos' (h := h) hs hz
  have cX : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => xx h (σ ^ 2 * h ^ 2) z.1 z.2) z := by
    unfold xx rr; fun_prop
  have c1 := (smooth_a1 x0).comp z cX
  have c2 := (smooth_a2 x0).comp z cX
  have c3 := (contDiff_cosh.contDiffAt.comp _ (contDiffAt_sqrt (n := 2) x0.ne')).comp z cX
  simp only [Function.comp_def] at c1 c2 c3
  have cp : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => pp h z.2) z := by unfold pp; fun_prop
  have cr : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => rr h z.1 z.2) z := by unfold rr; fun_prop
  have cz : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => ZZ h (σ ^ 2 * h ^ 2) z.1 z.2) z := by
    unfold ZZ; fun_prop
  have ce : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => ee h (σ ^ 2 * h ^ 2) z.1 z.2) z := by
    unfold ee
    exact cp.sub (ContDiffAt.div (by fun_prop) cz (ZZ_pos' h0 hs hz).ne')
  unfold Fl F1 F2
  exact ContDiffAt.prodMk (by fun_prop) (by fun_prop)

section one
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem obs_norm (s : E × Dir E) : ‖obs s‖ ≤ 1 + ‖s.1‖ ^ 2 := by
  have := obs_le s
  have e : (obs s).1 = ‖s.1‖ ^ 2 := rfl
  rw [Prod.norm_def, norm_eq_abs, norm_eq_abs, e, abs_of_nonneg (sq_nonneg _)]
  rw [e] at this
  exact max_le (by linarith) (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ‖s.1‖]) (by positivity))

theorem obs_step_norm (h0 : 0 < h) {d κ ν : ℝ} (s : E × Dir E) (ω : E × E) :
    ‖obs (step h σ d κ ν s ω)‖ ≤ 1 + (‖s.1‖ + h) ^ 2 := by
  refine (obs_norm _).trans ?_
  have := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s ω).1
  gcongr

theorem measurable_step_right {d κ ν : ℝ} (s : E × Dir E) :
    Measurable fun ω : E × E => obs (step h σ d κ ν s ω) := by
  have c : ∀ f : (E × Dir E) × (E × E) → E × Dir E, Measurable f →
    Measurable fun ω : E × E => f (s, ω) := fun f hf => hf.comp measurable_prodMk_left
  exact measurable_obs.comp (c (fun p => step h σ d κ ν p.1 p.2) measurable_step)

theorem integrable_step (h0 : 0 < h) {d κ ν : ℝ} (s : E × Dir E) :
    Integrable (fun ω : E × E => obs (step h σ d κ ν s ω)) (NL E) :=
  Integrable.of_bound (measurable_step_right s).aestronglyMeasurable _
    (.of_forall fun ω => obs_step_norm h0 s ω)

end one

set_option maxHeartbeats 1000000 in
theorem step_mean (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hM : 0 ≤ M) : ∃ C, 0 ≤ C ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → ∀ s : E × Dir E, ‖s.1‖ ≤ M →
      ‖∫ ω, obs (step h σ d κ ν s ω) ∂NL E - Fl h σ T (obs s)‖ ≤
        C * (1 / d ^ 2 + |ν ^ 2 * d ^ 2 - T|) := by
  obtain ⟨C1, C10, H1⟩ := kick_mean (T := T) h0 hσ hM
  obtain ⟨C2, C20, H2⟩ := refresh_mean (h := h) (σ := σ) hT (by positivity : 0 ≤ M + h)
  refine ⟨h * C1 + (C2 + C1), by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν P s hs
  have k1 := H1 E d κ ν P s hs
  obtain ⟨ε, hε⟩ : ∃ ε, ε = |ν ^ 2 * d ^ 2 - T| := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  rw [← hε]
  have p0 : 0 ≤ 1 / d ^ 2 := by positivity
  have ii := integrable_step (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s
  have mK : Measurable fun ζ : E => ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ :=
    measurable_const.inner (measurable_subtypeVal.comp (measurable_dirK_right s))
  have bK : ∀ ζ : E, |⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫| ≤ ‖mid h s.1 s.2‖ := fun ζ => by
    have := abs_real_inner_le_norm (mid h s.1 s.2) (dirK h σ d κ s.1 s.2 ζ : E)
    rwa [unit_dir, mul_one] at this
  have iK : Integrable (fun ζ : E => ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫) (stdGaussian E) :=
    integrable_bdd mK bK
  have e : ∫ ω, obs (step h σ d κ ν s ω) ∂NL E =
      (∫ ω, (obs (step h σ d κ ν s ω)).1 ∂NL E, ∫ ω, (obs (step h σ d κ ν s ω)).2 ∂NL E) :=
    integral_pair ii.fst ii.snd
  have f1 : ∫ ω, (obs (step h σ d κ ν s ω)).1 ∂NL E = rr h (obs s).1 (obs s).2 +
      h * ∫ ζ, ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ ∂stdGaussian E + h ^ 2 / 4 := by
    rw [NL, integral_prod _ ii.fst]
    simp only [step_fst, integral_const, probReal_univ, one_smul]
    have e : (fun ζ : E => rr h (obs s).1 (obs s).2 +
        h * ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ + h ^ 2 / 4) = fun ζ =>
          h * ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ +
            (rr h (obs s).1 (obs s).2 + h ^ 2 / 4) := by funext ζ; ring
    rw [e, integral_add (iK.const_mul h) (integrable_const _), integral_const_mul]
    simp only [integral_const, probReal_univ, one_smul]; ring
  have i2 := ii.snd
  have f2 : |∫ ω, (obs (step h σ d κ ν s ω)).2 ∂NL E -
      (∫ ζ, ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ ∂stdGaussian E + h / 2) / √(1 + T)| ≤
        C2 * (1 / d ^ 2 + ε) := by
    rw [NL] at i2 ⊢
    rw [integral_prod _ i2]
    have i3 : Integrable (fun ζ : E => (⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ + h / 2) /
      √(1 + T)) (stdGaussian E) := (iK.add (integrable_const _)).div_const _
    have e3 : (∫ ζ, ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ ∂stdGaussian E + h / 2) / √(1 + T) =
        ∫ ζ, (⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ + h / 2) / √(1 + T) ∂stdGaussian E := by
      rw [integral_div, integral_add iK (integrable_const _)]; simp
    rw [e3, ← integral_sub i2.integral_prod_left i3]
    have := norm_integral_le_of_norm_le_const (μ := stdGaussian E) (C := C2 * (1 / d ^ 2 + ε))
      (f := fun ζ : E => ∫ ζ', (obs (step h σ d κ ν s (ζ, ζ'))).2 ∂stdGaussian E -
        (⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ + h / 2) / √(1 + T)) (.of_forall fun ζ => ?_)
    · simpa using this
    · have r := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s (ζ, 0)).1
      have := H2 E d κ ν P (mid h s.1 s.2 + (h / 2) • (dirK h σ d κ s.1 s.2 ζ : E),
        dirK h σ d κ s.1 s.2 ζ) (r.trans (by linarith))
      have e4 : ⟪mid h s.1 s.2 + (h / 2) • (dirK h σ d κ s.1 s.2 ζ : E),
          (dirK h σ d κ s.1 s.2 ζ : E)⟫ = ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ + h / 2 := by
        rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, unit_dir]; simp
      simp only [e4, ← hε] at this
      exact this
  have s1 : 1 ≤ √(1 + T) := one_le_sqrt.mpr (by linarith)
  have k1' : C1 / d ^ 2 ≤ C1 * (1 / d ^ 2 + ε) := by
    have : 0 ≤ C1 * ε := by positivity
    calc _ = C1 * (1 / d ^ 2) := by ring
      _ ≤ _ := by linarith
  have q0 : 0 ≤ 1 / d ^ 2 + ε := by positivity
  rw [e, Prod.norm_def, norm_eq_abs, norm_eq_abs]
  generalize ∫ ζ, ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ ∂stdGaussian E = m at *
  refine max_le ?_ ?_
  · have : ((∫ ω, (obs (step h σ d κ ν s ω)).1 ∂NL E, ∫ ω, (obs (step h σ d κ ν s ω)).2 ∂NL E) -
        Fl h σ T (obs s)).1 = h * (m - ee h (σ ^ 2 * h ^ 2) (obs s).1 (obs s).2) := by
      simp only [Prod.fst_sub, Fl, F1, f1]; ring
    rw [this, abs_mul, abs_of_pos h0]
    have := mul_le_mul_of_nonneg_left (k1.trans k1') h0.le
    nlinarith [mul_nonneg C20 q0, mul_nonneg C10 q0]
  · have : ((∫ ω, (obs (step h σ d κ ν s ω)).1 ∂NL E, ∫ ω, (obs (step h σ d κ ν s ω)).2 ∂NL E) -
        Fl h σ T (obs s)).2 = (∫ ω, (obs (step h σ d κ ν s ω)).2 ∂NL E - (m + h / 2) / √(1 + T)) +
          (m - ee h (σ ^ 2 * h ^ 2) (obs s).1 (obs s).2) / √(1 + T) := by
      simp only [Prod.snd_sub, Fl, F2]; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have : |(m - ee h (σ ^ 2 * h ^ 2) (obs s).1 (obs s).2) / √(1 + T)| ≤ C1 * (1 / d ^ 2 + ε) := by
      rw [abs_div, abs_of_pos (by linarith : 0 < √(1 + T))]
      exact (div_le_self (abs_nonneg _) s1).trans (k1.trans k1')
    nlinarith [mul_nonneg (mul_nonneg h0.le C10) q0]

/-- `I - F'(c)` is invertible when `F` halves distances to `c` near `c` after finitely many steps. -/
theorem inverse {F : ℝ × ℝ → ℝ × ℝ} {A : ℝ × ℝ →L[ℝ] ℝ × ℝ} {c : ℝ × ℝ} (hA : HasFDerivAt F A c)
    (hc : F c = c) {n : ℕ} (hn : ∀ᶠ z in nhds c, dist (F^[n] z) c ≤ 2⁻¹ * dist z c) :
    ∃ B : ℝ × ℝ →L[ℝ] ℝ × ℝ, ∀ x, B (x - A x) = x := by
  have hc' : F^[n] c = c := Function.iterate_fixed hc n
  have h1 : ‖A ^ n‖ ≤ 2⁻¹ := (hA.iterate hc n).le_of_lip' (by norm_num) (by
    filter_upwards [hn] with z hz
    rwa [hc', ← dist_eq_norm, ← dist_eq_norm])
  have inj : Function.Injective ((1 - A : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv : A v = v := by
      have : v - A v = 0 := by simpa using hv
      exact (sub_eq_zero.mp this).symm
    have hk : ∀ k : ℕ, (A ^ k) v = v := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ]
        change (A ^ k) (A v) = v
        rw [hv, ih]
    have := (A ^ n).le_opNorm v
    rw [hk] at this
    have : ‖v‖ ≤ 2⁻¹ * ‖v‖ := this.trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    exact norm_le_zero_iff.mp (by linarith)
  let e := LinearEquiv.ofInjectiveEndo _ inj
  refine ⟨LinearMap.toContinuousLinearMap (e.symm : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ), fun x => ?_⟩
  have : e x = x - A x := by simp [e]
  rw [← this]; simp

/-- The part of the exponential moment beyond a fixed radius is `O(1/D)`. -/
theorem tail (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) : ∃ M, 0 ≤ M ∧ ∃ K, 0 ≤ K ∧ ∃ D₀, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
      ∫⁻ s, ENNReal.ofReal (exp ‖s.1‖) ∂μ ≠ ∞ ∧
      ∫⁻ s, ENNReal.ofReal ({s : E × Dir E | M < ‖s.1‖}.indicator (fun s => exp ‖s.1‖) s) ∂μ ≤
        ENNReal.ofReal (K / d ^ 2) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / (20 * (T + 1)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : (T + 1) * θ ≤ 1 / 20 := by rw [hθ]; exact le_of_eq (by field_simp)
  obtain ⟨rs, rs0, EM⟩ := exp_moment (T := T) h0 hσ θ
  refine ⟨rs + 1, by positivity, exp (rs + 1) * 2 * (2 * (4 * h / θ) ^ 2), by positivity,
    max (400 / θ) (4 * h / θ), ?_⟩
  intro E _ _ _ _ _ d κ ν P hd μ _ hμ
  have hd1 : 400 ≤ θ * d := by
    have := (le_max_left _ _).trans hd; rwa [div_le_iff₀' θ0] at this
  have hd2 : 4 * h ≤ θ * d := by
    have := (le_max_right _ _).trans hd; rwa [div_le_iff₀' θ0] at this
  have d0 : 0 < d := by linarith [P.d4]
  obtain ⟨t, ht⟩ : ∃ t, t = θ * d / (4 * h) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have pt : 1 ≤ t := by rw [ht, le_div_iff₀ (by positivity)]; linarith
  have em := EM E d κ ν P θ0 θ1 t (1 / 2) t0.le (by norm_num) (by rw [ht]; exact half_coeff h0 hd1) μ
    inferInstance hμ
  have mE : Measurable fun s : E × Dir E => ENNReal.ofReal (exp (t * ‖s.1‖)) := by fun_prop
  refine ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_trans (lintegral_mono fun s =>
    ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (le_mul_of_one_le_left (norm_nonneg _) pt))) em), ?_⟩
  calc _ ≤ ∫⁻ s : E × Dir E, ENNReal.ofReal (exp (rs + 1) * exp (-(t * (rs + 1)))) *
        ENNReal.ofReal (exp (t * ‖s.1‖)) ∂μ := by
        refine lintegral_mono fun s => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        by_cases hs : rs + 1 < ‖s.1‖
        · rw [Set.indicator_of_mem (by exact hs), ← exp_add, ← exp_add]
          exact exp_le_exp.mpr (by nlinarith)
        · rw [Set.indicator_of_notMem (by exact hs)]; positivity
    _ ≤ ENNReal.ofReal (exp (rs + 1) * exp (-(t * (rs + 1)))) *
          ENNReal.ofReal (exp (t * rs) / (1 - 1 / 2)) := by
        rw [lintegral_const_mul _ mE]; exact mul_le_mul_right em _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : exp (-(t * (rs + 1))) * exp (t * rs) = exp (-t) := by
          rw [← exp_add]; congr 1; ring
        have e2 : exp (-t) ≤ 2 * (4 * h / θ) ^ 2 / d ^ 2 := by
          have k := pow_div_factorial_le_exp t t0.le 2
          have k2 : (4 * h / θ) ^ 2 / d ^ 2 = (1 / t) ^ 2 := by rw [ht]; field_simp
          calc exp (-t) = 1 / exp t := by rw [exp_neg, one_div]
            _ ≤ 1 / (t ^ 2 / (2 ! : ℕ)) := one_div_le_one_div_of_le (by positivity) k
            _ = 2 * (1 / t) ^ 2 := by simp [Nat.factorial]; field_simp
            _ = _ := by rw [← k2]; ring
        calc _ = exp (rs + 1) * 2 * (exp (-(t * (rs + 1))) * exp (t * rs)) := by ring
          _ ≤ exp (rs + 1) * 2 * (2 * (4 * h / θ) ^ 2 / d ^ 2) := by rw [e1]; gcongr
          _ = _ := by ring

set_option maxHeartbeats 2000000 in
/-- The mean of `(|x|²/D, x·u/√D)` under any stationary law is `c + O(1/D + |ν²D - T|)`. -/
theorem mean_rate (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) {c : ℝ × ℝ} (hcX : c.2 ^ 2 < c.1)
    (hfix : Fl h σ T c = c)
    (hc : ∀ M, ∃ n, n ≠ 0 ∧ ∀ z ∈ XM M, dist ((Fl h σ T)^[n] z) c ≤ 2⁻¹ * dist z c) :
    ∃ C, 0 ≤ C ∧ ∃ D₀, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
      Integrable obs μ ∧ ‖∫ s, obs s ∂μ - c‖ ≤ C * (1 / d ^ 2 + |ν ^ 2 * d ^ 2 - T|) := by
  obtain ⟨M₁, M10, K, K0, D1, TL⟩ := tail (T := T) h0 hσ hT
  obtain ⟨M, hM⟩ : ∃ M, M = max M₁ √c.1 := ⟨_, rfl⟩
  have MM : M₁ ≤ M := by rw [hM]; exact le_max_left _ _
  have M0 : 0 ≤ M := M10.trans MM
  have c0 : 0 < c.1 := lt_of_le_of_lt (sq_nonneg _) hcX
  have cK : c ∈ XM (M ^ 2) := ⟨hcX.le, by
    rw [← sq_sqrt c0.le]; exact pow_le_pow_left₀ (sqrt_nonneg _) (by rw [hM]; exact le_max_right _ _) 2⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fderiv ℝ (Fl h σ T) c := ⟨_, rfl⟩
  have dA : HasFDerivAt (Fl h σ T) A c := by
    rw [hA]; exact ((Fl_smooth2 h0 hσ hcX.le).differentiableAt (by norm_num)).hasFDerivAt
  obtain ⟨B, hB⟩ : ∃ B : ℝ × ℝ →L[ℝ] ℝ × ℝ, ∀ x, B (x - A x) = x := by
    obtain ⟨n, -, Hn⟩ := hc (c.1 + 1)
    refine inverse dA hfix (n := n) ?_
    have o1 : ∀ᶠ z : ℝ × ℝ in nhds c, z.2 ^ 2 < z.1 :=
      (isOpen_lt (f := fun z : ℝ × ℝ => z.2 ^ 2) (g := fun z => z.1) (by fun_prop)
        (by fun_prop)).mem_nhds hcX
    have o2 : ∀ᶠ z : ℝ × ℝ in nhds c, z.1 < c.1 + 1 :=
      (isOpen_lt (f := fun z : ℝ × ℝ => z.1) (g := fun _ => c.1 + 1) (by fun_prop)
        (by fun_prop)).mem_nhds (by simp)
    filter_upwards [o1, o2] with z h1 h2 using Hn z ⟨h1.le, h2.le⟩
  obtain ⟨C1, C10, H1⟩ := step_mean h0 hσ hT M0
  obtain ⟨C2, C20, -, H2⟩ := taylor2 (XM_compact (M ^ 2)) (XM_convex (M ^ 2))
    (fun z hz => Fl_smooth2 (T := T) h0 hσ hz.1)
  obtain ⟨C3, C30, D2, H3⟩ := rate h0 hσ hT hc two_ne_zero
  obtain ⟨A3, hA3⟩ : ∃ A3, A3 = 2 * exp h + ‖c‖ + ‖A‖ * (2 + ‖c‖) := ⟨_, rfl⟩
  have A30 : 0 ≤ A3 := by rw [hA3]; positivity
  refine ⟨‖B‖ * (C1 + C2 * (2 * C3) + A3 * K), by positivity, max D1 D2, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd μ _ hμ
  have d0 : 0 < d := by linarith [P.d4]
  obtain ⟨tl1, tl2⟩ := TL E d κ ν P ((le_max_left _ _).trans hd) μ inferInstance hμ
  have h3 := H3 E d κ ν P ((le_max_right _ _).trans hd) μ inferInstance hμ
  obtain ⟨ε, hε⟩ : ∃ ε, ε = |ν ^ 2 * d ^ 2 - T| := ⟨_, rfl⟩
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  have ε1 : ε ≤ 1 := by rw [hε]; exact P.hνT
  have p0 : 0 ≤ 1 / d ^ 2 := by positivity
  rw [← hε] at h3 ⊢
  have qe : ∀ x : ℝ, 0 ≤ x → 1 + x ^ 2 ≤ 2 * exp x := fun x hx => by
    have := quadratic_le_exp_of_nonneg hx; nlinarith
  have mo : AEStronglyMeasurable (obs : E × Dir E → ℝ × ℝ) μ := measurable_obs.aestronglyMeasurable
  have iE : Integrable (fun s : E × Dir E => exp ‖s.1‖) μ := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun s => (exp_pos _).le)]
    exact tl1.lt_top
  have io : Integrable (obs : E × Dir E → ℝ × ℝ) μ :=
    (iE.const_mul 2).mono' mo (.of_forall fun s => (obs_norm s).trans (qe _ (norm_nonneg _)))
  refine ⟨io, ?_⟩
  have msr : Measurable fun p : (E × Dir E) × (E × E) => obs (step h σ d κ ν p.1 p.2) :=
    measurable_obs.comp measurable_step
  have ip : Integrable (fun p : (E × Dir E) × (E × E) => obs (step h σ d κ ν p.1 p.2))
      (μ.prod (NL E)) := by
    have : Integrable (obs : E × Dir E → ℝ × ℝ)
      ((μ.prod (NL E)).map fun p => step h σ d κ ν p.1 p.2) := by rw [hμ]; exact io
    exact (integrable_map_measure measurable_obs.aestronglyMeasurable
      measurable_step.aemeasurable).mp this
  have st : ∫ s, obs s ∂μ = ∫ s, ∫ ω, obs (step h σ d κ ν s ω) ∂NL E ∂μ := by
    conv_lhs => rw [← hμ]
    rw [integral_map measurable_step.aemeasurable measurable_obs.aestronglyMeasurable,
      integral_prod _ ip]
  obtain ⟨r, hr⟩ : ∃ r : E × Dir E → ℝ × ℝ, r = fun s =>
    ∫ ω, obs (step h σ d κ ν s ω) ∂NL E - c - A (obs s - c) := ⟨_, rfl⟩
  have ioc : Integrable (fun s : E × Dir E => obs s - c) μ := io.sub (integrable_const _)
  have iA : Integrable (fun s : E × Dir E => A (obs s - c)) μ := A.integrable_comp ioc
  have iS := ip.integral_prod_left
  have iSc : Integrable (fun s : E × Dir E => ∫ ω, obs (step h σ d κ ν s ω) ∂NL E - c) μ :=
    iS.sub (integrable_const _)
  have ir : Integrable r μ := by rw [hr]; exact iSc.sub iA
  have me : ∫ s, obs s ∂μ - c = A (∫ s, obs s ∂μ - c) + ∫ s, r s ∂μ := by
    have a1 : ∫ s, (obs s - c) ∂μ = ∫ s, obs s ∂μ - c := by
      rw [integral_sub io (integrable_const _)]; simp
    have a2 : ∫ s, A (obs s - c) ∂μ = A (∫ s, obs s ∂μ - c) := by
      rw [← a1]; exact A.integral_comp_comm ioc
    rw [hr, integral_sub iSc iA, a2, integral_sub iS (integrable_const _), ← st]; simp
  refine (StationaryRate.mean_error A B hB me).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have bd : ∀ s, ‖r s‖ ≤ C1 * (1 / d ^ 2 + ε) + C2 * dist (obs s) c ^ 2 +
      A3 * {s : E × Dir E | M₁ < ‖s.1‖}.indicator (fun s => exp ‖s.1‖) s := by
    intro s
    have i0 : 0 ≤ {s : E × Dir E | M₁ < ‖s.1‖}.indicator (fun s => exp ‖s.1‖) s :=
      Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
    rcases le_or_gt ‖s.1‖ M with hs | hs
    · have os : obs s ∈ XM (M ^ 2) := ⟨obs_le s, pow_le_pow_left₀ (norm_nonneg _) hs 2⟩
      have k1 := H1 E d κ ν P s hs
      have k2 := H2 c cK _ os
      rw [hfix, ← hA, ← dist_eq_norm (obs s) c] at k2
      rw [← hε] at k1
      have e : r s = (∫ ω, obs (step h σ d κ ν s ω) ∂NL E - Fl h σ T (obs s)) +
          (Fl h σ T (obs s) - c - A (obs s - c)) := by simp only [hr]; abel
      rw [e]
      refine (norm_add_le _ _).trans ?_
      have := mul_nonneg A30 i0; linarith
    · have hs' : s ∈ {s : E × Dir E | M₁ < ‖s.1‖} := lt_of_le_of_lt MM hs
      rw [Set.indicator_of_mem hs']
      have E1 : 1 ≤ exp ‖s.1‖ := one_le_exp (norm_nonneg _)
      have k1 : ‖∫ ω, obs (step h σ d κ ν s ω) ∂NL E‖ ≤ 2 * exp h * exp ‖s.1‖ := by
        have := norm_integral_le_of_norm_le_const (μ := NL E)
          (.of_forall fun ω => obs_step_norm (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s ω)
        rw [probReal_univ, mul_one] at this
        refine this.trans ((qe _ (by positivity)).trans_eq ?_)
        rw [exp_add]; ring
      have k2 : ‖A (obs s - c)‖ ≤ ‖A‖ * (2 + ‖c‖) * exp ‖s.1‖ := by
        refine (A.le_opNorm _).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (norm_nonneg _)
        have := (obs_norm s).trans (qe _ (norm_nonneg _))
        nlinarith [norm_nonneg c]
      have k3 : ‖r s‖ ≤ ‖∫ ω, obs (step h σ d κ ν s ω) ∂NL E‖ + ‖c‖ + ‖A (obs s - c)‖ := by
        rw [hr]; exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      have k4 : ‖c‖ ≤ ‖c‖ * exp ‖s.1‖ := le_mul_of_one_le_right (norm_nonneg _) E1
      have k5 : 0 ≤ C1 * (1 / d ^ 2 + ε) + C2 * dist (obs s) c ^ 2 := by positivity
      rw [hA3]; linarith
  have md : Measurable fun s : E × Dir E => ENNReal.ofReal (dist (obs s) c ^ 2) :=
    ((measurable_obs.dist measurable_const).pow_const 2).ennreal_ofReal
  have mi : Measurable fun s : E × Dir E =>
      ENNReal.ofReal ({s : E × Dir E | M₁ < ‖s.1‖}.indicator (fun s => exp ‖s.1‖) s) :=
    (Measurable.indicator (by fun_prop) (measurableSet_lt measurable_const (by fun_prop))).ennreal_ofReal
  refine (norm_integral_le_lintegral_norm r).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  calc _ ≤ ∫⁻ s, (ENNReal.ofReal (C1 * (1 / d ^ 2 + ε)) + ENNReal.ofReal C2 *
          ENNReal.ofReal (dist (obs s) c ^ 2) + ENNReal.ofReal A3 *
          ENNReal.ofReal ({s : E × Dir E | M₁ < ‖s.1‖}.indicator (fun s => exp ‖s.1‖) s)) ∂μ := by
        refine lintegral_mono fun s => ?_
        have i0 : 0 ≤ {s : E × Dir E | M₁ < ‖s.1‖}.indicator (fun s => exp ‖s.1‖) s :=
          Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
        rw [← ENNReal.ofReal_mul C20, ← ENNReal.ofReal_mul A30, ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (mul_nonneg A30 i0)]
        exact ENNReal.ofReal_le_ofReal (bd s)
    _ ≤ ENNReal.ofReal (C1 * (1 / d ^ 2 + ε)) + ENNReal.ofReal C2 *
          ENNReal.ofReal (C3 * (1 / d + ε) ^ 2) + ENNReal.ofReal A3 * ENNReal.ofReal (K / d ^ 2) := by
        rw [lintegral_add_right _ (mi.const_mul _), lintegral_add_right _ (md.const_mul _),
          lintegral_const_mul _ mi, lintegral_const_mul _ md, lintegral_const, measure_univ, mul_one]
        gcongr
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul C20, ← ENNReal.ofReal_mul A30, ← ENNReal.ofReal_add (by positivity)
          (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have k : (1 / d + ε) ^ 2 ≤ 2 * (1 / d ^ 2 + ε) := by
          have : 1 / d ^ 2 = (1 / d) ^ 2 := by ring
          rw [this]; nlinarith [sq_nonneg (1 / d - ε)]
        have k2 : K / d ^ 2 ≤ K * (1 / d ^ 2 + ε) := by
          have : 0 ≤ K * ε := by positivity
          calc _ = K * (1 / d ^ 2) := by ring
            _ ≤ _ := by linarith
        calc _ ≤ C1 * (1 / d ^ 2 + ε) + C2 * (C3 * (2 * (1 / d ^ 2 + ε))) +
              A3 * (K * (1 / d ^ 2 + ε)) := by gcongr
          _ = _ := by ring

end RTS.MeanRate
