import RTS.Bias.ReferenceSamplers.HmcResonance

/-!
# Noisy HMC at small steps and at resonance (paper: `thm:hmc`)

* `coefficient`: at fixed `ϑ = K h` with `sin ϑ ≠ 0` the coefficient of `σ²` in the endpoint variance is `𝓗(ϑ) h + O(h³)`.
* `small_step`: the stationary law with this expansion of its variance.
* `no_stationary`: at resonance no probability law is stationary when `σ ≠ 0`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology

namespace RTS.HmcSmallStep

open Reference

/-- `𝓗(ϑ) = (2ϑ - sin 2ϑ)/(4 sin² ϑ)`. -/
noncomputable def HH (ϑ : ℝ) : ℝ := (2 * ϑ - sin (2 * ϑ)) / (4 * sin ϑ ^ 2)

/-- The coefficient as a function of the angle and of `1/χ`, divided by `h`. -/
noncomputable def G (ϑ : ℝ) (w : ℝ × ℝ) : ℝ := (ϑ - w.2 * (sin w.1 * cos w.1)) / (2 * sin w.1 ^ 2)

theorem G_at {ϑ : ℝ} (hs : sin ϑ ≠ 0) : G ϑ (ϑ, 1) = HH ϑ := by
  rw [G, HH, sin_two_mul]; field_simp; ring

theorem arcsin_near {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : x ≤ arcsin x ∧ arcsin x ≤ x + x ^ 3 := by
  have k1 : x ^ 2 ≤ 1 / 4 := by nlinarith
  have k3 : x ^ 3 ≤ x / 4 := by nlinarith
  have p3 : 0 ≤ x ^ 3 := by positivity
  constructor
  · have h2 := arcsin_nonneg.mpr h0
    calc x = sin (arcsin x) := (sin_arcsin (by linarith) (by linarith)).symm
      _ ≤ arcsin x := sin_le h2
  · refine (arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩).mpr ?_
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · have h3 := sin_gt_sub_cube (by positivity : 0 < x + x ^ 3)
      have h4 : (x + x ^ 3) ^ 3 ≤ 6 * x ^ 3 := by
        have : x + x ^ 3 ≤ 5 / 4 * x := by linarith
        have := pow_le_pow_left₀ (by positivity) this 3
        nlinarith
      linarith

theorem chi_near {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) : |1 / √(1 - h ^ 2 / 4) - 1| ≤ h ^ 2 := by
  have k : h ^ 2 ≤ 1 := by nlinarith
  have p : 0 < h ^ 2 := by positivity
  obtain ⟨y, hy⟩ : ∃ y, y = √(1 - h ^ 2 / 4) := ⟨_, rfl⟩
  have y2 : y ^ 2 = 1 - h ^ 2 / 4 := by rw [hy]; exact sq_sqrt (by linarith)
  have y0 : 0 < y := by rw [hy]; exact sqrt_pos.mpr (by linarith)
  have y1 : y ≤ 1 := by nlinarith
  have y3 : 1 - h ^ 2 / 4 ≤ y := by nlinarith
  rw [← hy, abs_of_nonneg (by rw [sub_nonneg, le_div_iff₀ y0]; linarith), div_sub_one y0.ne', div_le_iff₀ y0]
  nlinarith

/-- **The coefficient of the noise bias at small steps.** -/
theorem coefficient {ϑ : ℝ} (hϑ : 0 < ϑ) (hs : sin ϑ ≠ 0) : ∃ C h₀, 0 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ (K : ℕ) (h : ℝ), 0 < h → h ≤ h₀ →
    K * h = ϑ → sin (K * (2 * arcsin (h / 2))) ≠ 0 ∧
      |(K * h ^ 2 - h / √(1 - h ^ 2 / 4) * sin (K * (2 * arcsin (h / 2))) * cos (K * (2 * arcsin (h / 2)))) /
        (2 * sin (K * (2 * arcsin (h / 2))) ^ 2) - HH ϑ * h| ≤ C * h ^ 3 := by
  -- `G` is differentiable at `(ϑ, 1)`
  have dG : DifferentiableAt ℝ (G ϑ) (ϑ, 1) := by
    have d1 : DifferentiableAt ℝ (fun w : ℝ × ℝ => ϑ - w.2 * (sin w.1 * cos w.1)) (ϑ, 1) := by fun_prop
    have d2 : DifferentiableAt ℝ (fun w : ℝ × ℝ => 2 * sin w.1 ^ 2) (ϑ, 1) := by fun_prop
    have d3 : 2 * sin ((ϑ, (1 : ℝ)) : ℝ × ℝ).1 ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero _ hs)
    have e : G ϑ = fun w : ℝ × ℝ => (ϑ - w.2 * (sin w.1 * cos w.1)) * (2 * sin w.1 ^ 2)⁻¹ := by
      funext w; rw [G, div_eq_mul_inv]
    rw [e]
    exact d1.fun_mul (d2.fun_inv d3)
  obtain ⟨c, hc⟩ := dG.hasFDerivAt.isBigO_sub.bound
  have hc' : ∀ᶠ w : ℝ × ℝ in 𝓝 (ϑ, 1), sin w.1 ≠ 0 :=
    (continuous_sin.comp continuous_fst).continuousAt.eventually_ne hs
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp (hc.and hc')
  refine ⟨|c| * (ϑ + 1), min 1 (r / (ϑ + 2)), by positivity, by positivity, min_le_left _ _, ?_⟩
  intro K h h0 hh hK
  have h1 : h ≤ 1 := hh.trans (min_le_left _ _)
  have h2 : h * (ϑ + 2) ≤ r := by rw [← le_div_iff₀ (by positivity)]; exact hh.trans (min_le_right _ _)
  obtain ⟨a1, a2⟩ := arcsin_near (by positivity : 0 ≤ h / 2) (by linarith)
  have q := chi_near h0 h1
  obtain ⟨Θ, hΘ⟩ : ∃ Θ, Θ = K * (2 * arcsin (h / 2)) := ⟨_, rfl⟩
  have K0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have b1 : |Θ - ϑ| ≤ ϑ * h ^ 2 := by
    rw [abs_le]
    have e1 := mul_le_mul_of_nonneg_left a1 K0
    have e2 := mul_le_mul_of_nonneg_left a2 K0
    have e3 : (K : ℝ) * (h / 2 + (h / 2) ^ 3) = ϑ / 2 + ϑ * h ^ 2 / 8 := by rw [← hK]; ring
    have e4 : (K : ℝ) * (h / 2) = ϑ / 2 := by rw [← hK]; ring
    have : 0 ≤ ϑ * h ^ 2 := by positivity
    constructor <;> rw [hΘ] <;> nlinarith
  have d : dist (Θ, 1 / √(1 - h ^ 2 / 4)) (ϑ, 1) ≤ (ϑ + 1) * h ^ 2 := by
    have : 0 ≤ ϑ * h ^ 2 := by positivity
    have : 0 ≤ h ^ 2 := by positivity
    rw [Prod.dist_eq, dist_eq, dist_eq]; exact max_le (by linarith) (by linarith)
  have d' : dist (Θ, 1 / √(1 - h ^ 2 / 4)) (ϑ, 1) < r := by
    refine d.trans_lt ?_
    have : h ^ 2 ≤ h := by nlinarith
    nlinarith
  obtain ⟨g1, g2⟩ := hr d'
  rw [← hΘ]
  refine ⟨g2, ?_⟩
  have g2 : sin Θ ≠ 0 := g2
  have e : (K * h ^ 2 - h / √(1 - h ^ 2 / 4) * sin Θ * cos Θ) / (2 * sin Θ ^ 2) - HH ϑ * h =
      h * (G ϑ (Θ, 1 / √(1 - h ^ 2 / 4)) - G ϑ (ϑ, 1)) := by
    rw [G_at hs, G, ← hK]; ring
  rw [e, abs_mul, abs_of_pos h0]
  rw [norm_eq_abs, ← dist_eq_norm] at g1
  have : c * dist (Θ, 1 / √(1 - h ^ 2 / 4)) (ϑ, 1) ≤ |c| * ((ϑ + 1) * h ^ 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) dist_nonneg).trans (mul_le_mul_of_nonneg_left d (abs_nonneg c))
  calc _ ≤ h * (|c| * ((ϑ + 1) * h ^ 2)) := mul_le_mul_of_nonneg_left (g1.trans this) h0.le
    _ = _ := by ring

/-- `thm:hmc`: at fixed `ϑ = K h`, `sin ϑ ≠ 0`, the only stationary law is `N(0, (1 + b) I)` with
`b = -h²/4 + 𝓗(ϑ) σ² h + O(σ² h³)`, uniformly in `σ` and in the dimension. -/
theorem small_step {ϑ : ℝ} (hϑ : 0 < ϑ) (hs : sin ϑ ≠ 0) : ∃ C h₀, 0 ≤ C ∧ 0 < h₀ ∧ h₀ ≤ 1 ∧ ∀ (K : ℕ) (h σ : ℝ), 0 < h → h ≤ h₀ →
    K * h = ϑ → ∃ b, |b + h ^ 2 / 4 - HH ϑ * σ ^ 2 * h| ≤ C * σ ^ 2 * h ^ 3 ∧ ∀ (E : Type) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
      [IsProbabilityMeasure μ], hmcStep h σ K μ = μ ↔ μ = gauss E √(1 + b) := by
  obtain ⟨C, h₀, C0, h00, h01, H⟩ := coefficient hϑ hs
  refine ⟨C, h₀, C0, h00, h01, fun K h σ h0 hh hK => ?_⟩
  obtain ⟨g1, g2⟩ := H K h h0 hh hK
  obtain ⟨p1, p2, p3⟩ := hmc_angle h0 (by linarith : h < 2)
  obtain ⟨q, hq⟩ : ∃ q, q = (K * h ^ 2 - h / √(1 - h ^ 2 / 4) * sin (K * (2 * arcsin (h / 2))) *
    cos (K * (2 * arcsin (h / 2)))) / (2 * sin (K * (2 * arcsin (h / 2))) ^ 2) := ⟨_, rfl⟩
  refine ⟨-h ^ 2 / 4 + σ ^ 2 * q, ?_, fun E _ _ _ _ _ μ _ => ?_⟩
  · rw [← hq] at g2
    have : -h ^ 2 / 4 + σ ^ 2 * q + h ^ 2 / 4 - HH ϑ * σ ^ 2 * h = σ ^ 2 * (q - HH ϑ * h) := by ring
    rw [this, abs_mul, abs_of_nonneg (sq_nonneg σ)]
    calc _ ≤ σ ^ 2 * (C * h ^ 3) := mul_le_mul_of_nonneg_left g2 (sq_nonneg σ)
      _ = _ := by ring
  · exact hmc_stationary_iff h0 p1 p2 p3 σ K g1 (by rw [hq]) μ

/-- `thm:hmc` at resonance: with noise there is no stationary probability law. -/
theorem no_stationary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {h σ : ℝ} (h0 : 0 < h) (h2 : h < 2) (hσ : σ ≠ 0) {K : ℕ} (hK : K ≠ 0)
    (hΘ : sin (K * (2 * arcsin (h / 2))) = 0) (μ : Measure E) [IsProbabilityMeasure μ] : hmcStep h σ K μ ≠ μ := by
  obtain ⟨p1, p2, p3⟩ := hmc_angle h0 h2
  have hφ : sin (2 * arcsin (h / 2)) ≠ 0 := by
    rw [sin_two_mul, sin_arcsin (by linarith) (by linarith), cos_arcsin]
    have : √(1 - (h / 2) ^ 2) = √(1 - h ^ 2 / 4) := by congr 1; ring
    rw [this]; positivity
  have hS : ∑ k ∈ Finset.range K, sin ((K - k - 1 / 2 : ℝ) * (2 * arcsin (h / 2))) ^ 2 = K / 2 := by
    have := sum_sin_sq (2 * arcsin (h / 2)) K
    rw [sin_two_mul (K * _), hΘ] at this
    refine mul_left_cancel₀ (mul_ne_zero four_ne_zero hφ) ?_
    linarith
  have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
  obtain ⟨c, hc⟩ : ∃ c, c = √((σ * h) ^ 2 * (K / 2)) := ⟨_, rfl⟩
  have c2 : 0 < c ^ 2 := by rw [hc, sq_sqrt (by positivity)]; have := mul_ne_zero hσ h0.ne'; positivity
  have hcos : cos (K * (2 * arcsin (h / 2))) * cos (K * (2 * arcsin (h / 2))) = 1 := by
    nlinarith [sin_sq_add_cos_sq (K * (2 * arcsin (h / 2)))]
  intro hμ
  rw [hmcStep_eq p1 p2 σ K (c := c) (by rw [hc, sq_sqrt (by positivity), hS, hΘ]; ring)] at hμ
  generalize cos (K * (2 * arcsin (h / 2))) = a at hμ hcos
  -- two steps multiply the characteristic function by a factor below one
  have e1 : ∀ t : E, charFun μ t = charFun μ t * Complex.exp ((-(c ^ 2 * ‖t‖ ^ 2) : ℝ)) := by
    intro t
    have k := fun t => charFun_arStep a c μ t
    rw [hμ] at k
    have na : ‖a • t‖ ^ 2 = ‖t‖ ^ 2 := by
      rw [norm_smul, mul_pow, norm_eq_abs, sq_abs, sq, hcos, one_mul]
    have k1 := k (a • t)
    rw [smul_smul, hcos, one_smul] at k1
    conv_lhs => rw [k t, k1]
    rw [charFun_gauss, charFun_gauss, na, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have e2 : ∀ t : E, t ≠ 0 → charFun μ t = 0 := by
    intro t ht
    have p : 0 < c ^ 2 * ‖t‖ ^ 2 := by have := norm_pos_iff.mpr ht; positivity
    have k := e1 t
    by_contra hne
    have : Complex.exp ((-(c ^ 2 * ‖t‖ ^ 2) : ℝ)) = 1 := by
      refine mul_left_cancel₀ hne ?_
      rw [mul_one]; exact k.symm
    rw [← Complex.ofReal_exp] at this
    have : exp (-(c ^ 2 * ‖t‖ ^ 2)) = 1 := by exact_mod_cast this
    rw [exp_eq_one_iff] at this; linarith
  -- this contradicts continuity at zero
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have lim : Tendsto (fun n : ℕ => charFun μ (((n : ℝ) + 1)⁻¹ • e)) atTop (𝓝 (charFun μ 0)) := by
    have t1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have t2 := t1.smul_const e
    rw [zero_smul] at t2
    exact (continuous_charFun.tendsto (0 : E)).comp t2
  have z : ∀ n : ℕ, charFun μ (((n : ℝ) + 1)⁻¹ • e) = 0 := fun n =>
    e2 _ (smul_ne_zero (by positivity) he)
  simp only [z] at lim
  have := tendsto_nhds_unique lim tendsto_const_nhds
  simp [charFun_zero] at this

end RTS.HmcSmallStep
