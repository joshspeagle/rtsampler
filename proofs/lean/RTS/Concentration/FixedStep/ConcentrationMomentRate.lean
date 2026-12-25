import RTS.Concentration.FixedStep.RadiusConcentration

/-!
# The `L^p` rate (paper: `thm:concentration`(ii), (iv))
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.ConcentrationRate

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift AdaptedDistance LimitMap
  Concentration

/-- Convexity: `(ρx + y)^p ≤ ρ x^p + (1-ρ)^{1-p} y^p`, written with `(1-ρ)⁻¹ ^ p`. -/
theorem conv_pow {ρ x y : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) :
    (ρ * x + y) ^ p ≤ ρ * x ^ p + ((1 - ρ)⁻¹) ^ p * y ^ p := by
  have a : 0 < 1 - ρ := by linarith
  have c := (convexOn_pow p).2 (x := x) (y := (1 - ρ)⁻¹ * y) hx (by simp; positivity) h0 a.le
    (by ring)
  simp only [smul_eq_mul] at c
  have e : (1 - ρ) * ((1 - ρ)⁻¹ * y) = y := by field_simp
  rw [e, mul_pow] at c
  refine c.trans ?_
  have : 0 ≤ ((1 - ρ)⁻¹) ^ p * y ^ p := by positivity
  nlinarith

theorem poly_exp {x : ℝ} (hx : 0 ≤ x) (p : ℕ) : (1 + x ^ 2) ^ p ≤ 2 ^ p * exp (p * x) := by
  have e : exp (p * x) = exp x ^ p := by rw [← exp_nat_mul]
  rw [e, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ p
  have := quadratic_le_exp_of_nonneg hx
  nlinarith

variable {h σ T : ℝ}

theorem measurable_Fl : Measurable (Fl h σ T) := by
  unfold Fl F1 F2 ee ZZ a1 a2 xx rr pp; fun_prop

theorem PP_affine {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d κ ν : ℝ} (a : ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ∞)
    (f : E × Dir E → ℝ≥0∞) (s : E × Dir E) :
    PP h σ d κ ν (fun s' => a + c * f s') s = a + c * PP h σ d κ ν f s := by
  unfold PP
  have e : ∀ ζ : E, ∫⁻ ζ', (a + c * f (step h σ d κ ν s (ζ, ζ'))) ∂stdGaussian E =
      a + c * ∫⁻ ζ', f (step h σ d κ ν s (ζ, ζ')) ∂stdGaussian E := by
    intro ζ
    rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ hc]; simp
  rw [lintegral_congr e, lintegral_add_left measurable_const, lintegral_const_mul' _ _ hc]; simp

/-- The size condition behind `q = 1/2` with `t = θd/(4h)`. -/
theorem half_coeff (h0 : 0 < h) {x : ℝ} (hx : 400 ≤ x) :
    exp (-(x / (4 * h) * h / 10)) + 24 * exp 4 * exp (2 * (x / (4 * h)) * h - x) ≤ 1 / 2 := by
  have e1 : x / (4 * h) * h / 10 = x / 40 := by field_simp; ring
  have e2 : 2 * (x / (4 * h)) * h - x = -(x / 2) := by field_simp; ring
  rw [e1, e2, mul_assoc, ← exp_add]
  have k : ∀ y : ℝ, 0 ≤ y → exp (-y) ≤ 1 / (1 + y) := fun y hy => by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp y])
  have a1 : exp (-(x / 40)) ≤ 1 / 11 := (k _ (by linarith)).trans
    (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have a2 : exp (4 + -(x / 2)) ≤ 1 / 197 := by
    rw [show 4 + -(x / 2) = -(x / 2 - 4) by ring]
    exact (k _ (by linarith)).trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  linarith

set_option maxHeartbeats 2000000 in
/-- If `F` halves the distance to `c` after finitely many steps on every bounded set, then under every
stationary law the `p`-th moment of the distance to `c` is `O(δ^p)`, `δ = 1/√D + |ν²D - T|`. -/
theorem rate (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) {c : ℝ × ℝ}
    (hc : ∀ M, ∃ n, n ≠ 0 ∧ ∀ z ∈ XM M, dist ((Fl h σ T)^[n] z) c ≤ 2⁻¹ * dist z c) {p : ℕ}
    (hp : p ≠ 0) : ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
      ∫⁻ s, ENNReal.ofReal (dist (obs s) c ^ p) ∂μ ≤
        ENNReal.ofReal (Cp * (1 / d + |ν ^ 2 * d ^ 2 - T|) ^ p) := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / (20 * (T + 1)) := ⟨_, rfl⟩
  have θ0 : 0 < θ := by rw [hθ]; positivity
  have θ1 : (T + 1) * θ ≤ 1 / 20 := by rw [hθ]; exact le_of_eq (by field_simp)
  obtain ⟨rs, rs0, EM⟩ := exp_moment (T := T) h0 hσ θ
  obtain ⟨M, hM⟩ : ∃ M, M = rs + 1 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  obtain ⟨n, hn, Hn⟩ := hc (M ^ 2)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = ((2 : ℝ) ^ (1 / (n : ℝ)))⁻¹ := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have ρ1 : ρ < 1 := by rw [hρ]; exact rate_lt hn
  obtain ⟨V, hV⟩ : ∃ V, V = VA (Fl h σ T) c n := ⟨_, rfl⟩
  have V0 : ∀ z, 0 ≤ V z := by rw [hV]; exact VA_nonneg
  obtain ⟨L, L0, HL⟩ := VA_lip (T := T) h0 hσ hT c n ((M + h) ^ 2)
  obtain ⟨B, B0, HB⟩ := VA_growth (T := T) h0 hσ hT c n
  obtain ⟨C, C0, HC⟩ := planar_close (T := T) h0 hσ hT M0
  rw [← hV] at HL HB
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = (C + 2 * ((M + h) ^ 2 + (M + h))) * (T + 1) := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; positivity
  -- the two constants
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = ((1 - ρ)⁻¹) ^ p * L ^ p := ⟨_, rfl⟩
  have A10 : 0 ≤ A1 := by
    have : 0 < 1 - ρ := by linarith
    rw [hA1]; positivity
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = B ^ p * (2 ^ p * exp (p * h)) := ⟨_, rfl⟩
  have A20 : 0 ≤ A2 := by rw [hA2]; positivity
  obtain ⟨K, hK⟩ : ∃ K, K = A1 * (C1 ^ p * KN p) +
      A2 * exp (p * M) * 2 * (p ! * (4 * h / θ) ^ p) := ⟨_, rfl⟩
  have KN0 := KN_nonneg p
  have K0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨K / (1 - ρ), div_nonneg K0 (by linarith), max (400 / θ) (p * (4 * h) / θ), ?_⟩
  intro E _ _ _ _ _ d κ ν P hd μ _ hμ
  have hd1 : 400 ≤ θ * d := by
    have := (le_max_left _ _).trans hd; rwa [div_le_iff₀' θ0] at this
  have hd2 : p * (4 * h) ≤ θ * d := by
    have := (le_max_right _ _).trans hd; rwa [div_le_iff₀' θ0] at this
  have d0 : 0 < d := by linarith [P.d4]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 / d + |ν ^ 2 * d ^ 2 - T| := ⟨_, rfl⟩
  have δ1 : 1 / d ≤ δ := by rw [hδ]; linarith [abs_nonneg (ν ^ 2 * d ^ 2 - T)]
  have δ0 : 0 ≤ δ := le_trans (by positivity) δ1
  rw [← hδ]
  obtain ⟨t, ht⟩ : ∃ t, t = θ * d / (4 * h) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have pt : (p : ℝ) ≤ t := by rw [ht, le_div_iff₀ (by positivity)]; exact hd2
  have em := EM E d κ ν P θ0 θ1 t (1 / 2) t0.le (by norm_num) (by rw [ht]; exact half_coeff h0 hd1) μ
    inferInstance hμ
  have Vm : Measurable V := by
    rw [hV]; unfold VA
    exact Finset.measurable_sum _ fun k _ =>
      (((measurable_Fl.iterate k).dist measurable_const).const_mul _)
  have mV : Measurable fun s : E × Dir E => ENNReal.ofReal (V (obs s) ^ p) :=
    ((Vm.comp measurable_obs).pow_const p).ennreal_ofReal
  have mE : Measurable fun s : E × Dir E => ENNReal.ofReal (exp (t * ‖s.1‖)) := by fun_prop
  have obs1 : ∀ s : E × Dir E, (obs s).1 = ‖s.1‖ ^ 2 := fun _ => rfl
  -- growth of `V` along one step
  have gr : ∀ (s : E × Dir E) (ω : E × E), V (obs (step h σ d κ ν s ω)) ^ p ≤ A2 * exp (p * ‖s.1‖) := by
    intro s ω
    have r := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s ω).1
    calc _ ≤ (B * (1 + (‖s.1‖ + h) ^ 2)) ^ p := by
          refine pow_le_pow_left₀ (V0 _) ((HB _ (obs_le _)).trans ?_) p
          rw [obs1]; gcongr
      _ ≤ B ^ p * (2 ^ p * exp (p * (‖s.1‖ + h))) := by
          rw [mul_pow]; gcongr; exact poly_exp (by positivity) p
      _ = _ := by rw [hA2, mul_add, exp_add]; ring
  -- finiteness
  have fin : ∫⁻ s, ENNReal.ofReal (V (obs s) ^ p) ∂μ ≠ ∞ := by
    rw [Stationary.eq_PP hμ mV]
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal A2 * ENNReal.ofReal (exp (t * rs) / (1 - 1 / 2)))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ?_
    refine le_trans ?_ (mul_le_mul_right em _)
    rw [← lintegral_const_mul _ mE]
    refine lintegral_mono fun s => PP_le fun ω => ?_
    rw [← ENNReal.ofReal_mul A20]
    refine ENNReal.ofReal_le_ofReal ((gr s ω).trans ?_)
    gcongr
  -- one step
  have stp : ∀ s : E × Dir E, PP h σ d κ ν (fun s => ENNReal.ofReal (V (obs s) ^ p)) s ≤
      ENNReal.ofReal ρ * ENNReal.ofReal (V (obs s) ^ p) + ENNReal.ofReal (A1 * (C1 ^ p * KN p) * δ ^ p) +
        ENNReal.ofReal (A2 * exp (p * M) * exp (-(t * M))) * ENNReal.ofReal (exp (t * ‖s.1‖)) := by
    intro s
    rcases le_or_gt ‖s.1‖ M with hs | hs
    · refine le_trans ?_ le_self_add
      have os : obs s ∈ XM (M ^ 2) := ⟨obs_le s, pow_le_pow_left₀ (norm_nonneg _) hs 2⟩
      have Fs : Fl h σ T (obs s) ∈ XM ((M + h) ^ 2) := by
        have := Fl_XM h0 hσ hT _ os; rwa [sqrt_sq M0] at this
      have Vs : V (Fl h σ T (obs s)) ≤ ρ * V (obs s) := by
        rw [hV, hρ]; exact VA_step hn (Hn _ os)
      have pt : ∀ ω, ENNReal.ofReal (V (obs (step h σ d κ ν s ω)) ^ p) ≤
          ENNReal.ofReal (ρ * V (obs s) ^ p) + ENNReal.ofReal A1 *
            ENNReal.ofReal (dist (obs (step h σ d κ ν s ω)) (Fl h σ T (obs s)) ^ p) := by
        intro ω
        rw [← ENNReal.ofReal_mul A10, ← ENNReal.ofReal_add (mul_nonneg ρ0 (pow_nonneg (V0 _) p))
          (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have o1 : obs (step h σ d κ ν s ω) ∈ XM ((M + h) ^ 2) := ⟨obs_le _, by
          rw [obs1]
          exact pow_le_pow_left₀ (norm_nonneg _)
            ((step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s ω).1.trans (by linarith)) 2⟩
        have := HL _ o1 _ Fs
        calc _ ≤ (ρ * V (obs s) + L * dist (obs (step h σ d κ ν s ω)) (Fl h σ T (obs s))) ^ p :=
              pow_le_pow_left₀ (V0 _) (by linarith) p
          _ ≤ _ := conv_pow ρ0 ρ1 (V0 _) (mul_nonneg L0 dist_nonneg) p
          _ = _ := by rw [hA1, mul_pow L]; ring
      have om := one_step_moment P M0 C0 HC p s hs
      rw [← hC1, ← hδ] at om
      calc _ ≤ PP h σ d κ ν (fun s' => ENNReal.ofReal (ρ * V (obs s) ^ p) + ENNReal.ofReal A1 *
              ENNReal.ofReal (dist (obs s') (Fl h σ T (obs s)) ^ p)) s :=
            lintegral_mono fun _ => lintegral_mono fun _ => pt _
        _ = ENNReal.ofReal (ρ * V (obs s) ^ p) + ENNReal.ofReal A1 *
              PP h σ d κ ν (fun s' => ENNReal.ofReal (dist (obs s') (Fl h σ T (obs s)) ^ p)) s := by
            exact PP_affine _ ENNReal.ofReal_ne_top _ _
        _ ≤ ENNReal.ofReal (ρ * V (obs s) ^ p) + ENNReal.ofReal A1 *
              ENNReal.ofReal ((C1 * δ) ^ p * KN p) := by gcongr
        _ = _ := by
            rw [ENNReal.ofReal_mul ρ0, ← ENNReal.ofReal_mul A10]; congr 2; rw [mul_pow]; ring
    · refine le_add_left (PP_le fun ω => ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ((gr s ω).trans ?_)
      rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) A20
      nlinarith
  -- the tail term
  have tl : ENNReal.ofReal (A2 * exp (p * M) * exp (-(t * M))) *
      ∫⁻ s, ENNReal.ofReal (exp (t * ‖s.1‖)) ∂μ ≤
        ENNReal.ofReal (A2 * exp (p * M) * 2 * (p ! * (4 * h / θ) ^ p) * δ ^ p) := by
    refine (mul_le_mul_right em _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : exp (-(t * M)) * exp (t * rs) = exp (-t) := by rw [← exp_add, hM]; congr 1; ring
    have e2 : exp (-t) ≤ p ! * (4 * h / θ) ^ p * δ ^ p := by
      have k := pow_div_factorial_le_exp t t0.le p
      have k2 : (4 * h / θ) * (1 / d) = 1 / t := by rw [ht]; field_simp
      calc exp (-t) = 1 / exp t := by rw [exp_neg, one_div]
        _ ≤ 1 / (t ^ p / p !) := one_div_le_one_div_of_le (by positivity) k
        _ = p ! * ((4 * h / θ) * (1 / d)) ^ p := by rw [k2, one_div_div, div_pow, one_pow]; ring
        _ ≤ p ! * ((4 * h / θ) * δ) ^ p := by gcongr
        _ = _ := by rw [mul_pow]; ring
    calc _ = A2 * exp (p * M) * 2 * (exp (-(t * M)) * exp (t * rs)) := by ring
      _ ≤ A2 * exp (p * M) * 2 * (p ! * (4 * h / θ) ^ p * δ ^ p) := by rw [e1]; gcongr
      _ = _ := by ring
  -- conclusion
  have main : ∫⁻ s, ENNReal.ofReal (V (obs s) ^ p) ∂μ ≤ ENNReal.ofReal (K * δ ^ p / (1 - ρ)) := by
    have k : ∫⁻ s, ENNReal.ofReal (V (obs s) ^ p) ∂μ ≤
        ENNReal.ofReal ρ * ∫⁻ s, ENNReal.ofReal (V (obs s) ^ p) ∂μ + ENNReal.ofReal (K * δ ^ p) := by
      conv_lhs => rw [Stationary.eq_PP hμ mV]
      refine (lintegral_mono stp).trans ?_
      rw [lintegral_add_right _ (mE.const_mul _), lintegral_add_right _ measurable_const,
        lintegral_const_mul _ mV, lintegral_const_mul _ mE, lintegral_const, measure_univ, mul_one,
        add_assoc]
      refine add_le_add_right ((add_le_add_right tl _).trans_eq ?_) _
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; rw [hK]; ring
    rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_sub _ ρ0, ENNReal.ofReal_one]
    generalize ∫⁻ s, ENNReal.ofReal (V (obs s) ^ p) ∂μ = I at *
    have r1 : ENNReal.ofReal ρ < 1 := by rwa [ENNReal.ofReal_lt_one]
    rw [ENNReal.le_div_iff_mul_le (.inl (tsub_pos_of_lt r1).ne') (.inl (by simp)),
      ENNReal.mul_sub (fun _ _ => fin), mul_one, tsub_le_iff_left, mul_comm I]
    exact k
  calc _ ≤ ∫⁻ s, ENNReal.ofReal (V (obs s) ^ p) ∂μ := by
        refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg ?_ p)
        rw [hV]; exact dist_le_VA hn _
    _ ≤ _ := main.trans_eq (by congr 1; ring)

end RTS.ConcentrationRate
