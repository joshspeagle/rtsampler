import RTS.Langevin.SquareTimes.ObservableStepUniform
import RTS.Concentration.Coordinates.CoordinateSecondMoments

/-!
# Drift at the scale of the fluctuations (paper: `thm:observable-times`(i))

`rad_step`: the `p`-th power of `√D` times the adapted distance of `(|x|²/D, x·u/√D)` from its limit contracts up to a constant.
`dir_step`: the same for the `p`-th power of an adapted norm of `(x·e, √D u·e)`, up to the term of `rad_step`. Both hold up to a small
multiple of `D^{p/2}` times an exponential function of the radius, which has a drift of its own (`exp_step`).
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal Nat

set_option linter.unusedSectionVars false

namespace RTS.ObsDrift

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift CoordNoise CoordPath CoordDrift CoordConcentration LimitLinear
  CoordStable CoordStep CoordMoment AdaptedDistance LimitMap IatPath IatNear Concentration ConcentrationRate ObsUnif

/-- The exponential function of the radius. -/
noncomputable def ex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h T d M₀ : ℝ) (s : E × Dir E) : ℝ :=
  rexp (θT T / (4 * h) * d * (‖s.1‖ - M₀))

theorem ex_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h T d M₀ : ℝ) (s : E × Dir E) : 0 < ex h T d M₀ s := exp_pos _

theorem far {A ε M₀ : ℝ} (A0 : 0 ≤ A) (hε : 0 < ε) (hM : 0 ≤ M₀) (p : ℕ) : ∃ t₀ : ℝ, 0 ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ x, M₀ + 1 ≤ x →
    A * rexp (p * x) ≤ ε * rexp (t * (x - M₀)) := by
  refine ⟨p + p * M₀ + A / ε, by positivity, fun t ht x hx => ?_⟩
  have y1 : 1 ≤ x - M₀ := by linarith
  have a : A ≤ ε * rexp (A / ε) := by
    have := add_one_le_exp (A / ε)
    calc A = ε * (A / ε) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hε.le
  calc A * rexp (p * x) ≤ ε * rexp (A / ε) * rexp (p * x) := mul_le_mul_of_nonneg_right a (exp_pos _).le
    _ = ε * rexp (A / ε + p * x) := by rw [mul_assoc, ← exp_add]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hε.le
      have b1 : 0 ≤ (p : ℝ) * M₀ := by positivity
      have b2 : 0 ≤ A / ε := by positivity
      have b3 := mul_le_mul_of_nonneg_left y1 b1
      have b4 := mul_le_mul_of_nonneg_left y1 b2
      have b5 := mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ x - M₀)
      nlinarith

variable {h σ T R : ℝ}

/-- `far` for the exponent of `ex`. -/
theorem far_ex (h0 : 0 < h) (hT : 0 ≤ T) {A ε M₀ : ℝ} (A0 : 0 ≤ A) (hε : 0 < ε) (hM : 0 ≤ M₀) (p : ℕ) : ∃ D₀ : ℝ,
    ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (d : ℝ), D₀ ≤ d → ∀ s : E × Dir E, M₀ + 1 ≤ ‖s.1‖ →
      A * rexp (p * ‖s.1‖) ≤ ε * ex h T d M₀ s := by
  obtain ⟨t₀, t00, H⟩ := far A0 hε hM p
  have θ0 := θT_pos hT
  refine ⟨t₀ / (θT T / (4 * h)), fun d hd s hs => H _ ?_ _ hs⟩
  rwa [div_le_iff₀' (by positivity)] at hd

set_option maxHeartbeats 1000000 in
/-- **The radial part.** -/
theorem rad_step (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (H : Half h σ T R) {M₀ : ℝ} (hM : 0 ≤ M₀) :
    ∃ (V : ℝ × ℝ → ℝ) (ρ δ : ℝ), Measurable V ∧ (∀ z, 0 ≤ V z) ∧ (∀ z, dist z (R, 0) ≤ V z) ∧ 0 ≤ ρ ∧ ρ < 1 ∧ 0 < δ ∧
      ∀ (p : ℕ) (ε : ℝ), 0 < ε → ∃ A D₀ : ℝ, 0 ≤ A ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ s : E × Dir E,
          Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal ((d * V (obs s)) ^ p)) s ≤
            ENNReal.ofReal (ρ * (d * V (obs s)) ^ p + A + ε * (d ^ p * ex h T d M₀ s)) := by
  obtain ⟨M, hM'⟩ : ∃ M, M = M₀ + 1 := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM']; positivity
  obtain ⟨n, hn, Hn⟩ := H (M ^ 2)
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ, ρ = ((2 : ℝ) ^ (1 / (n : ℝ)))⁻¹ := ⟨_, rfl⟩
  have ρ00 : 0 ≤ ρ₀ := by rw [hρ₀]; positivity
  have ρ01 : ρ₀ < 1 := by rw [hρ₀]; exact rate_lt hn
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (1 + ρ₀) / 2 := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have ρ1 : ρ < 1 := by rw [hρ]; linarith
  obtain ⟨V, hV⟩ : ∃ V, V = VA (Fl h σ T) (R, 0) n := ⟨_, rfl⟩
  have V0 : ∀ z, 0 ≤ V z := by rw [hV]; exact VA_nonneg
  obtain ⟨L, L0, HL⟩ := VA_lip (T := T) h0 hσ hT (R, 0) n ((M + h) ^ 2)
  obtain ⟨B, B0, HB⟩ := VA_growth (T := T) h0 hσ hT (R, 0) n
  obtain ⟨C, C0, HC⟩ := close_unif (T := T) h0 hσ M0
  rw [← hV] at HL HB
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (1 / 2) ((1 - ρ₀) / (2 * (L + 1))) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; exact lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have δ1 : δ ≤ 1 / 2 := by rw [hδ]; exact min_le_left _ _
  have δ2 : (1 + L * δ) * ρ₀ ≤ ρ := by
    have a : δ * (2 * (L + 1)) ≤ 1 - ρ₀ := by
      have := min_le_right (1 / 2) ((1 - ρ₀) / (2 * (L + 1)))
      rwa [← hδ, le_div_iff₀ (by positivity)] at this
    have b : L * δ * ρ₀ ≤ L * δ := mul_le_of_le_one_right (by positivity) ρ01.le
    rw [hρ]; nlinarith
  obtain ⟨C1, hC1⟩ : ∃ C1, C1 = (C + 2 * ((M + h) ^ 2 + (M + h))) * (T + 2) := ⟨_, rfl⟩
  have C10 : 0 ≤ C1 := by rw [hC1]; positivity
  have Vm : Measurable V := by
    rw [hV]; unfold VA
    exact Finset.measurable_sum _ fun k _ => (((measurable_Fl.iterate k).dist measurable_const).const_mul _)
  have Vd : ∀ z, dist z (R, 0) ≤ V z := fun z => by rw [hV]; exact dist_le_VA hn _
  refine ⟨V, ρ, δ, Vm, V0, Vd, ρ0, ρ1, δ0, fun p ε hε => ?_⟩
  obtain ⟨A1, hA1⟩ : ∃ A1, A1 = ((1 - ρ)⁻¹) ^ p * L ^ p := ⟨_, rfl⟩
  have A10 : 0 ≤ A1 := by
    have : 0 < 1 - ρ := by linarith
    rw [hA1]; positivity
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = B ^ p * (2 ^ p * rexp (p * h)) := ⟨_, rfl⟩
  have A20 : 0 ≤ A2 := by rw [hA2]; positivity
  have KN0 := Concentration.KN_nonneg p
  obtain ⟨D₁, H1⟩ := far_ex (T := T) h0 hT A20 hε hM p
  refine ⟨A1 * (C1 ^ p * Concentration.KN p), D₁, by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν s
  have d0 : 0 < d := by linarith [P.d4]
  have mV : Measurable fun s : E × Dir E => ENNReal.ofReal ((d * V (obs s)) ^ p) :=
    (((Vm.comp measurable_obs).const_mul d).pow_const p).ennreal_ofReal
  have obs1 : ∀ s : E × Dir E, (obs s).1 = ‖s.1‖ ^ 2 := fun _ => rfl
  have e0 := ex_pos h T d M₀ s
  have v0 : 0 ≤ (d * V (obs s)) ^ p := pow_nonneg (mul_nonneg d0.le (V0 _)) p
  -- growth of `V` along one step
  have gr : ∀ ω : E × E, V (obs (step h σ d κ ν s ω)) ^ p ≤ A2 * rexp (p * ‖s.1‖) := by
    intro ω
    have r := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s ω).1
    calc _ ≤ (B * (1 + (‖s.1‖ + h) ^ 2)) ^ p := by
          refine pow_le_pow_left₀ (V0 _) ((HB _ (obs_le _)).trans ?_) p
          rw [obs1]; gcongr
      _ ≤ B ^ p * (2 ^ p * rexp (p * (‖s.1‖ + h))) := by
          rw [mul_pow]; gcongr; exact poly_exp (by positivity) p
      _ = _ := by rw [hA2, mul_add, exp_add]; ring
  rw [Op_PP mV]
  rcases le_or_gt ‖s.1‖ M with hs | hs
  · have os : obs s ∈ XM (M ^ 2) := ⟨obs_le s, pow_le_pow_left₀ (norm_nonneg _) hs 2⟩
    obtain ⟨T', hT'⟩ : ∃ T', T' = ν ^ 2 * d ^ 2 := ⟨_, rfl⟩
    rw [← hT'] at hν
    have T0 : 0 ≤ T' := by rw [hT']; positivity
    have T1 : T' ≤ T + 1 / 2 := by linarith [le_abs_self (T' - T)]
    have P' : Par E h σ T' d κ ν := ⟨P.h0, P.hσ, T0, P.hd, P.hD, P.h16, P.hκ, P.hν, by rw [← hT']; simp⟩
    have Fs : Fl h σ T' (obs s) ∈ XM ((M + h) ^ 2) := by
      have := Fl_XM h0 hσ T0 _ os; rwa [sqrt_sq M0] at this
    have Fs' : Fl h σ T (obs s) ∈ XM ((M + h) ^ 2) := by
      have := Fl_XM h0 hσ hT _ os; rwa [sqrt_sq M0] at this
    have Vs : V (Fl h σ T' (obs s)) ≤ ρ * V (obs s) := by
      have a1 : V (Fl h σ T (obs s)) ≤ ρ₀ * V (obs s) := by rw [hV, hρ₀]; exact VA_step hn (Hn _ os)
      have a2 := HL _ Fs _ Fs'
      have a3 : |(Fl h σ T (obs s)).2| ≤ V (Fl h σ T (obs s)) := by
        refine le_trans ?_ (Vd _)
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]; exact le_max_right _ _
      have a4 : dist (Fl h σ T' (obs s)) (Fl h σ T (obs s)) ≤ δ * V (Fl h σ T (obs s)) :=
        (Fl_dist hT T0 _).trans (mul_le_mul hν a3 (abs_nonneg _) δ0.le)
      have a5 := V0 (Fl h σ T (obs s))
      calc _ ≤ V (Fl h σ T (obs s)) + L * (δ * V (Fl h σ T (obs s))) := by
            have := mul_le_mul_of_nonneg_left a4 L0; linarith
        _ = (1 + L * δ) * V (Fl h σ T (obs s)) := by ring
        _ ≤ (1 + L * δ) * (ρ₀ * V (obs s)) := mul_le_mul_of_nonneg_left a1 (by positivity)
        _ = (1 + L * δ) * ρ₀ * V (obs s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right δ2 (V0 _)
    have pt : ∀ ω, ENNReal.ofReal ((d * V (obs (step h σ d κ ν s ω))) ^ p) ≤
        ENNReal.ofReal (ρ * (d * V (obs s)) ^ p) + ENNReal.ofReal (d ^ p * A1) *
          ENNReal.ofReal (dist (obs (step h σ d κ ν s ω)) (Fl h σ T' (obs s)) ^ p) := by
      intro ω
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg ρ0 v0) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have o1 : obs (step h σ d κ ν s ω) ∈ XM ((M + h) ^ 2) := ⟨obs_le _, by
        rw [obs1]
        exact pow_le_pow_left₀ (norm_nonneg _)
          ((step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s ω).1.trans (by linarith)) 2⟩
      have := HL _ o1 _ Fs
      have k : V (obs (step h σ d κ ν s ω)) ^ p ≤ ρ * V (obs s) ^ p + A1 * dist (obs (step h σ d κ ν s ω)) (Fl h σ T' (obs s)) ^ p := by
        calc _ ≤ (ρ * V (obs s) + L * dist (obs (step h σ d κ ν s ω)) (Fl h σ T' (obs s))) ^ p :=
              pow_le_pow_left₀ (V0 _) (by linarith) p
          _ ≤ _ := conv_pow ρ0 ρ1 (V0 _) (mul_nonneg L0 dist_nonneg) p
          _ = _ := by rw [hA1, mul_pow L]; ring
      rw [mul_pow, mul_pow]
      calc _ ≤ d ^ p * (ρ * V (obs s) ^ p + A1 * dist (obs (step h σ d κ ν s ω)) (Fl h σ T' (obs s)) ^ p) :=
            mul_le_mul_of_nonneg_left k (by positivity)
        _ = _ := by ring
    have om := one_step_moment P' M0 C0 (HC T' T0 T1) p s hs
    rw [← hT', sub_self, abs_zero, add_zero] at om
    calc _ ≤ PP h σ d κ ν (fun s' => ENNReal.ofReal (ρ * (d * V (obs s)) ^ p) + ENNReal.ofReal (d ^ p * A1) *
            ENNReal.ofReal (dist (obs s') (Fl h σ T' (obs s)) ^ p)) s :=
          lintegral_mono fun _ => lintegral_mono fun _ => pt _
      _ = ENNReal.ofReal (ρ * (d * V (obs s)) ^ p) + ENNReal.ofReal (d ^ p * A1) *
            PP h σ d κ ν (fun s' => ENNReal.ofReal (dist (obs s') (Fl h σ T' (obs s)) ^ p)) s := PP_affine _ ENNReal.ofReal_ne_top _ _
      _ ≤ ENNReal.ofReal (ρ * (d * V (obs s)) ^ p) + ENNReal.ofReal (d ^ p * A1) *
            ENNReal.ofReal ((C1 * (1 / d)) ^ p * Concentration.KN p) := by
        refine add_le_add_right (mul_le_mul_right (om.trans (ENNReal.ofReal_le_ofReal ?_)) _) _
        have : (C + 2 * ((M + h) ^ 2 + (M + h))) * (T' + 1) ≤ C1 := by
          rw [hC1]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        gcongr
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (mul_nonneg ρ0 v0) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have q : d ^ p * A1 * ((C1 * (1 / d)) ^ p * Concentration.KN p) = A1 * (C1 ^ p * Concentration.KN p) := by
            have : d ^ p * (1 / d) ^ p = 1 := by rw [← mul_pow, mul_one_div_cancel d0.ne', one_pow]
            rw [mul_pow C1]; linear_combination A1 * C1 ^ p * Concentration.KN p * this
          rw [q]
          have : 0 ≤ ε * (d ^ p * ex h T d M₀ s) := by positivity
          linarith
  · refine PP_le fun ω => ENNReal.ofReal_le_ofReal ?_
    have f := H1 d hd s (by linarith)
    have g := (gr ω).trans f
    rw [mul_pow d (V (obs (step h σ d κ ν s ω)))]
    have a1 : 0 ≤ A1 * (C1 ^ p * Concentration.KN p) := by positivity
    have a2 : 0 ≤ ρ * (d * V (obs s)) ^ p := mul_nonneg ρ0 v0
    have a3 := mul_le_mul_of_nonneg_left g (by positivity : 0 ≤ d ^ p)
    calc _ ≤ _ := a3
      _ = ε * (d ^ p * ex h T d M₀ s) := by ring
      _ ≤ _ := by linarith

/-- Moments of the noise in a fixed direction. -/
theorem inp_pow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {e : E} (he : ‖e‖ = 1) (p : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (‖inp (1 : E →L[ℝ] E) e ω‖ ^ p) ∂NL E ≤ ENNReal.ofReal (p ! * (2 * (2 * rexp (4 * 1)))) := by
  have m1 : Measurable fun ω : E × E => ENNReal.ofReal (rexp |⟪e, ω.1⟫|) := by fun_prop
  have m2 : Measurable fun ω : E × E => ENNReal.ofReal (rexp |⟪e, ω.2⟫|) := by fun_prop
  have pt : ∀ ω : E × E, ENNReal.ofReal (‖inp (1 : E →L[ℝ] E) e ω‖ ^ p) ≤
      ENNReal.ofReal (p !) * (ENNReal.ofReal (rexp |⟪e, ω.1⟫|) + ENNReal.ofReal (rexp |⟪e, ω.2⟫|)) := fun ω => by
    rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a := pow_le_exp ⟪e, ω.1⟫ p
    have b := pow_le_exp ⟪e, ω.2⟫ p
    have a' : 0 ≤ (p ! : ℝ) * rexp |⟪e, ω.1⟫| := by positivity
    have b' : 0 ≤ (p ! : ℝ) * rexp |⟪e, ω.2⟫| := by positivity
    have n : ‖inp (1 : E →L[ℝ] E) e ω‖ = max |⟪e, ω.1⟫| |⟪e, ω.2⟫| := two_norm _ _
    rw [n, mul_add]
    rcases max_cases |⟪e, ω.1⟫| |⟪e, ω.2⟫| with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
  refine (lintegral_mono pt).trans ?_
  have m3 : Measurable fun ω : E × E => ENNReal.ofReal (rexp |⟪e, ω.1⟫|) + ENNReal.ofReal (rexp |⟪e, ω.2⟫|) := m1.add m2
  rw [lintegral_const_mul _ m3, lintegral_add_left m1, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ p !)]
  refine mul_le_mul_right ?_ _
  have k1 : ∫⁻ ω : E × E, ENNReal.ofReal (rexp |⟪e, ω.1⟫|) ∂NL E ≤ ENNReal.ofReal (2 * rexp (4 * 1)) := by
    rw [int_fst (f := fun ζ => ENNReal.ofReal (rexp |⟪e, ζ⟫|)) (by fun_prop)]; exact exp_one_inner he
  have k2 : ∫⁻ ω : E × E, ENNReal.ofReal (rexp |⟪e, ω.2⟫|) ∂NL E ≤ ENNReal.ofReal (2 * rexp (4 * 1)) := by
    refine le_trans (le_of_eq ?_) (exp_one_inner he)
    rw [NL, lintegral_prod _ m2.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  rw [two_mul (2 * rexp (4 * 1)), ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add k1 k2

set_option maxHeartbeats 1000000 in
/-- **The part of a fixed direction.** -/
theorem dir_step (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0)) {M₀ : ℝ} (hM : 0 ≤ M₀) :
    ∃ (V : (Fin 2 → ℝ) → ℝ) (r η : ℝ), Continuous V ∧ (∀ z, ‖z‖ ≤ V z) ∧ 0 ≤ r ∧ r < 1 ∧ 0 < η ∧
      ∀ (p : ℕ) (ε : ℝ), 0 < ε → ∃ A D₀ : ℝ, 0 ≤ A ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ η → ∀ w : E, ‖w‖ = 1 →
          ∀ s : E × Dir E, Op (Φ h σ d κ ν) (NL E) (fun s => ENNReal.ofReal (V (co d w s) ^ p)) s ≤
            ENNReal.ofReal (r * V (co d w s) ^ p + A * (1 + (d * dist (obs s) (R, 0)) ^ p) + ε * (d ^ p * ex h T d M₀ s)) := by
  obtain ⟨V, r₀, C, r0, r1, C0, Vc, V1, V2, V3, V4⟩ := adapted (stable h0 hR hσ hT fix)
  obtain ⟨n, hn⟩ : ∃ n, n = CoordStable.rate (N h σ T R 1) 1 := ⟨_, rfl⟩
  have n0 : 0 ≤ n := by rw [hn]; exact CoordStable.rate_nonneg _ _
  obtain ⟨ε₁, hε₁⟩ : ∃ ε, ε = (1 - r₀) / (2 * C) := ⟨_, rfl⟩
  have ε0 : 0 < ε₁ := by rw [hε₁]; exact div_pos (by linarith) (by positivity)
  have rε : r₀ + C * ε₁ < 1 := by rw [hε₁]; field_simp; linarith
  obtain ⟨r, hr⟩ : ∃ r, r = r₀ + C * ε₁ := ⟨_, rfl⟩
  have rr0 : 0 ≤ r := by rw [hr]; positivity
  have rr1 : r < 1 := by rw [hr]; exact rε
  have V0 : ∀ z, 0 ≤ V z := fun z => (norm_nonneg z).trans (V1 z)
  obtain ⟨η, η0, D1, Hn⟩ := near h0 hσ hT hR ε0
  refine ⟨V, r, η, Vc, V1, rr0, rr1, η0, fun p ε hε => ?_⟩
  obtain ⟨C2, C20, Hb⟩ := bad_le (h := h) (σ := σ) (T := T) η0 1 p
  obtain ⟨M, hM'⟩ : ∃ M, M = M₀ + 1 := ⟨_, rfl⟩
  -- the constant on the bad event, the factor of the noise, its moment
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (C * (1 + h)) ^ p := ⟨_, rfl⟩
  have Q0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨F, hF⟩ : ∃ F, F = ((1 - r)⁻¹) ^ p * (C * (n + ε₁)) ^ p := ⟨_, rfl⟩
  have F0 : 0 ≤ F := by
    have : 0 < 1 - r := by linarith
    rw [hF]; positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = p ! * (2 * (2 * rexp (4 * 1))) := ⟨_, rfl⟩
  have m0 : 0 ≤ m := by rw [hm]; positivity
  have hM1 : 0 ≤ M := by rw [hM']; positivity
  obtain ⟨D₂, H2⟩ := far_ex (T := T) h0 hT (A := Q) Q0 hε hM p
  refine ⟨F * m + Q * (1 + M) ^ p * ((1 / η) ^ p + C2), max (max D1 (4 * 1)) D₂, by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hνη w hw s
  have hd1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hd
  have hd2 := ((le_max_right _ _).trans (le_max_left _ _)).trans hd
  have hd3 := (le_max_right _ _).trans hd
  have d0 : 0 < d := by linarith [P.d4]
  have e0 := ex_pos h T d M₀ s
  have x0 := norm_nonneg s.1
  have dd : 0 ≤ d * dist (obs s) (R, 0) := by positivity
  have v0 : 0 ≤ V (co d w s) ^ p := pow_nonneg (V0 _) p
  -- a bound for all values of the noise
  have all : ∀ ω : E × E, V (co d w (Φ h σ d κ ν (s, ω))) ^ p ≤ Q * (d ^ p * (1 + ‖s.1‖) ^ p) := fun ω => by
    have a := co_norm d0.le hw (Φ h σ d κ ν (s, ω))
    have b : ‖(Φ h σ d κ ν (s, ω)).1‖ ≤ ‖s.1‖ + h := (step_radius h0 s ω).1
    have e : 1 + ‖(Φ h σ d κ ν (s, ω)).1‖ ≤ (1 + h) * (1 + ‖s.1‖) := by nlinarith
    calc _ ≤ (C * (d * ((1 + h) * (1 + ‖s.1‖)))) ^ p := by
          refine pow_le_pow_left₀ (V0 _) ((V2 _).trans ?_) p
          exact mul_le_mul_of_nonneg_left (a.trans (mul_le_mul_of_nonneg_left e d0.le)) C0.le
      _ = _ := by rw [hQ, ← mul_pow, ← mul_pow]; congr 1; ring
  rcases le_or_gt ‖s.1‖ M with hs | hs
  · let bad : Set (E × E) := {ω | ¬ Good h σ d κ R η (1 : E →L[ℝ] E) (s, ω)}
    have pt : ∀ ω : E × E, ENNReal.ofReal (V (co d w (Φ h σ d κ ν (s, ω))) ^ p) ≤
        ENNReal.ofReal (r * V (co d w s) ^ p) + (ENNReal.ofReal F * ENNReal.ofReal (‖inp (1 : E →L[ℝ] E) w ω‖ ^ p) +
          bad.indicator (fun _ => ENNReal.ofReal (Q * (d ^ p * (1 + M) ^ p))) ω) := fun ω => by
      have i0 := norm_nonneg (inp (1 : E →L[ℝ] E) w ω)
      by_cases G : ω ∈ bad
      · refine le_add_left (le_add_left ?_)
        rw [Set.indicator_of_mem G]
        refine ENNReal.ofReal_le_ofReal ((all ω).trans ?_)
        gcongr
      · rw [Set.indicator_of_notMem G, add_zero, ← ENNReal.ofReal_mul F0, ← ENNReal.ofReal_add (mul_nonneg rr0 v0) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have g : ‖co d w (Φ h σ d κ ν (s, ω)) - lin h σ (c0 h σ T R) (co d w s) (inp (1 : E →L[ℝ] E) w ω)‖ ≤
            ε₁ * (‖co d w s‖ + ‖inp (1 : E →L[ℝ] E) w ω‖) := Hn E d κ ν 1 P hd1 hνη (s, ω) (not_not.mp G) w
        obtain ⟨f, hf⟩ : ∃ f, f = co d w (Φ h σ d κ ν (s, ω)) -
          lin h σ (c0 h σ T R) (co d w s) (inp (1 : E →L[ℝ] E) w ω) := ⟨_, rfl⟩
        rw [← hf] at g
        have e1 : co d w (Φ h σ d κ ν (s, ω)) = LimitLinear.M h σ T R *ᵥ co d w s + (N h σ T R 1 *ᵥ inp (1 : E →L[ℝ] E) w ω + f) := by
          rw [hf, lin_eq]; abel
        have k1 : V (co d w (Φ h σ d κ ν (s, ω))) ≤ r₀ * V (co d w s) + (C * (n * ‖inp (1 : E →L[ℝ] E) w ω‖) + C * ‖f‖) := by
          rw [e1]
          refine (V3 _ _).trans (add_le_add (V4 _) ((V3 _ _).trans (add_le_add ((V2 _).trans ?_) (V2 _))))
          exact mul_le_mul_of_nonneg_left (by rw [hn]; exact mulVec_le' _ _) C0.le
        have k2 : C * ‖f‖ ≤ C * (ε₁ * (V (co d w s) + ‖inp (1 : E →L[ℝ] E) w ω‖)) := by
          refine mul_le_mul_of_nonneg_left (g.trans (mul_le_mul_of_nonneg_left ?_ ε0.le)) C0.le
          linarith [V1 (co d w s)]
        have k4 : V (co d w (Φ h σ d κ ν (s, ω))) ≤ r * V (co d w s) + C * (n + ε₁) * ‖inp (1 : E →L[ℝ] E) w ω‖ := by
          refine (k1.trans (add_le_add_right (add_le_add_right k2 _) _)).trans (le_of_eq ?_); rw [hr]; ring
        calc _ ≤ (r * V (co d w s) + C * (n + ε₁) * ‖inp (1 : E →L[ℝ] E) w ω‖) ^ p := pow_le_pow_left₀ (V0 _) k4 p
          _ ≤ _ := conv_pow rr0 rr1 (V0 _) (by positivity) p
          _ = _ := by rw [hF, mul_pow (C * (n + ε₁))]; ring
    have mw : Measurable fun ω : E × E => ENNReal.ofReal (‖inp (1 : E →L[ℝ] E) w ω‖ ^ p) :=
      (measurable_inp.norm.pow_const p).ennreal_ofReal
    have pb : NL E bad ≤ {s : E × Dir E | η ≤ dist (obs s) (R, 0)}.indicator 1 s + ENNReal.ofReal (C2 * (1 / d) ^ p) := by
      have b := Hb E d κ ν 1 P nrm_one hd2 R (dirac s) inferInstance
      have mo : MeasurableSet {s : E × Dir E | η ≤ dist (obs s) (R, 0)} :=
        measurableSet_le measurable_const (measurable_obs.dist measurable_const)
      rw [Measure.dirac_apply' _ mo, Measure.dirac_prod] at b
      refine le_trans ?_ b
      exact Measure.le_map_apply (μ := NL E) (f := Prod.mk s) measurable_prodMk_left.aemeasurable
        {q | ¬ Good h σ d κ R η (1 : E →L[ℝ] E) q}
    have pb' : NL E bad ≤ ENNReal.ofReal ((dist (obs s) (R, 0) / η) ^ p + C2 * (1 / d) ^ p) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      refine pb.trans (add_le_add_left ?_ _)
      by_cases hs' : η ≤ dist (obs s) (R, 0)
      · rw [Set.indicator_of_mem (show s ∈ {s : E × Dir E | η ≤ dist (obs s) (R, 0)} from hs')]
        rw [Pi.one_apply, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ ((one_le_div₀ η0).mpr hs'))
      · rw [Set.indicator_of_notMem (show s ∉ {s : E × Dir E | η ≤ dist (obs s) (R, 0)} from hs')]; exact zero_le
    have i1 := inp_pow hw p
    rw [← hm] at i1
    calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (r * V (co d w s) ^ p) + (ENNReal.ofReal F * ENNReal.ofReal (‖inp (1 : E →L[ℝ] E) w ω‖ ^ p) +
          bad.indicator (fun _ => ENNReal.ofReal (Q * (d ^ p * (1 + M) ^ p))) ω)) ∂NL E := lintegral_mono pt
      _ ≤ ENNReal.ofReal (r * V (co d w s) ^ p) + (ENNReal.ofReal F * ENNReal.ofReal m + ENNReal.ofReal (Q * (d ^ p * (1 + M) ^ p)) *
          ENNReal.ofReal ((dist (obs s) (R, 0) / η) ^ p + C2 * (1 / d) ^ p)) := by
        rw [lintegral_add_left measurable_const, lintegral_add_left (mw.const_mul _), lintegral_const_mul _ mw, lintegral_const,
          measure_univ, mul_one]
        gcongr
        exact (lintegral_indicator_const_le _ _).trans (mul_le_mul_right pb' _)
      _ ≤ _ := by
        rw [← ENNReal.ofReal_mul F0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (mul_nonneg rr0 v0) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have dp : d ^ p * (1 / d) ^ p = 1 := by rw [← mul_pow, mul_one_div_cancel d0.ne', one_pow]
        have q : Q * (d ^ p * (1 + M) ^ p) * ((dist (obs s) (R, 0) / η) ^ p + C2 * (1 / d) ^ p) =
            Q * (1 + M) ^ p * ((1 / η) ^ p * (d * dist (obs s) (R, 0)) ^ p + C2) := by
          calc _ = Q * (1 + M) ^ p * (d ^ p * (dist (obs s) (R, 0) / η) ^ p + C2 * (d ^ p * (1 / d) ^ p)) := by ring
            _ = _ := by rw [dp, div_eq_mul_one_div, mul_pow, mul_pow d]; ring
        rw [q]
        have z0 : 0 ≤ (d * dist (obs s) (R, 0)) ^ p := by positivity
        have z1 : 0 ≤ Q * (1 + M) ^ p := by positivity
        have z2 : 0 ≤ (1 / η) ^ p := by positivity
        have z3 : 0 ≤ ε * (d ^ p * ex h T d M₀ s) := by positivity
        have z4 : 0 ≤ F * m * (d * dist (obs s) (R, 0)) ^ p := by positivity
        have z5 : 0 ≤ Q * (1 + M) ^ p * (1 / η) ^ p := by positivity
        have z6 : 0 ≤ Q * (1 + M) ^ p * C2 * (d * dist (obs s) (R, 0)) ^ p := by positivity
        nlinarith
  · refine Op_le fun ω => ENNReal.ofReal_le_ofReal ((all ω).trans ?_)
    have f := H2 d hd3 s (by linarith)
    have g : (1 + ‖s.1‖) ^ p ≤ rexp (p * ‖s.1‖) := by
      rw [exp_nat_mul]
      exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp ‖s.1‖]) p
    have a1 : 0 ≤ (F * m + Q * (1 + M) ^ p * ((1 / η) ^ p + C2)) * (1 + (d * dist (obs s) (R, 0)) ^ p) := by positivity
    have a2 : 0 ≤ r * V (co d w s) ^ p := mul_nonneg rr0 v0
    calc _ ≤ Q * (d ^ p * rexp (p * ‖s.1‖)) := by gcongr
      _ = d ^ p * (Q * rexp (p * ‖s.1‖)) := by ring
      _ ≤ d ^ p * (ε * ex h T d M₀ s) := mul_le_mul_of_nonneg_left f (by positivity)
      _ = ε * (d ^ p * ex h T d M₀ s) := by ring
      _ ≤ _ := by linarith

end RTS.ObsDrift
