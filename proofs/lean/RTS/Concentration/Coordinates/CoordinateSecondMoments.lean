import RTS.Concentration.Coordinates.CoordinateStep

/-!
# Second moments of the coordinates (paper: `ass:C`(iii), `thm:limit`(i))

`err_L2`: in mean square a coordinate makes the step of the limit chain up to an error that is small compared with its own second
moment. `second_moment`: under every stationary law the coordinates have second moments bounded uniformly in the dimension, the
direction and the noise matrix, because the limit chain contracts an adapted norm.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal Nat

set_option linter.unusedSectionVars false

namespace RTS.CoordMoment

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift CoordNoise CoordPath CoordDrift CoordConcentration
  LimitLinear
  CoordStable CoordStep

section basic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h σ T R d κ ν c : ℝ} {K : E →L[ℝ] E} {e : E}

/-- The noise of the coordinate `e`. -/
noncomputable def inp (K : E →L[ℝ] E) (e : E) (ω : E × E) : Fin 2 → ℝ := ![⟪e, K ω.1⟫, ⟪e, ω.2⟫]

theorem vec_measurable {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun ω => (![f ω, g ω] : Fin 2 → ℝ) := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact hf
  · exact hg

theorem measurable_inp : Measurable (inp K e) := by
  have h1 : Measurable fun ω : E × E => ⟪e, K ω.1⟫ := by fun_prop
  have h2 : Measurable fun ω : E × E => ⟪e, ω.2⟫ := by fun_prop
  exact vec_measurable h1 h2

theorem measurable_co : Measurable (co (E := E) d e) := by
  have h2 : Measurable fun s : E × Dir E => (s.2 : E) := measurable_subtypeVal.comp measurable_snd
  exact vec_measurable (by fun_prop) (by fun_prop)

theorem two_norm (a b : ℝ) : ‖(![a, b] : Fin 2 → ℝ)‖ = max |a| |b| := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_) (max_le ?_ ?_)
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 0
  · exact norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 1

theorem co_norm (hd : 0 ≤ d) (he : ‖e‖ = 1) (s : E × Dir E) : ‖co d e s‖ ≤ d * (1 + ‖s.1‖) := by
  rw [co, two_norm]
  have a := abs_real_inner_le_norm e s.1
  have b := abs_real_inner_le_norm e (s.2 : E)
  rw [he, one_mul] at a b
  rw [unit_dir] at b
  have n := norm_nonneg s.1
  refine max_le ?_ ?_
  · rw [abs_mul, abs_of_nonneg hd]; exact mul_le_mul_of_nonneg_left (by linarith) hd
  · rw [abs_mul, abs_of_nonneg hd]; exact mul_le_mul_of_nonneg_left (by linarith) hd

theorem pow_four_le (x : ℝ) : x ^ 4 ≤ 24 * exp |x| := by
  have := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 4
  rw [show ((4 ! : ℕ) : ℝ) =
    24 by norm_num [Nat.factorial], div_le_iff₀ (by norm_num), ← abs_pow, abs_of_nonneg (by positivity)] at this
  linarith

/-- Fourth moments of the noise of a coordinate. -/
theorem inp_moment (hK : Nrm K c) (he : ‖e‖ = 1) :
    ∫⁻ ω, ENNReal.ofReal (‖inp K e ω‖ ^ 4) ∂NL E ≤ ENNReal.ofReal (24 * (2 * exp (4 * c) + 2 * exp (4 * 1))) := by
  have m1 : Measurable fun ζ : E => ENNReal.ofReal (exp |⟪e, K ζ⟫|) := by fun_prop
  have m2 : Measurable fun ω : E × E => ENNReal.ofReal (exp |⟪e, ω.2⟫|) := by fun_prop
  have q : ∀ ω : E × E, ENNReal.ofReal (‖inp K e ω‖ ^ 4) ≤
      ENNReal.ofReal 24 * (ENNReal.ofReal (exp |⟪e, K ω.1⟫|) + ENNReal.ofReal (exp |⟪e, ω.2⟫|)) := fun ω => by
    rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a := pow_four_le ⟪e, K ω.1⟫
    have b := pow_four_le ⟪e, ω.2⟫
    have a' := exp_pos |⟪e, K ω.1⟫|
    have b' := exp_pos |⟪e, ω.2⟫|
    rw [inp, two_norm]
    rcases max_choice |⟪e, K ω.1⟫| |⟪e, ω.2⟫| with h | h
    · rw [h, ← abs_pow, abs_of_nonneg (by positivity)]; linarith
    · rw [h, ← abs_pow, abs_of_nonneg (by positivity)]; linarith
  refine (lintegral_mono q).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ m2, int_fst m1]
  have b := int_le (stdGaussian E) (stdGaussian E) m2 fun _ => exp_one_inner he
  refine (mul_le_mul_right (add_le_add (exp_abs_innerK hK he) b) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]

/-- The step of the limit chain in matrix form. -/
theorem lin_eq (h σ T R : ℝ) (z w : Fin 2 → ℝ) : lin h σ (c0 h σ T R) z w = M h σ T R *ᵥ z + N h σ T R 1 *ᵥ w := by
  have e : w = ![1 * w 0, w 1] := by
    funext i
    fin_cases i
    · simp
    · rfl
  conv_lhs => rw [e]
  rw [← next_lin, next_eq]

theorem mulVec_le' (A : Matrix (Fin 2) (Fin 2) ℝ) (z : Fin 2 → ℝ) : ‖A *ᵥ z‖ ≤ CoordStable.rate A 1 * ‖z‖ := by
  simpa using CoordStable.mulVec_le A 1 z

/-- The distance between the step of a coordinate and the step of the limit chain. -/
noncomputable def er (h σ T R d κ ν : ℝ) (K : E →L[ℝ] E) (e : E) (q : (E × Dir E) × (E × E)) : ℝ :=
  ‖co d e (stepK h σ d κ ν K q) - lin h σ (c0 h σ T R) (co d e q.1) (inp K e q.2)‖

/-- A bound that holds for every value of the noise. -/
theorem er_le (h0 : 0 < h) (hd : 0 ≤ d) (he : ‖e‖ = 1) (q : (E × Dir E) × (E × E)) : er h σ T R d κ ν K e q ≤
    (1 + h + (CoordStable.rate (M h σ T R) 1 + CoordStable.rate (N h σ T R 1) 1)) * (d * (1 + ‖q.1.1‖)) +
      (CoordStable.rate (M h σ T R) 1 + CoordStable.rate (N h σ T R 1) 1) * ‖inp K e q.2‖ := by
  have r1 := CoordStable.rate_nonneg (M h σ T R) 1
  have r2 := CoordStable.rate_nonneg (N h σ T R 1) 1
  have a := co_norm hd he (stepK h σ d κ ν K q)
  have b := co_norm hd he q.1
  have s : ‖(stepK h σ d κ ν K q).1‖ ≤ ‖q.1.1‖ + h := (step_radius h0 q.1 _).1
  have n := norm_nonneg q.1.1
  have w := norm_nonneg (inp K e q.2)
  rw [er, lin_eq]
  refine (norm_sub_le _ _).trans ((add_le_add_right (norm_add_le _ _) _).trans ?_)
  have k1 := mulVec_le' (M h σ T R) (co d e q.1)
  have k2 := mulVec_le' (N h σ T R 1) (inp K e q.2)
  have k3 := mul_le_mul_of_nonneg_left b r1
  have k4 : d * (1 + ‖(stepK h σ d κ ν K q).1‖) ≤ (1 + h) * (d * (1 + ‖q.1.1‖)) := by
    have : 1 + ‖(stepK h σ d κ ν K q).1‖ ≤ (1 + h) * (1 + ‖q.1.1‖) := by nlinarith
    calc d * (1 + ‖(stepK h σ d κ ν K q).1‖) ≤ d * ((1 + h) * (1 + ‖q.1.1‖)) := mul_le_mul_of_nonneg_left this hd
      _ = _ := by ring
  have k5 : 0 ≤ CoordStable.rate (N h σ T R 1) 1 * (d * (1 + ‖q.1.1‖)) := by positivity
  have k6 : 0 ≤ CoordStable.rate (M h σ T R) 1 * ‖inp K e q.2‖ := by positivity
  linarith

theorem int_fstS {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] (μ : Measure S) (N : Measure Ω) [SFinite μ]
    [IsProbabilityMeasure N] {f : S → ℝ≥0∞} (hf : Measurable f) : ∫⁻ q, f q.1 ∂μ.prod N = ∫⁻ s, f s ∂μ := by
  have e := lintegral_map (μ := μ.prod N) hf (measurable_fst : Measurable (Prod.fst : S × Ω → S))
  rw [Measure.map_fst_prod, measure_univ, one_smul] at e
  exact e.symm

theorem sum_int {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {f0 f1 f2 : Ω → ℝ≥0∞}
    (m0 : Measurable f0)
    (m1 : Measurable f1) (m2 : Measurable f2) (bad : Set Ω) (k0 a0 a1 a2 a3 : ℝ≥0∞) :
    ∫⁻ ω, (k0 * f0 ω + (a0 + (a1 * f1 ω + (a2 * f2 ω + bad.indicator (fun _ => a3) ω)))) ∂P ≤
      k0 * ∫⁻ ω, f0 ω ∂P + (a0 + (a1 * ∫⁻ ω, f1 ω ∂P + (a2 * ∫⁻ ω, f2 ω ∂P + a3 * P bad))) := by
  rw [lintegral_add_left (by fun_prop), lintegral_add_left measurable_const, lintegral_add_left (by fun_prop),
    lintegral_add_left (by fun_prop), lintegral_const_mul _ m0, lintegral_const_mul _ m1, lintegral_const_mul _ m2,
      lintegral_const,
    measure_univ, mul_one]
  gcongr
  exact lintegral_indicator_const_le _ _

/-- The square of the error on the good event and off it. -/
theorem er_pt {z w W r d ε ε₁ A2 A3 : ℝ} (d0 : 0 < d) (r0 : 0 ≤ r) (hε : 0 < ε) (e10 : 0 < ε₁) (e12 : 2 * ε₁ ≤ ε)
    (e13 : ε₁ ^ 2 ≤ ε₁) {X : Type*} {bad : Set X} {q : X} (hg : q ∉ bad → r ≤ ε₁ * (z + w)) (hb : r ≤ A3 * (d * W) + A2 * w) :
    ENNReal.ofReal (r ^ 2) ≤ ENNReal.ofReal ε * ENNReal.ofReal (z ^ 2) +
      (ENNReal.ofReal (2 * ε₁) + (ENNReal.ofReal (A3 ^ 2 / d) * ENNReal.ofReal (W ^ 4) +
        (ENNReal.ofReal (2 * ε₁ + A2 ^ 2 / d) * ENNReal.ofReal (w ^ 4) +
          bad.indicator (fun _ => ENNReal.ofReal (A3 ^ 2 * d ^ 5 + A2 ^ 2 * d)) q))) := by
  have p1 : 0 ≤ ε * z ^ 2 := by positivity
  have p2 : 0 ≤ A3 ^ 2 / d * W ^ 4 := by positivity
  have p3 : 0 ≤ (2 * ε₁ + A2 ^ 2 / d) * w ^ 4 := by positivity
  have p4 : 0 ≤ A3 ^ 2 * d ^ 5 + A2 ^ 2 * d := by positivity
  by_cases G : q ∈ bad
  · rw [Set.indicator_of_mem G]
    rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add p3 p4, ← ENNReal.ofReal_add p2 (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add p1 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k1 : r ^ 2 ≤ (A3 * (d * W) + A2 * w) ^ 2 := pow_le_pow_left₀ r0 hb 2
    have k2 : (A3 * (d * W) + A2 * w) ^ 2 ≤ A3 ^ 2 * (2 * (d ^ 2 * W ^ 2)) + A2 ^ 2 * (2 * w ^ 2) := by
      nlinarith [sq_nonneg (A3 * (d * W) - A2 * w)]
    have k3 : 2 * (d ^ 2 * W ^ 2) ≤ d ^ 5 + W ^ 4 / d := by
      rw [← sub_nonneg, show d ^ 5 + W ^ 4 / d - 2 * (d ^ 2 * W ^ 2) = (d ^ 3 - W ^ 2) ^ 2 / d by field_simp; ring]
      positivity
    have k4 : 2 * w ^ 2 ≤ d + w ^ 4 / d := by
      rw [← sub_nonneg, show d + w ^ 4 / d - 2 * w ^ 2 = (d - w ^ 2) ^ 2 / d by field_simp; ring]
      positivity
    have k5 := mul_le_mul_of_nonneg_left k3 (sq_nonneg A3)
    have k6 := mul_le_mul_of_nonneg_left k4 (sq_nonneg A2)
    have k7 : A3 ^ 2 * (W ^ 4 / d) = A3 ^ 2 / d * W ^ 4 := by ring
    have k8 : A2 ^ 2 * (w ^ 4 / d) = A2 ^ 2 / d * w ^ 4 := by ring
    have k9 : 0 ≤ 2 * ε₁ * w ^ 4 := by positivity
    linarith
  · rw [Set.indicator_of_notMem G, add_zero]
    rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add p2 p3, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add p1 (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have k1 : r ^ 2 ≤ ε₁ ^ 2 * (z + w) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ r0 (hg G) 2
    have k2 : (z + w) ^ 2 ≤ 2 * z ^ 2 + 2 * (1 + w ^ 4) := by nlinarith [sq_nonneg (z - w), sq_nonneg (w ^ 2 - 1), sq_nonneg w]
    have k3 : r ^ 2 ≤ ε₁ * (2 * z ^ 2 + 2 * (1 + w ^ 4)) := k1.trans (mul_le_mul e13 k2 (sq_nonneg _) e10.le)
    have k4 : 2 * ε₁ * z ^ 2 ≤ ε * z ^ 2 := mul_le_mul_of_nonneg_right e12 (sq_nonneg z)
    have k5 : 0 ≤ A2 ^ 2 / d * w ^ 4 := by positivity
    linarith

/-- The arithmetic of the constants. -/
theorem er_const {d ε ε₁ A2 A3 B C C3 : ℝ} (d1 : 1 ≤ d) (A : 0 ≤ C) (hε : 0 < ε) (e12 : 4 * (1 + C3) * ε₁ ≤ ε)
    (hd : 2 * (A3 ^ 2 * (C + B) + A2 ^ 2 * (C + C3)) / ε ≤ d) :
    2 * ε₁ + (A3 ^ 2 / d * B + ((2 * ε₁ + A2 ^ 2 / d) * C3 + (A3 ^ 2 * d ^ 5 + A2 ^ 2 * d) * (C * (1 / d) ^ 6))) ≤ ε := by
  have d0 : 0 < d := by linarith
  have b1 : (A3 ^ 2 * d ^ 5 + A2 ^ 2 * d) * (C * (1 / d) ^ 6) ≤ (A3 ^ 2 + A2 ^ 2) * C / d := by
    rw [show (A3 ^ 2 * d ^ 5 + A2 ^ 2 * d) * (C * (1 / d) ^ 6) = (A3 ^ 2 + A2 ^ 2 * (1 / d ^ 4)) * C / d by field_simp]
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) d0.le
    have : 1 / d ^ 4 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by linarith)
    nlinarith [sq_nonneg A2]
  have b2 : (A3 ^ 2 * (C + B) + A2 ^ 2 * (C + C3)) / d ≤ ε / 2 := by
    rw [div_le_iff₀ hε] at hd
    rw [div_le_div_iff₀ d0 (by norm_num)]; linarith
  have b3 : (A3 ^ 2 * (C + B) + A2 ^ 2 * (C + C3)) / d = (A3 ^ 2 + A2 ^ 2) * C / d + A3 ^ 2 / d * B + A2 ^ 2 / d * C3 := by ring
  have b4 : 2 * ε₁ + 2 * ε₁ * C3 ≤ ε / 2 := by linarith
  linarith

end basic

variable {h σ T R : ℝ}

/-- **One step in mean square.** -/
theorem err_L2 (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) (c : ℝ) {B : ℝ} (B0 : 0 ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ C₁, 0 ≤ C₁ → ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c →
      D₀ ≤ d →
      |ν ^ 2 * d ^ 2 - T| ≤ η → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
        ∫⁻ s, ENNReal.ofReal ((1 + ‖s.1‖) ^ 4) ∂μ ≤ ENNReal.ofReal B →
        μ {s | η ≤ dist (obs s) (R, 0)} ≤ ENNReal.ofReal (C₁ * (1 / d) ^ 6) → ∀ e : E, ‖e‖ = 1 →
          ∫⁻ q, ENNReal.ofReal (er h σ T R d κ ν K e q ^ 2) ∂μ.prod (NL E) ≤
            ENNReal.ofReal ε * ∫⁻ s, ENNReal.ofReal (‖co d e s‖ ^ 2) ∂μ + ENNReal.ofReal ε := by
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = 24 * (2 * exp (4 * c) + 2 * exp (4 * 1)) := ⟨_, rfl⟩
  have C30 : 0 ≤ C3 := by rw [hC3]; positivity
  obtain ⟨A2, hA2⟩ : ∃ A2, A2 = CoordStable.rate (M h σ T R) 1 + CoordStable.rate (N h σ T R 1) 1 := ⟨_, rfl⟩
  have A20 : 0 ≤ A2 := by rw [hA2]; exact add_nonneg (CoordStable.rate_nonneg _ _) (CoordStable.rate_nonneg _ _)
  obtain ⟨A3, hA3⟩ : ∃ A3, A3 = 1 + h + A2 := ⟨_, rfl⟩
  have A30 : 0 ≤ A3 := by rw [hA3]; positivity
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = min 1 (ε / (4 * (1 + C3))) := ⟨_, rfl⟩
  have e10 : 0 < ε₁ := by rw [hε₁]; exact lt_min one_pos (by positivity)
  have e11 : ε₁ ≤ 1 := by rw [hε₁]; exact min_le_left _ _
  have e12 : 4 * (1 + C3) * ε₁ ≤ ε := by
    have : ε₁ ≤ ε / (4 * (1 + C3)) := by rw [hε₁]; exact min_le_right _ _
    rwa [le_div_iff₀' (by positivity)] at this
  have e13 : ε₁ ^ 2 ≤ ε₁ := by nlinarith
  obtain ⟨η, η0, D1, Hn⟩ := near h0 hσ hT hR e10
  obtain ⟨C2, C20, Hb⟩ := bad_le (h := h) (σ := σ) (T := T) η0 c 6
  refine ⟨η, η0, fun C₁ C10 => ?_⟩
  refine ⟨max D1 (max (4 * c) (2 * (A3 ^ 2 * (C₁ + C2 + B) + A2 ^ 2 * (C₁ + C2 + C3)) / ε)), ?_⟩
  intro E _ _ _ _ _ d κ ν K P hK hd hν μ _ hB hμ e he
  have hd1 := (le_max_left _ _).trans hd
  have hd2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hd3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have d4 := P.d4
  have d0 : 0 < d := by linarith
  -- pointwise
  let bad : Set ((E × Dir E) × (E × E)) := {q | ¬ Good h σ d κ R η K q}
  have pt : ∀ q, ENNReal.ofReal (er h σ T R d κ ν K e q ^ 2) ≤ ENNReal.ofReal ε * ENNReal.ofReal (‖co d e q.1‖ ^ 2) +
      (ENNReal.ofReal (2 * ε₁) + (ENNReal.ofReal (A3 ^ 2 / d) * ENNReal.ofReal ((1 + ‖q.1.1‖) ^ 4) +
        (ENNReal.ofReal (2 * ε₁ + A2 ^ 2 / d) * ENNReal.ofReal (‖inp K e q.2‖ ^ 4) +
          bad.indicator (fun _ => ENNReal.ofReal (A3 ^ 2 * d ^ 5 + A2 ^ 2 * d)) q))) := fun q => by
    refine er_pt d0 (norm_nonneg _) hε e10 (by nlinarith) e13 (fun G => ?_) ?_
    · exact Hn E d κ ν K P hd1 hν q (not_not.mp G) e
    · rw [hA3, hA2]; exact er_le h0 d0.le he q
  -- integrals
  have mc : Measurable fun s : E × Dir E => ENNReal.ofReal (‖co d e s‖ ^ 2) := (measurable_co.norm.pow_const 2).ennreal_ofReal
  have mW : Measurable fun s : E × Dir E => ENNReal.ofReal ((1 + ‖s.1‖) ^ 4) := by fun_prop
  have mw : Measurable fun ω : E × E => ENNReal.ofReal (‖inp K e ω‖ ^ 4) := (measurable_inp.norm.pow_const 4).ennreal_ofReal
  have i0 := int_fstS μ (NL E) mc
  have i1 := (int_fstS μ (NL E) mW).trans_le hB
  have i2 : ∫⁻ q, ENNReal.ofReal (‖inp K e q.2‖ ^ 4) ∂μ.prod (NL E) ≤ ENNReal.ofReal C3 :=
    int_le μ (NL E) (mw.comp measurable_snd) fun s => by rw [hC3]; exact inp_moment hK he
  have i3 : (μ.prod (NL E)) bad ≤ ENNReal.ofReal ((C₁ + C2) * (1 / d) ^ 6) := by
    refine (Hb E d κ ν K P hK hd2 R μ inferInstance).trans ((add_le_add_left hμ _).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  refine (lintegral_mono pt).trans ((sum_int _ (mc.comp measurable_fst) (mW.comp measurable_fst) (mw.comp measurable_snd)
    bad _ _ _ _ _).trans ?_)
  simp only [Function.comp_apply]
  rw [i0]
  refine add_le_add_right ?_ _
  have a1 := mul_le_mul_right i1 (ENNReal.ofReal (A3 ^ 2 / d))
  have a2 := mul_le_mul_right i2 (ENNReal.ofReal (2 * ε₁ + A2 ^ 2 / d))
  have a3 := mul_le_mul_right i3 (ENNReal.ofReal (A3 ^ 2 * d ^ 5 + A2 ^ 2 * d))
  refine (add_le_add_right (add_le_add a1 (add_le_add a2 a3)) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (er_const (by linarith) (by positivity) hε e12 hd3)

/-! ### The recursion for the second moment -/

theorem split_sq {a b r v : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (a0 : 0 ≤ a) (ha : a ≤ r * v) :
    (a + b) ^ 2 ≤ r * v ^ 2 + 2 / (1 - r) * b ^ 2 := by
  have t0 : 0 < 1 + r := by linarith
  have t1 : 0 < 1 - r := by linarith
  have k1 : (a + b) ^ 2 ≤ 2 / (1 + r) * a ^ 2 + 2 / (1 - r) * b ^ 2 := by
    rw [← sub_nonneg, show 2 / (1 + r) * a ^ 2 + 2 / (1 - r) * b ^ 2 - (a + b) ^ 2 =
      ((1 - r) * a - (1 + r) * b) ^ 2 / ((1 + r) * (1 - r)) by field_simp; ring]
    positivity
  have k2 : 2 / (1 + r) * a ^ 2 ≤ r * v ^ 2 := by
    have h1 : a ^ 2 ≤ (r * v) ^ 2 := pow_le_pow_left₀ a0 ha 2
    rw [div_mul_eq_mul_div, div_le_iff₀ t0]
    nlinarith [mul_nonneg r0 (sq_nonneg v), mul_nonneg (mul_nonneg r0 t1.le) (sq_nonneg v)]
  linarith

/-- A finite quantity that is bounded by a contraction of itself. -/
theorem solve {J : ℝ≥0∞} (hJ : J ≠ ∞) {q b : ℝ} (q0 : 0 ≤ q) (q1 : q < 1) (b0 : 0 ≤ b)
    (H : J ≤ ENNReal.ofReal q * J + ENNReal.ofReal b) : J ≤ ENNReal.ofReal (b / (1 - q)) := by
  obtain ⟨j, hj⟩ : ∃ j, j = J.toReal := ⟨_, rfl⟩
  have j0 : 0 ≤ j := by rw [hj]; exact ENNReal.toReal_nonneg
  have e : J = ENNReal.ofReal j := by rw [hj, ENNReal.ofReal_toReal hJ]
  rw [e, ← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_add (by positivity) b0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at H
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (by linarith)]; linarith

/-- One step for the square of an adapted norm. -/
theorem V_step {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E]
    {d κ ν : ℝ} {K : E →L[ℝ] E} {e : E} {V : (Fin 2 → ℝ) → ℝ} {r C : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (C0 : 0 < C)
    (V1 : ∀ z, ‖z‖ ≤ V z) (V2 : ∀ z, V z ≤ C * ‖z‖) (V3 : ∀ z w, V (z + w) ≤ V z + V w) (V4 : ∀ z, V (M h σ T R *ᵥ z) ≤ r * V z)
    (q : (E × Dir E) × (E × E)) : V (co d e (stepK h σ d κ ν K q)) ^ 2 ≤ r * V (co d e q.1) ^ 2 +
      (4 / (1 - r) * (C * CoordStable.rate (N h σ T R 1) 1) ^ 2 * (1 + ‖inp K e q.2‖ ^ 4) +
        4 / (1 - r) * C ^ 2 * er h σ T R d κ ν K e q ^ 2) := by
  obtain ⟨z, hz⟩ : ∃ z, z = co d e q.1 := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = inp K e q.2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = co d e (stepK h σ d κ ν K q) - lin h σ (c0 h σ T R) (co d e q.1) (inp K e q.2) := ⟨_, rfl⟩
  have e0 : er h σ T R d κ ν K e q = ‖f‖ := by rw [er, hf]
  have n0 := CoordStable.rate_nonneg (N h σ T R 1) 1
  obtain ⟨n, hn⟩ : ∃ n, n = CoordStable.rate (N h σ T R 1) 1 := ⟨_, rfl⟩
  rw [← hn] at n0
  have e1 : co d e (stepK h σ d κ ν K q) = M h σ T R *ᵥ z + (N h σ T R 1 *ᵥ w + f) := by
    rw [hf, lin_eq, hz, hw]; abel
  have k1 : V (co d e (stepK h σ d κ ν K q)) ≤ V (M h σ T R *ᵥ z) + (C * (n * ‖w‖) + C * ‖f‖) := by
    rw [e1]
    refine (V3 _ _).trans (add_le_add_right ((V3 _ _).trans (add_le_add ((V2 _).trans ?_) (V2 _))) _)
    exact mul_le_mul_of_nonneg_left (by rw [hn]; exact mulVec_le' _ w) C0.le
  have v0 : 0 ≤ V (co d e (stepK h σ d κ ν K q)) := (norm_nonneg _).trans (V1 _)
  have v1 : 0 ≤ V (M h σ T R *ᵥ z) := (norm_nonneg _).trans (V1 _)
  have k2 := (pow_le_pow_left₀ v0 k1 2).trans (split_sq r0 r1 v1 (V4 z))
  have k3 : (C * (n * ‖w‖) + C * ‖f‖) ^ 2 ≤ 2 * ((C * n) ^ 2 * (1 + ‖w‖ ^ 4)) + 2 * (C ^ 2 * ‖f‖ ^ 2) := by
    have a1 : ‖w‖ ^ 2 ≤ 1 + ‖w‖ ^ 4 := by nlinarith [sq_nonneg (‖w‖ ^ 2 - 1), sq_nonneg ‖w‖]
    have a2 := mul_le_mul_of_nonneg_left a1 (sq_nonneg (C * n))
    nlinarith [sq_nonneg (C * (n * ‖w‖) - C * ‖f‖)]
  have t1 : 0 < 2 / (1 - r) := div_pos two_pos (by linarith)
  have k4 := mul_le_mul_of_nonneg_left k3 t1.le
  rw [e0, ← hn, ← hz, ← hw]
  refine (k2.trans (add_le_add_right k4 _)).trans (le_of_eq ?_)
  ring

/-- **Second moments of the coordinates** are bounded uniformly in the dimension, the direction and the noise matrix. -/
theorem second_moment (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) (hR : 0 < R) (fix : Fl h σ T (R, 0) = (R, 0)) (c : ℝ) {B : ℝ}
    (B0 : 0 ≤ B) :
    ∃ η, 0 < η ∧ ∃ B₂, 0 ≤ B₂ ∧ ∀ C₁, 0 ≤ C₁ → ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c →
      D₀ ≤ d →
      |ν ^ 2 * d ^ 2 - T| ≤ η → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stat (stepK h σ d κ ν K) (NL E) μ →
        ∫⁻ s, ENNReal.ofReal ((1 + ‖s.1‖) ^ 4) ∂μ ≤ ENNReal.ofReal B →
        μ {s | η ≤ dist (obs s) (R, 0)} ≤ ENNReal.ofReal (C₁ * (1 / d) ^ 6) → ∀ e : E, ‖e‖ = 1 →
          ∫⁻ s, ENNReal.ofReal (‖co d e s‖ ^ 2) ∂μ ≤ ENNReal.ofReal B₂ := by
  obtain ⟨V, r, C, r0, r1, C0, Vc, V1, V2, V3, V4⟩ := adapted (stable h0 hR hσ hT fix)
  have t1 : 0 < 1 - r := by linarith
  obtain ⟨C6, hC6⟩ : ∃ C6, C6 = 4 / (1 - r) * C ^ 2 := ⟨_, rfl⟩
  have C60 : 0 < C6 := by rw [hC6]; positivity
  obtain ⟨C7, hC7⟩ : ∃ C7, C7 = 4 / (1 - r) * (C * CoordStable.rate (N h σ T R 1) 1) ^ 2 := ⟨_, rfl⟩
  have C70 : 0 ≤ C7 := by rw [hC7]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (1 - r) / (2 * C6) := ⟨_, rfl⟩
  have ε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = 24 * (2 * exp (4 * c) + 2 * exp (4 * 1)) := ⟨_, rfl⟩
  have C30 : 0 ≤ C3 := by rw [hC3]; positivity
  obtain ⟨η, η0, H⟩ := err_L2 h0 hσ hT hR c B0 ε0
  refine ⟨η, η0, (C7 * (1 + C3) + C6 * ε) / (1 - (r + C6 * ε)), ?_, fun C₁ C10 => ?_⟩
  · have : r + C6 * ε < 1 := by rw [hε]; field_simp; linarith
    exact div_nonneg (by positivity) (by linarith)
  obtain ⟨D₀, H⟩ := H C₁ C10
  refine ⟨D₀, ?_⟩
  intro E _ _ _ _ _ d κ ν K P hK hd hν μ _ hst hB hμ e he
  have L2 := H E d κ ν K P hK hd hν μ inferInstance hB hμ e he
  have d0 : 0 < d := by linarith [P.d4]
  have mV : Measurable fun s : E × Dir E => ENNReal.ofReal (V (co d e s) ^ 2) :=
    ((Vc.measurable.comp measurable_co).pow_const 2).ennreal_ofReal
  obtain ⟨J, hJ⟩ : ∃ J, J = ∫⁻ s, ENNReal.ofReal (V (co d e s) ^ 2) ∂μ := ⟨_, rfl⟩
  have IJ : ∫⁻ s, ENNReal.ofReal (‖co d e s‖ ^ 2) ∂μ ≤ J := by
    rw [hJ]
    exact lintegral_mono fun s => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (V1 _) 2)
  have Jf : J ≠ ∞ := by
    have : J ≤ ENNReal.ofReal ((C * d) ^ 2) * ENNReal.ofReal B := by
      rw [hJ]
      refine le_trans (lintegral_mono (g := fun s : E × Dir E => ENNReal.ofReal ((C * d) ^ 2) * ENNReal.ofReal ((1 + ‖s.1‖) ^ 4))
        fun s => ?_) ?_
      · beta_reduce
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have n := norm_nonneg s.1
        have a1 : V (co d e s) ≤ C * d * (1 + ‖s.1‖) := by
          rw [mul_assoc]; exact (V2 _).trans (mul_le_mul_of_nonneg_left (co_norm d0.le he s) C0.le)
        refine (pow_le_pow_left₀ ((norm_nonneg _).trans (V1 _)) a1 2).trans ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by norm_num)) (by positivity)
      · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right hB _
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) this
  -- one step
  have mw : Measurable fun ω : E × E => ENNReal.ofReal (‖inp K e ω‖ ^ 4) := (measurable_inp.norm.pow_const 4).ennreal_ofReal
  have pt : ∀ q : (E × Dir E) × (E × E), ENNReal.ofReal (V (co d e (stepK h σ d κ ν K q)) ^ 2) ≤
      ENNReal.ofReal r * ENNReal.ofReal (V (co d e q.1) ^ 2) + (ENNReal.ofReal C7 * (1 + ENNReal.ofReal (‖inp K e q.2‖ ^ 4)) +
        ENNReal.ofReal C6 * ENNReal.ofReal (er h σ T R d κ ν K e q ^ 2)) := fun q => by
    have k := V_step (d := d) (κ := κ) (ν := ν) (K := K) (e := e) r0 r1 C0 V1 V2 V3 V4 q
    rw [← hC6, ← hC7] at k
    refine (ENNReal.ofReal_le_ofReal k).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul r0, ENNReal.ofReal_mul C70, ENNReal.ofReal_mul C60.le, ENNReal.ofReal_add zero_le_one (by positivity),
      ENNReal.ofReal_one]
  have st : J = ∫⁻ q, ENNReal.ofReal (V (co d e (stepK h σ d κ ν K q)) ^ 2) ∂μ.prod (NL E) := by
    rw [hJ]
    conv_lhs => rw [← hst]
    exact lintegral_map mV measurable_stepK
  have K1 : J ≤ ENNReal.ofReal r * J + (ENNReal.ofReal C7 * (1 + ENNReal.ofReal C3) +
      ENNReal.ofReal C6 * (ENNReal.ofReal ε * J + ENNReal.ofReal ε)) := by
    conv_lhs => rw [st]
    refine (lintegral_mono pt).trans ?_
    have m1 : Measurable fun q : (E × Dir E) × (E × E) => ENNReal.ofReal r * ENNReal.ofReal (V (co d e q.1) ^ 2) :=
      (mV.comp measurable_fst).const_mul _
    have m2 : Measurable fun q : (E × Dir E) × (E × E) => ENNReal.ofReal C7 * (1 + ENNReal.ofReal (‖inp K e q.2‖ ^ 4)) :=
      (measurable_const.add (mw.comp measurable_snd)).const_mul _
    rw [lintegral_add_left m1, lintegral_add_left m2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, int_fstS μ (NL E) mV, ← hJ,
      lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
    have i2 : ∫⁻ q, ENNReal.ofReal (‖inp K e q.2‖ ^ 4) ∂μ.prod (NL E) ≤ ENNReal.ofReal C3 :=
      int_le μ (NL E) (mw.comp measurable_snd) fun s => by rw [hC3]; exact inp_moment hK he
    have L3 := L2.trans (add_le_add_left (mul_le_mul_right IJ _) _)
    gcongr
  have K2 : J ≤ ENNReal.ofReal (r + C6 * ε) * J + ENNReal.ofReal (C7 * (1 + C3) + C6 * ε) := by
    refine K1.trans_eq ?_
    rw [ENNReal.ofReal_add r0 (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul C60.le,
      ENNReal.ofReal_mul C70, ENNReal.ofReal_add zero_le_one C30, ENNReal.ofReal_one]
    ring
  refine IJ.trans (solve Jf (by positivity) ?_ (by positivity) K2)
  rw [hε]; field_simp; linarith

end RTS.CoordMoment
