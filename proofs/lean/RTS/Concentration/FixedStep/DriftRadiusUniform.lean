import RTS.Concentration.FixedStep.RadiusConcentration

/-!
# The radius of the two-step drift depends on `h` and `σ` only (paper: `lem:apx-drift`)

`StepDrift.two_step_drift` and `Concentration.exp_moment` choose the radius after `θ` and the limit `T` of `ν² D`. Here it is chosen
before them, and the drift and the moment bound of the stationary laws use the same radius (`drift`).
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.RevSDrift

open Sampler LyapunovStep NoisyStep StepNoise StepMoments NoisyDrift StepDrift Concentration

variable {h σ : ℝ}

set_option maxHeartbeats 1000000 in
/-- The two-step drift, with a radius that depends on `h` and `σ` only. -/
theorem two_step (h0 : 0 < h) (hσ : 0 < σ) : ∃ rs, 0 ≤ rs ∧ ∀ (T θ : ℝ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → 0 < θ →
    (T + 1) * θ ≤ 1 / 20 → ∀ t : ℝ, 0 ≤ t → ∀ s : E × Dir E, rs ≤ ‖s.1‖ →
      PP h σ d κ ν (PP h σ d κ ν fun s => ENNReal.ofReal (exp (t * ‖s.1‖))) s ≤
        ENNReal.ofReal ((exp (-(t * h / 10)) + 24 * exp 4 * exp (2 * t * h - θ * d)) *
          exp (t * ‖s.1‖)) := by
  obtain ⟨ρW, r0, K⟩ := kick_far h0 hσ
  refine ⟨ρW + 22 * h, by positivity, ?_⟩
  intro T θ E _ _ _ _ _ d κ ν P θ0 hθ t ht s hs
  have d4 := P.d4
  have hE : 2 ≤ Module.finrank ℝ E := le_trans (by norm_num) P.h16
  have G := fun s : E × Dir E => step_good (T := T) h0 hσ K (by linarith : 1 ≤ d) P.k1.1 P.hT P.hν
    P.hνT θ0 hθ hE s
  obtain ⟨r, hr⟩ : ∃ r, r = ‖s.1‖ := ⟨_, rfl⟩
  rw [← hr] at hs ⊢
  obtain ⟨A, hA⟩ : ∃ A, A = exp (t * (r - h / 10)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = exp (t * (r + 2 * h)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = B * exp (-(θ * d)) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  have B0 : 0 < B := by rw [hB]; positivity
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have J0 : ∀ u n ζ : E, 0 ≤ c * J3 d u n ζ := fun u n ζ => by unfold J3; positivity
  obtain ⟨n₁, hn₁, H₁⟩ := G s
  have fin : ENNReal.ofReal ((exp (-(t * h / 10)) + 24 * exp 4 * exp (2 * t * h - θ * d)) *
      exp (t * r)) = ENNReal.ofReal A + ENNReal.ofReal (c * (6 * exp 4)) +
        ENNReal.ofReal (c * (6 * exp 4)) + ENNReal.ofReal (c * (6 * exp 4)) +
          ENNReal.ofReal (c * (6 * exp 4)) := by
    have : 0 ≤ c * (6 * exp 4) := by positivity
    rw [← ENNReal.ofReal_add A0.le this, ← ENNReal.ofReal_add (by positivity) this,
      ← ENNReal.ofReal_add (by positivity) this, ← ENNReal.ofReal_add (by positivity) this]
    congr 1
    have e1 : A = exp (-(t * h / 10)) * exp (t * r) := by rw [hA, ← exp_add]; congr 1; ring
    have e2 : c = exp (2 * t * h - θ * d) * exp (t * r) := by
      rw [hc, hB, ← exp_add, ← exp_add]; congr 1; ring
    rw [e1, e2]; ring
  rw [fin, PP]
  calc _ ≤ ∫⁻ ζ, (ENNReal.ofReal A + ENNReal.ofReal (c * (6 * exp 4)) +
          ENNReal.ofReal (c * (6 * exp 4)) + ENNReal.ofReal (c * (6 * exp 4)) +
            ENNReal.ofReal (c * J3 d (s.2 : E) n₁ ζ)) ∂stdGaussian E := by
        refine lintegral_mono fun ζ₁ => ?_
        obtain ⟨n₁', hn₁', H₁'⟩ := H₁ ζ₁
        calc _ ≤ ∫⁻ ζ', (ENNReal.ofReal A + ENNReal.ofReal (c * (6 * exp 4)) +
              ENNReal.ofReal (c * (6 * exp 4)) + ENNReal.ofReal (c * J3 d (s.2 : E) n₁ ζ₁) +
                ENNReal.ofReal (c * J3 d (dirK h σ d κ s.1 s.2 ζ₁ : E) n₁' ζ')) ∂stdGaussian E := by
              refine lintegral_mono fun ζ₁' => ?_
              obtain ⟨n₂, hn₂, H₂⟩ := G (step h σ d κ ν s (ζ₁, ζ₁'))
              generalize hs₁ : step h σ d κ ν s (ζ₁, ζ₁') = s₁ at *
              rw [PP]
              calc _ ≤ ∫⁻ ζ, (ENNReal.ofReal A + ENNReal.ofReal (c * (6 * exp 4)) +
                    ENNReal.ofReal (c * J3 d (s.2 : E) n₁ ζ₁) +
                    ENNReal.ofReal (c * J3 d (dirK h σ d κ s.1 s.2 ζ₁ : E) n₁' ζ₁') +
                      ENNReal.ofReal (c * J3 d (s₁.2 : E) n₂ ζ)) ∂stdGaussian E := by
                    refine lintegral_mono fun ζ₂ => ?_
                    obtain ⟨n₂', hn₂', H₂'⟩ := H₂ ζ₂
                    calc _ ≤ ∫⁻ ζ', (ENNReal.ofReal A + ENNReal.ofReal (c * J3 d (s.2 : E) n₁ ζ₁) +
                          ENNReal.ofReal (c * J3 d (dirK h σ d κ s.1 s.2 ζ₁ : E) n₁' ζ₁') +
                          ENNReal.ofReal (c * J3 d (s₁.2 : E) n₂ ζ₂) +
                          ENNReal.ofReal (c * J3 d (dirK h σ d κ s₁.1 s₁.2 ζ₂ : E) n₂' ζ'))
                            ∂stdGaussian E := by
                          refine lintegral_mono fun ζ₂' => ?_
                          rw [← ENNReal.ofReal_add A0.le (J0 _ _ _),
                            ← ENNReal.ofReal_add (add_nonneg A0.le (J0 _ _ _)) (J0 _ _ _),
                            ← ENNReal.ofReal_add (add_nonneg (add_nonneg A0.le (J0 _ _ _)) (J0 _ _ _))
                              (J0 _ _ _),
                            ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg A0.le
                              (J0 _ _ _)) (J0 _ _ _)) (J0 _ _ _)) (J0 _ _ _)]
                          refine ENNReal.ofReal_le_ofReal ?_
                          have k1 := J0 (s.2 : E) n₁ ζ₁
                          have k2 := J0 (dirK h σ d κ s.1 s.2 ζ₁ : E) n₁' ζ₁'
                          have k3 := J0 (s₁.2 : E) n₂ ζ₂
                          have k4 := J0 (dirK h σ d κ s₁.1 s₁.2 ζ₂ : E) n₂' ζ₂'
                          obtain ⟨w1, w2, w3⟩ := step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s
                            (ζ₁, ζ₁')
                          obtain ⟨v1, v2, v3⟩ := step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s₁
                            (ζ₂, ζ₂')
                          rw [hs₁] at w1 w3
                          rw [← hr] at w1 w2
                          have big : exp (t * ‖(step h σ d κ ν s₁ (ζ₂, ζ₂')).1‖) ≤ B := by
                            rw [hB]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht)
                          have bad : ∀ u n ζ : E, ¬ StepNoise.Mod θ d u n ζ → B ≤ c * J3 d u n ζ := by
                            intro u n ζ hh
                            rw [hc, mul_assoc]; exact le_mul_of_one_le_right B0.le (not_mod hh)
                          by_cases g1 : StepNoise.Mod θ d (s.2 : E) n₁ ζ₁
                          swap; · have := bad _ _ _ g1; linarith
                          by_cases g2 : StepNoise.Mod θ d (dirK h σ d κ s.1 s.2 ζ₁ : E) n₁' ζ₁'
                          swap; · have := bad _ _ _ g2; linarith
                          by_cases g3 : StepNoise.Mod θ d (s₁.2 : E) n₂ ζ₂
                          swap; · have := bad _ _ _ g3; linarith
                          obtain ⟨e₁, a1, a2, a3⟩ := H₁' ζ₁' (by linarith) (by linarith) g1
                          obtain ⟨e₂, b1, b2, -⟩ := H₂' ζ₂' (by linarith) (by linarith) g3
                          rw [hs₁] at a1 a3
                          have R0 : (obs s).1 = r ^ 2 := by rw [hr]; rfl
                          have R1 : √(obs s).1 = r := by
                            rw [R0]; exact sqrt_sq (by rw [hr]; positivity)
                          have := two_steps (R := (obs s).1) (Q := (obs s).2) (R₁ := (obs s₁).1)
                            (Q₁ := (obs s₁).2) h0
                            (by rw [R0]; exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
                            (obs_le s) (norm_nonneg _) (norm_nonneg _) (norm_mid_sq h s) a2 a1
                            (sq_nonneg _) (a3 g2) (norm_mid_sq h s₁) b2
                          rw [← b1, R1] at this
                          have e : √(obs (step h σ d κ ν s₁ (ζ₂, ζ₂'))).1 =
                            ‖(step h σ d κ ν s₁ (ζ₂, ζ₂')).1‖ := sqrt_sq (norm_nonneg _)
                          rw [e] at this
                          have : exp (t * ‖(step h σ d κ ν s₁ (ζ₂, ζ₂')).1‖) ≤ A := by
                            rw [hA]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left this ht)
                          linarith
                      _ ≤ _ := (int_J P.hd P.hD P.h16 (unit_dir _) hn₂' _ c0).trans_eq (by ring)
                _ ≤ _ := (int_J P.hd P.hD P.h16 (unit_dir _) hn₂ _ c0).trans_eq (by ring)
          _ ≤ _ := (int_J P.hd P.hD P.h16 (unit_dir _) hn₁' _ c0).trans_eq (by ring)
    _ ≤ _ := int_J P.hd P.hD P.h16 (unit_dir _) hn₁ _ c0

/-- A drift outside the radius `rs` bounds the exponential moment of every stationary law. -/
theorem moment (h0 : 0 < h) {rs : ℝ} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {d κ ν θ t q : ℝ} (ht : 0 ≤ t) (hq1 : q < 1)
    (H : ∀ s : E × Dir E, rs ≤ ‖s.1‖ → PP h σ d κ ν (PP h σ d κ ν fun s => ENNReal.ofReal (exp (t * ‖s.1‖))) s ≤
      ENNReal.ofReal ((exp (-(t * h / 10)) + 24 * exp 4 * exp (2 * t * h - θ * d)) * exp (t * ‖s.1‖)))
    (hq : exp (-(t * h / 10)) + 24 * exp 4 * exp (2 * t * h - θ * d) ≤ q)
    (μ : Measure (E × Dir E)) (_ : IsProbabilityMeasure μ) (hμ : Stationary h σ d κ ν μ) :
    ∫⁻ s, ENNReal.ofReal (exp (t * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal (exp (t * (rs + 2 * h)) / (1 - q)) := by
  have q0 : 0 ≤ q := le_trans (by positivity) hq
  have mG : Measurable fun s : E × Dir E => ENNReal.ofReal (exp (t * ‖s.1‖)) := by fun_prop
  have := drift_stationary (μ := μ) mG (fun s => ENNReal.ofReal_ne_top) (q := ENNReal.ofReal q)
    (b := ENNReal.ofReal (exp (t * (rs + 2 * h)))) (by rwa [ENNReal.ofReal_lt_one])
    ENNReal.ofReal_ne_top (by
      intro N
      have mN : Measurable fun s : E × Dir E => min (ENNReal.ofReal (exp (t * ‖s.1‖))) (N : ℝ≥0∞) :=
        mG.min measurable_const
      rw [Stationary.eq_PP hμ mN, Stationary.eq_PP hμ (measurable_PP mN)]
      refine lintegral_mono fun s => le_min ?_ ?_
      · refine (PP_mono (PP_mono fun s => min_le_left _ _) s).trans ?_
        rcases le_or_gt rs ‖s.1‖ with hs | hs
        · refine (H s hs).trans (le_add_right ?_)
          rw [← ENNReal.ofReal_mul q0]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hq (exp_pos _).le)
        · refine le_add_left (PP_le fun ω => PP_le fun ω' => ENNReal.ofReal_le_ofReal
            (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ht)))
          have a := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s ω).1
          have b := (step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0
            (step h σ d κ ν s ω) ω').1
          linarith
      · exact PP_le fun ω => PP_le fun ω' => min_le_right _ _)
  refine this.trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_sub _ q0, ENNReal.ofReal_one]

/-- **`lem:apx-drift`** with one radius `rs` for all `T = lim ν² D` and all `θ`, for both claims. -/
theorem drift (h0 : 0 < h) (hσ : 0 < σ) : ∃ rs, 0 ≤ rs ∧ ∀ (T θ : ℝ) (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → 0 < θ → (T + 1) * θ ≤ 1 / 20 → ∀ t : ℝ, 0 ≤ t →
      (∀ s : E × Dir E, rs ≤ ‖s.1‖ → PP h σ d κ ν (PP h σ d κ ν fun s => ENNReal.ofReal (exp (t * ‖s.1‖))) s ≤
        ENNReal.ofReal ((exp (-(t * h / 10)) + 24 * exp 4 * exp (2 * t * h - θ * d)) * exp (t * ‖s.1‖))) ∧
      ∀ q : ℝ, q < 1 → exp (-(t * h / 10)) + 24 * exp 4 * exp (2 * t * h - θ * d) ≤ q →
        ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
          ∫⁻ s, ENNReal.ofReal (exp (t * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal (exp (t * (rs + 2 * h)) / (1 - q)) := by
  obtain ⟨rs, r0, H⟩ := two_step h0 hσ
  refine ⟨rs, r0, fun T θ E _ _ _ _ _ d κ ν P θ0 hθ t ht => ?_⟩
  have H' := H T θ E d κ ν P θ0 hθ t ht
  exact ⟨H', fun q hq1 hq μ hμ hs => moment (θ := θ) h0 ht hq1 H' hq μ hμ hs⟩

end RTS.RevSDrift
