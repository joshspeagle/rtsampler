import RTS.Concentration.FixedStep.StationaryExponentialMoments
import RTS.Concentration.LimitMap.AdaptedDistance

/-!
# Concentration of `(|x|²/D, x·u/√D)` with the rate `D^{-1/2}` (paper: `thm:concentration`)
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.Concentration

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift AdaptedDistance LimitMap

variable {h σ T : ℝ}

section one
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {d κ ν : ℝ}

theorem Stationary.eq_PP {μ : Measure (E × Dir E)} [SFinite μ] (hμ : Stationary h σ d κ ν μ)
    {f : E × Dir E → ℝ≥0∞} (hf : Measurable f) : ∫⁻ s, f s ∂μ = ∫⁻ s, PP h σ d κ ν f s ∂μ :=
  StepMoments.Stationary.lintegral hμ hf

/-- The constant of the `p`-th moment of the noise. -/
noncomputable def KN (p : ℕ) : ℝ := 3 ^ p * (2 * (5 ^ p * (p ! + (2 * p)!) * (6 * exp 4)) + 2 ^ p)

theorem KN_nonneg (p : ℕ) : 0 ≤ KN p := by unfold KN; positivity

theorem pow3 {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (p : ℕ) :
    (x + y + z) ^ p ≤ 3 ^ p * (x ^ p + y ^ p + z ^ p) := by
  have a := pow_nonneg hx p; have b := pow_nonneg hy p; have c := pow_nonneg hz p
  have k : ∀ w, 0 ≤ w → x ≤ w → y ≤ w → z ≤ w → (x + y + z) ^ p ≤ 3 ^ p * w ^ p := by
    intro w hw h1 h2 h3
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) p
  have t : (0 : ℝ) < 3 ^ p := by positivity
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  all_goals first
    | exact (k x hx le_rfl (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) t.le)
    | exact (k y hy (by linarith) le_rfl (by linarith)).trans (mul_le_mul_of_nonneg_left (by linarith) t.le)
    | exact (k z hz (by linarith) (by linarith) le_rfl).trans (mul_le_mul_of_nonneg_left (by linarith) t.le)

set_option maxHeartbeats 1000000 in
/-- The `p`-th moment of the distance between a step and the limit map, from a bounded state. -/
theorem one_step_moment (P : Par E h σ T d κ ν) {M C : ℝ} (hM : 0 ≤ M) (hC0 : 0 ≤ C)
    (hC : Close h σ T M C) (p : ℕ) (s : E × Dir E) (hs : ‖s.1‖ ≤ M) :
    PP h σ d κ ν (fun s' => ENNReal.ofReal (dist (obs s') (Fl h σ T (obs s)) ^ p)) s ≤
      ENNReal.ofReal (((C + 2 * ((M + h) ^ 2 + (M + h))) * (T + 1) *
        (1 / d + |ν ^ 2 * d ^ 2 - T|)) ^ p * KN p) := by
  have d4 := P.d4
  have hE : 2 ≤ Module.finrank ℝ E := le_trans (by norm_num) P.h16
  have h0 := P.h0; have hT := P.hT
  obtain ⟨n, hn, H⟩ := step_err P.h0 P.hσ (by linarith) (by linarith [P.k1.1]) P.k1.2 P.hT P.hν P.hνT
    hM hC0 hC hE s hs
  obtain ⟨a, ha⟩ : ∃ a, a = (C + 2 * ((M + h) ^ 2 + (M + h))) * (T + 1) *
      (1 / d + |ν ^ 2 * d ^ 2 - T|) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  simp only [← ha] at H ⊢
  obtain ⟨c, hc⟩ : ∃ c, c = a ^ p * 3 ^ p * (5 ^ p * (p ! + (2 * p)!)) := ⟨_, rfl⟩
  have c0 : 0 ≤ c := by rw [hc]; positivity
  have J0 : ∀ u n ζ : E, 0 ≤ c * J3 d u n ζ := fun u n ζ => by unfold J3; positivity
  have b0 : 0 ≤ a ^ p * 3 ^ p * 2 ^ p := by positivity
  have fin : ENNReal.ofReal (a ^ p * KN p) = ENNReal.ofReal (a ^ p * 3 ^ p * 2 ^ p) +
      ENNReal.ofReal (c * (6 * exp 4)) + ENNReal.ofReal (c * (6 * exp 4)) := by
    have : 0 ≤ c * (6 * exp 4) := by positivity
    rw [← ENNReal.ofReal_add b0 this, ← ENNReal.ofReal_add (by positivity) this]
    congr 1; rw [hc, KN]; ring
  rw [fin, PP]
  calc _ ≤ ∫⁻ ζ, (ENNReal.ofReal (a ^ p * 3 ^ p * 2 ^ p) + ENNReal.ofReal (c * (6 * exp 4)) +
        ENNReal.ofReal (c * J3 d (s.2 : E) n ζ)) ∂stdGaussian E := by
        refine lintegral_mono fun ζ => ?_
        obtain ⟨n', hn', H'⟩ := H ζ
        calc _ ≤ ∫⁻ ζ', (ENNReal.ofReal (a ^ p * 3 ^ p * 2 ^ p) +
              ENNReal.ofReal (c * J3 d (s.2 : E) n ζ) +
                ENNReal.ofReal (c * J3 d (dirK h σ d κ s.1 s.2 ζ : E) n' ζ')) ∂stdGaussian E := by
              refine lintegral_mono fun ζ' => ?_
              rw [← ENNReal.ofReal_add b0 (J0 _ _ _),
                ← ENNReal.ofReal_add (add_nonneg b0 (J0 _ _ _)) (J0 _ _ _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have k1 := WW1_pow d (s.2 : E) n ζ p
              have k2 := WW1_pow d (dirK h σ d κ s.1 s.2 ζ : E) n' ζ' p
              calc _ ≤ (a * (WW1 d (s.2 : E) n ζ + WW1 d (dirK h σ d κ s.1 s.2 ζ : E) n' ζ' + 2)) ^ p :=
                    pow_le_pow_left₀ dist_nonneg (H' ζ') p
                _ ≤ a ^ p * (3 ^ p * (WW1 d (s.2 : E) n ζ ^ p +
                      WW1 d (dirK h σ d κ s.1 s.2 ζ : E) n' ζ' ^ p + 2 ^ p)) := by
                    rw [mul_pow]
                    exact mul_le_mul_of_nonneg_left
                      (pow3 (WW1_nonneg _ _ _ _) (WW1_nonneg _ _ _ _) (by norm_num) p) (by positivity)
                _ ≤ a ^ p * (3 ^ p * (5 ^ p * (p ! + (2 * p)!) * J3 d (s.2 : E) n ζ +
                      5 ^ p * (p ! + (2 * p)!) * J3 d (dirK h σ d κ s.1 s.2 ζ : E) n' ζ' + 2 ^ p)) := by
                    gcongr
                _ = _ := by rw [hc]; ring
          _ ≤ _ := (int_J P.hd P.hD P.h16 (unit_dir _) hn' _ c0).trans_eq (by ring)
    _ ≤ _ := int_J P.hd P.hD P.h16 (unit_dir _) hn _ c0

theorem PP_le {f : E × Dir E → ℝ≥0∞} {c : ℝ≥0∞} {s : E × Dir E}
    (hf : ∀ ω, f (step h σ d κ ν s ω) ≤ c) : PP h σ d κ ν f s ≤ c := by
  calc _ ≤ ∫⁻ _, ∫⁻ _, c ∂stdGaussian E ∂stdGaussian E :=
        lintegral_mono fun _ => lintegral_mono fun _ => hf _
    _ = c := by simp

end one

/-- `thm:concentration`(iii), with an explicit condition on `t` and the dimension. -/
theorem exp_moment (h0 : 0 < h) (hσ : 0 < σ) (θ : ℝ) : ∃ rs, 0 ≤ rs ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → 0 < θ →
    (T + 1) * θ ≤ 1 / 20 → ∀ t q : ℝ, 0 ≤ t → q < 1 →
      exp (-(t * h / 10)) + 24 * exp 4 * exp (2 * t * h - θ * d) ≤ q →
      ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
      ∫⁻ s, ENNReal.ofReal (exp (t * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal (exp (t * rs) / (1 - q)) := by
  obtain ⟨rs, r0, H⟩ := two_step_drift (T := T) h0 hσ θ
  refine ⟨rs + 2 * h, by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν P θ0 hθ t q ht hq1 hq μ _ hμ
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
        · refine (H E d κ ν P θ0 hθ t ht s hs).trans (le_add_right ?_)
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

end RTS.Concentration
