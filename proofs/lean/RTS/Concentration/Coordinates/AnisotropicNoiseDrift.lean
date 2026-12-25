import RTS.Concentration.Coordinates.AnisotropicNoiseMoments
import RTS.Concentration.Coordinates.KrylovBogoliubov
import RTS.Concentration.Coordinates.ObservableConcentration
import RTS.Concentration.FixedStep.ConcentrationStatement

/-!
# One step with kick noise `σ K ζ` (paper: `ass:C`(iii), `lem:apx-drift`)

`stepK` is the step of the chain with noise `K ζ` in place of `ζ`. The pointwise bounds of `StepNoise` hold for every value of
the noise, so only the exponential moments change, and those are bounded in `CoordNoise`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

set_option linter.unusedSectionVars false

namespace RTS.CoordDrift

open Sampler LyapunovStep PlanarStep NoisyStep StepNoise StepMoments StepDrift NoisyDrift AdaptedDistance LimitMap CoordNoise
  CoordPath CoordExist

/-- The distance to the limit map, with the deterministic part `|ν²D - T|` of the error separated from the noise. -/
theorem step_err {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {h σ T d κ ν M C : ℝ} (h0 : 0 < h) (hσ : 0 < σ)
    (hd : 1 ≤ d) (hκ : 0 < κ) (hκ' : |κ - 1| ≤ 2 / d) (hT : 0 ≤ T) (hν : 0 ≤ ν) (hνT : |ν ^ 2 * d ^ 2 - T| ≤ 1) (hM : 0 ≤ M)
    (hC0 : 0 ≤ C) (hC : Close h σ T M C) (hE : 2 ≤ Module.finrank ℝ E) (s : E × Dir E) (hs : ‖s.1‖ ≤ M) :
    ∃ n : E, ‖n‖ = 1 ∧ ∀ ζ : E, ∃ n' : E, ‖n'‖ = 1 ∧ ∀ ζ' : E,
      dist (obs (step h σ d κ ν s (ζ, ζ'))) (Fl h σ T (obs s)) ≤
        (C + 2 * ((M + h) ^ 2 + (M + h))) * ((T + 1) * (1 / d) *
          (WW1 d (s.2 : E) n ζ + WW1 d (dirK h σ d κ s.1 s.2 ζ : E) n' ζ' + 2) + |ν ^ 2 * d ^ 2 - T|) := by
  have d0 : 0 < d := by linarith
  obtain ⟨n, hn, hun, H⟩ := step_planar (ν := ν) h0 hσ d0 hκ hE s
  refine ⟨n, hn, fun ζ => ?_⟩
  obtain ⟨n', hn', hun', H'⟩ := H ζ
  refine ⟨n', hn', fun ζ' => ?_⟩
  obtain ⟨he, hz1, hee, q₁, q0, hq1, hz2⟩ := H' ζ'
  have hR : (obs s).1 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have R0 : 0 ≤ (obs s).1 := sq_nonneg _
  obtain ⟨z, hzd⟩ : ∃ z, z = obs (step h σ d κ ν s (ζ, ζ')) := ⟨_, rfl⟩
  rw [← hzd] at hz1 hq1 hz2 ⊢
  have hzm : z.2 ^ 2 ≤ z.1 := by rw [hzd]; exact obs_le _
  have t1 := tau_bound hd (s.2 : E) n ζ
  have t2 := tau_bound' hd hT hν hνT (dirK h σ d κ s.1 s.2 ζ : E) n' ζ'
  have w1 := WW1_nonneg d (s.2 : E) n ζ
  have w2 := WW1_nonneg d (dirK h σ d κ s.1 s.2 ζ : E) n' ζ'
  have hτ' : 0 ≤ ‖ν • ζ'‖ ^ 2 - ⟪ν • ζ', (dirK h σ d κ s.1 s.2 ζ : E)⟫ ^ 2 - ⟪ν • ζ', n'⟫ ^ 2 :=
    rest_nonneg (unit_dir _) hn' hun'
  generalize WW1 d (s.2 : E) n ζ = w at *
  generalize WW1 d (dirK h σ d κ s.1 s.2 ζ : E) n' ζ' = w' at *
  generalize ⟪mid h s.1 s.2, (dirK h σ d κ s.1 s.2 ζ : E)⟫ = e at *
  generalize ⟪ν • ζ', (dirK h σ d κ s.1 s.2 ζ : E)⟫ = a' at *
  generalize ⟪ν • ζ', n'⟫ = b' at *
  generalize ‖ν • ζ'‖ ^ 2 - a' ^ 2 - b' ^ 2 = τ' at *
  generalize ⟪ζ, (s.2 : E)⟫ / d = a at *
  generalize ⟪ζ, n⟫ / d = b at *
  generalize (‖ζ‖ ^ 2 - ⟪ζ, (s.2 : E)⟫ ^ 2 - ⟪ζ, n⟫ ^ 2) / d ^ 2 = τ at *
  obtain ⟨ε, hε⟩ : ∃ ε, ε = |ν ^ 2 * d ^ 2 - T| := ⟨_, rfl⟩
  rw [← hε] at t2 ⊢
  have ε0 : 0 ≤ ε := by rw [hε]; positivity
  obtain ⟨S, hS⟩ : ∃ S, S = |a| + |b| + |τ - 1| + |κ - 1| + |a'| + |b'| + |τ' - T| := ⟨_, rfl⟩
  have hS1 : S ≤ (T + 1) * (1 / d) * (w + w' + 2) + ε := by
    have : (T + 1) * (1 / d) * (w + w' + 2) + ε = w / d + (T + 1) * w' / d + 2 / d + ε +
        (T * (w / d) + T * (2 / d)) := by ring
    have : 0 ≤ T * (w / d) + T * (2 / d) := by positivity
    linarith
  have S0 : 0 ≤ S := by rw [hS]; positivity
  have G0 : 0 ≤ (M + h) ^ 2 + (M + h) := by positivity
  suffices dist z (Fl h σ T (obs s)) ≤ (C + 2 * ((M + h) ^ 2 + (M + h))) * S from
    this.trans (mul_le_mul_of_nonneg_left hS1 (by positivity))
  have dsum : dist z (Fl h σ T (obs s)) ≤ |z.1 - (Fl h σ T (obs s)).1| + |z.2 - (Fl h σ T (obs s)).2| := by
    rw [Prod.dist_eq, dist_eq, dist_eq]
    exact max_le (by linarith [abs_nonneg (z.2 - (Fl h σ T (obs s)).2)])
      (by linarith [abs_nonneg (z.1 - (Fl h σ T (obs s)).1)])
  refine dsum.trans ?_
  by_cases hgen : 0 < τ ∧ a' ≠ -1
  · have := hC (obs s).1 (obs s).2 a b τ κ a' b' τ' e q₁ z.1 z.2 (obs_le s) hR hτ' (hee hgen.1) he
      hz1 (hz2 hgen.2) hzm hq1
    rw [← hS] at this
    nlinarith [mul_nonneg G0 S0]
  · have S1 : 1 ≤ S := by
      have := abs_nonneg a; have := abs_nonneg b; have := abs_nonneg (τ - 1)
      have := abs_nonneg (κ - 1); have := abs_nonneg a'; have := abs_nonneg b'
      have := abs_nonneg (τ' - T)
      by_cases h1 : 0 < τ
      · have h2 : a' = -1 := by by_contra h2; exact hgen ⟨h1, h2⟩
        have : |a'| = 1 := by rw [h2]; norm_num
        linarith
      · have : 1 ≤ |τ - 1| := by rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
        linarith
    have bd : ∀ y : ℝ × ℝ, y.2 ^ 2 ≤ y.1 → y.1 ≤ (M + h) ^ 2 → |y.2| ≤ M + h := fun y h1 h2 =>
      abs_le_of_sq_le_sq (h1.trans h2) (by positivity)
    have r1 : z.1 ≤ (M + h) ^ 2 := by
      rw [hzd]
      exact pow_le_pow_left₀ (norm_nonneg _) ((step_radius h0 s (ζ, ζ')).1.trans (by linarith)) 2
    have f0 := Fl_mem (T := T) h0 hσ hT (obs_le s)
    have r2 : (Fl h σ T (obs s)).1 ≤ (M + h) ^ 2 := by
      have := Fl_radius (T := T) h0 hσ (obs_le s)
      refine (sqrt_le_left (by positivity)).mp (this.trans ?_)
      have : √(obs s).1 = ‖s.1‖ := sqrt_sq (norm_nonneg _)
      linarith
    have b1 := abs_le.mp (bd z hzm r1)
    have b2 := abs_le.mp (bd _ f0 r2)
    have z0 : 0 ≤ z.1 := (sq_nonneg _).trans hzm
    have f1 : 0 ≤ (Fl h σ T (obs s)).1 := (sq_nonneg _).trans f0
    have c1 : |z.1 - (Fl h σ T (obs s)).1| ≤ (M + h) ^ 2 := by rw [abs_le]; constructor <;> linarith
    have c2 : |z.2 - (Fl h σ T (obs s)).2| ≤ 2 * (M + h) := by rw [abs_le]; constructor <;> linarith
    have : (M + h) ^ 2 + 2 * (M + h) ≤ 2 * ((M + h) ^ 2 + (M + h)) * S := by nlinarith [sq_nonneg (M + h)]
    nlinarith [mul_nonneg hC0 S0]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {h σ T d κ ν c : ℝ} {K : E →L[ℝ] E}

/-- One step of the chain with kick noise `K ζ`. -/
noncomputable def stepK (h σ d κ ν : ℝ) (K : E →L[ℝ] E) (p : (E × Dir E) × (E × E)) : E × Dir E :=
  step h σ d κ ν p.1 (K p.2.1, p.2.2)

theorem measurable_stepK : Measurable (stepK h σ d κ ν K) := by
  have m : Measurable fun p : (E × Dir E) × (E × E) => (p.1, (K p.2.1, p.2.2)) :=
    measurable_fst.prodMk ((K.continuous.measurable.comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
  have c : ∀ f : (E × Dir E) × (E × E) → E × Dir E, Measurable f → Measurable fun p : (E × Dir E) × (E × E) =>
      f (p.1, (K p.2.1, p.2.2)) := fun f hf => hf.comp m
  exact c (fun p => step h σ d κ ν p.1 p.2) measurable_step

/-- For `K = 1` this is the chain of `thm:concentration`. -/
theorem stat_one (μ : Measure (E × Dir E)) :
    Stat (stepK h σ d κ ν (1 : E →L[ℝ] E)) (NL E) μ ↔ Stationary h σ d κ ν μ := Iff.rfl

theorem Op_stepK {f : E × Dir E → ℝ≥0∞} (hf : Measurable f) (s : E × Dir E) :
    Op (stepK h σ d κ ν K) (NL E) f s = ∫⁻ ζ, ∫⁻ ζ', f (step h σ d κ ν s (K ζ, ζ')) ∂stdGaussian E ∂stdGaussian E :=
  lintegral_prod (fun ω : E × E => f (stepK h σ d κ ν K (s, ω)))
    ((hf.comp measurable_stepK).comp measurable_prodMk_left).aemeasurable

theorem c_one (P : Par E h σ T d κ ν) (hK : Nrm K c) : 1 ≤ c := by
  obtain ⟨b, l, l0, ls, -⟩ := exists_diag hK
  have p : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast lt_of_lt_of_le (by norm_num) P.h16
  have : ∑ i, l i ≤ ∑ _i : Fin (Module.finrank ℝ E), c := Finset.sum_le_sum fun i _ => (l0 i).2
  rw [ls, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  nlinarith

theorem int_JK (P : Par E h σ T d κ ν) (hK : Nrm K c) (h4 : 4 * c ≤ d) {u n : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (a : ℝ≥0∞)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ ζ, (a + ENNReal.ofReal (x * J3 d u n (K ζ))) ∂stdGaussian E ≤ a + ENNReal.ofReal (x * BK c) := by
  have d0 : 0 < d := by linarith [P.d4]
  rw [lintegral_add_left measurable_const]
  simp only [ENNReal.ofReal_mul hx, lintegral_const, measure_univ, mul_one]
  have m : Measurable fun ζ : E => ENNReal.ofReal (J3 d u n (K ζ)) :=
    ((measurable_J3 _ _ _).comp K.continuous.measurable).ennreal_ofReal
  rw [lintegral_const_mul _ m]
  gcongr
  exact lintegral_J3K hK d0 P.hD h4 hu hn

theorem int_JI (P : Par E h σ T d κ ν) (hK : Nrm K c) {u n : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (a : ℝ≥0∞)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ ζ, (a + ENNReal.ofReal (x * J3 d u n ζ)) ∂stdGaussian E ≤ a + ENNReal.ofReal (x * BK c) := by
  refine (int_J P.hd P.hD P.h16 hu hn a hx).trans (add_le_add_right (ENNReal.ofReal_le_ofReal ?_) _)
  have := c_one P hK
  unfold BK
  gcongr; linarith

set_option maxHeartbeats 1000000 in
/-- The two-step drift with kick noise `K ζ`. -/
theorem two_step_drift (h0 : 0 < h) (hσ : 0 < σ) (θ c : ℝ) : ∃ rs, 0 ≤ rs ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E), Par E h σ T d κ ν → Nrm K c → 4 * c ≤ d → 0 < θ →
    (T + 1) * θ ≤ 1 / 20 → ∀ t : ℝ, 0 ≤ t → ∀ s : E × Dir E, rs ≤ ‖s.1‖ →
      (Op (stepK h σ d κ ν K) (NL E))^[2] (fun s => ENNReal.ofReal (exp (t * ‖s.1‖))) s ≤
        ENNReal.ofReal ((exp (-(t * h / 10)) + 4 * BK c * exp (2 * t * h - θ * d)) * exp (t * ‖s.1‖)) := by
  obtain ⟨ρW, r0, Kf⟩ := kick_far h0 hσ
  refine ⟨ρW + 22 * h, by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν K P hK h4 θ0 hθ t ht s hs
  have d4 := P.d4
  have hE : 2 ≤ Module.finrank ℝ E := le_trans (by norm_num) P.h16
  have mG : Measurable fun s : E × Dir E => ENNReal.ofReal (exp (t * ‖s.1‖)) := by fun_prop
  have G := fun s : E × Dir E => step_good (T := T) h0 hσ Kf (by linarith : 1 ≤ d) P.k1.1 P.hT P.hν
    P.hνT θ0 hθ hE s
  obtain ⟨r, hr⟩ : ∃ r, r = ‖s.1‖ := ⟨_, rfl⟩
  rw [← hr] at hs ⊢
  obtain ⟨A, hA⟩ : ∃ A, A = exp (t * (r - h / 10)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = exp (t * (r + 2 * h)) := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = B * exp (-(θ * d)) := ⟨_, rfl⟩
  have A0 : 0 < A := by rw [hA]; positivity
  have B0 : 0 < B := by rw [hB]; positivity
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have J0 : ∀ u n ζ : E, 0 ≤ x * J3 d u n ζ := fun u n ζ => by unfold J3; positivity
  have b0 := BK_pos c
  obtain ⟨n₁, hn₁, H₁⟩ := G s
  have fin : ENNReal.ofReal ((exp (-(t * h / 10)) + 4 * BK c * exp (2 * t * h - θ * d)) *
      exp (t * r)) = ENNReal.ofReal A + ENNReal.ofReal (x * BK c) +
        ENNReal.ofReal (x * BK c) + ENNReal.ofReal (x * BK c) + ENNReal.ofReal (x * BK c) := by
    have : 0 ≤ x * BK c := by positivity
    rw [← ENNReal.ofReal_add A0.le this, ← ENNReal.ofReal_add (by positivity) this,
      ← ENNReal.ofReal_add (by positivity) this, ← ENNReal.ofReal_add (by positivity) this]
    congr 1
    have e1 : A = exp (-(t * h / 10)) * exp (t * r) := by rw [hA, ← exp_add]; congr 1; ring
    have e2 : x = exp (2 * t * h - θ * d) * exp (t * r) := by
      rw [hx, hB, ← exp_add, ← exp_add]; congr 1; ring
    rw [e1, e2]; ring
  rw [fin, Function.iterate_succ_apply', Function.iterate_one, Op_stepK (measurable_Op measurable_stepK mG)]
  calc _ ≤ ∫⁻ ζ, (ENNReal.ofReal A + ENNReal.ofReal (x * BK c) +
          ENNReal.ofReal (x * BK c) + ENNReal.ofReal (x * BK c) +
            ENNReal.ofReal (x * J3 d (s.2 : E) n₁ (K ζ))) ∂stdGaussian E := by
        refine lintegral_mono fun ζ₁ => ?_
        obtain ⟨n₁', hn₁', H₁'⟩ := H₁ (K ζ₁)
        calc _ ≤ ∫⁻ ζ', (ENNReal.ofReal A + ENNReal.ofReal (x * BK c) +
              ENNReal.ofReal (x * BK c) + ENNReal.ofReal (x * J3 d (s.2 : E) n₁ (K ζ₁)) +
                ENNReal.ofReal (x * J3 d (dirK h σ d κ s.1 s.2 (K ζ₁) : E) n₁' ζ')) ∂stdGaussian E := by
              refine lintegral_mono fun ζ₁' => ?_
              obtain ⟨n₂, hn₂, H₂⟩ := G (step h σ d κ ν s (K ζ₁, ζ₁'))
              generalize hs₁ : step h σ d κ ν s (K ζ₁, ζ₁') = s₁ at *
              rw [Op_stepK mG]
              calc _ ≤ ∫⁻ ζ, (ENNReal.ofReal A + ENNReal.ofReal (x * BK c) +
                    ENNReal.ofReal (x * J3 d (s.2 : E) n₁ (K ζ₁)) +
                    ENNReal.ofReal (x * J3 d (dirK h σ d κ s.1 s.2 (K ζ₁) : E) n₁' ζ₁') +
                      ENNReal.ofReal (x * J3 d (s₁.2 : E) n₂ (K ζ))) ∂stdGaussian E := by
                    refine lintegral_mono fun ζ₂ => ?_
                    obtain ⟨n₂', hn₂', H₂'⟩ := H₂ (K ζ₂)
                    calc _ ≤ ∫⁻ ζ', (ENNReal.ofReal A + ENNReal.ofReal (x * J3 d (s.2 : E) n₁ (K ζ₁)) +
                          ENNReal.ofReal (x * J3 d (dirK h σ d κ s.1 s.2 (K ζ₁) : E) n₁' ζ₁') +
                          ENNReal.ofReal (x * J3 d (s₁.2 : E) n₂ (K ζ₂)) +
                          ENNReal.ofReal (x * J3 d (dirK h σ d κ s₁.1 s₁.2 (K ζ₂) : E) n₂' ζ'))
                            ∂stdGaussian E := by
                          refine lintegral_mono fun ζ₂' => ?_
                          rw [← ENNReal.ofReal_add A0.le (J0 _ _ _),
                            ← ENNReal.ofReal_add (add_nonneg A0.le (J0 _ _ _)) (J0 _ _ _),
                            ← ENNReal.ofReal_add (add_nonneg (add_nonneg A0.le (J0 _ _ _)) (J0 _ _ _))
                              (J0 _ _ _),
                            ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg A0.le
                              (J0 _ _ _)) (J0 _ _ _)) (J0 _ _ _)) (J0 _ _ _)]
                          refine ENNReal.ofReal_le_ofReal ?_
                          have k1 := J0 (s.2 : E) n₁ (K ζ₁)
                          have k2 := J0 (dirK h σ d κ s.1 s.2 (K ζ₁) : E) n₁' ζ₁'
                          have k3 := J0 (s₁.2 : E) n₂ (K ζ₂)
                          have k4 := J0 (dirK h σ d κ s₁.1 s₁.2 (K ζ₂) : E) n₂' ζ₂'
                          obtain ⟨w1, w2, w3⟩ := step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s
                            (K ζ₁, ζ₁')
                          obtain ⟨v1, v2, v3⟩ := step_radius (σ := σ) (d := d) (κ := κ) (ν := ν) h0 s₁
                            (K ζ₂, ζ₂')
                          rw [hs₁] at w1 w3
                          rw [← hr] at w1 w2
                          have big : exp (t * ‖(step h σ d κ ν s₁ (K ζ₂, ζ₂')).1‖) ≤ B := by
                            rw [hB]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht)
                          have bad : ∀ u n ζ : E, ¬ StepNoise.Mod θ d u n ζ → B ≤ x * J3 d u n ζ := by
                            intro u n ζ hh
                            rw [hx, mul_assoc]; exact le_mul_of_one_le_right B0.le (not_mod hh)
                          by_cases g1 : StepNoise.Mod θ d (s.2 : E) n₁ (K ζ₁)
                          swap; · have := bad _ _ _ g1; linarith
                          by_cases g2 : StepNoise.Mod θ d (dirK h σ d κ s.1 s.2 (K ζ₁) : E) n₁' ζ₁'
                          swap; · have := bad _ _ _ g2; linarith
                          by_cases g3 : StepNoise.Mod θ d (s₁.2 : E) n₂ (K ζ₂)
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
                          have e : √(obs (step h σ d κ ν s₁ (K ζ₂, ζ₂'))).1 =
                            ‖(step h σ d κ ν s₁ (K ζ₂, ζ₂')).1‖ := sqrt_sq (norm_nonneg _)
                          rw [e] at this
                          have : exp (t * ‖(step h σ d κ ν s₁ (K ζ₂, ζ₂')).1‖) ≤ A := by
                            rw [hA]; exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left this ht)
                          linarith
                      _ ≤ _ := (int_JI P hK (unit_dir _) hn₂' _ x0).trans_eq (by ring)
                _ ≤ _ := (int_JK P hK h4 (unit_dir _) hn₂ _ x0).trans_eq (by ring)
          _ ≤ _ := (int_JI P hK (unit_dir _) hn₁' _ x0).trans_eq (by ring)
    _ ≤ _ := int_JK P hK h4 (unit_dir _) hn₁ _ x0

/-- The constant of the `p`-th moment of the noise. -/
noncomputable def KN (c : ℝ) (p : ℕ) : ℝ := 3 ^ p * (2 * (5 ^ p * (p ! + (2 * p)!) * BK c) + 2 ^ p)

theorem KN_nonneg (c : ℝ) (p : ℕ) : 0 ≤ KN c p := by have := BK_pos c; unfold KN; positivity

set_option maxHeartbeats 1000000 in
/-- The `p`-th moment of the excess of the one-step error over its deterministic part, from a bounded state. -/
theorem one_step_moment (P : Par E h σ T d κ ν) (hK : Nrm K c) (h4 : 4 * c ≤ d) {M C : ℝ} (hM : 0 ≤ M) (hC0 : 0 ≤ C)
    (hC : Close h σ T M C) (p : ℕ) (s : E × Dir E) (hs : ‖s.1‖ ≤ M) :
    ∫⁻ ω, ENNReal.ofReal ((max (dist (obs (stepK h σ d κ ν K (s, ω))) (Fl h σ T (obs s)) -
      (C + 2 * ((M + h) ^ 2 + (M + h))) * |ν ^ 2 * d ^ 2 - T|) 0) ^ p) ∂NL E ≤
      ENNReal.ofReal (((C + 2 * ((M + h) ^ 2 + (M + h))) * (T + 1) * (1 / d)) ^ p * KN c p) := by
  have d4 := P.d4
  have hE : 2 ≤ Module.finrank ℝ E := le_trans (by norm_num) P.h16
  have h0 := P.h0; have hT := P.hT
  obtain ⟨n, hn, H⟩ := step_err P.h0 P.hσ (by linarith) (by linarith [P.k1.1]) P.k1.2 P.hT P.hν P.hνT
    hM hC0 hC hE s hs
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = C + 2 * ((M + h) ^ 2 + (M + h)) := ⟨_, rfl⟩
  have C20 : 0 ≤ C2 := by rw [hC2]; positivity
  obtain ⟨a, ha⟩ : ∃ a, a = C2 * (T + 1) * (1 / d) := ⟨_, rfl⟩
  have a0 : 0 ≤ a := by rw [ha]; positivity
  simp only [← hC2] at H ⊢
  rw [← ha]
  have b0 := BK_pos c
  obtain ⟨x, hx⟩ : ∃ x, x = a ^ p * 3 ^ p * (5 ^ p * (p ! + (2 * p)!)) := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have J0 : ∀ u n ζ : E, 0 ≤ x * J3 d u n ζ := fun u n ζ => by unfold J3; positivity
  have y0 : 0 ≤ a ^ p * 3 ^ p * 2 ^ p := by positivity
  have fin : ENNReal.ofReal (a ^ p * KN c p) = ENNReal.ofReal (a ^ p * 3 ^ p * 2 ^ p) +
      ENNReal.ofReal (x * BK c) + ENNReal.ofReal (x * BK c) := by
    have : 0 ≤ x * BK c := by positivity
    rw [← ENNReal.ofReal_add y0 this, ← ENNReal.ofReal_add (by positivity) this]
    congr 1; rw [hx, KN]; ring
  have m : Measurable fun ω : E × E => ENNReal.ofReal ((max (dist (obs (stepK h σ d κ ν K (s, ω))) (Fl h σ T (obs s)) -
      C2 * |ν ^ 2 * d ^ 2 - T|) 0) ^ p) :=
    (((((measurable_obs.comp (measurable_stepK.comp measurable_prodMk_left)).dist measurable_const).sub_const _).max
      measurable_const).pow_const p).ennreal_ofReal
  rw [fin, NL, lintegral_prod _ m.aemeasurable]
  calc _ ≤ ∫⁻ ζ, (ENNReal.ofReal (a ^ p * 3 ^ p * 2 ^ p) + ENNReal.ofReal (x * BK c) +
        ENNReal.ofReal (x * J3 d (s.2 : E) n (K ζ))) ∂stdGaussian E := by
        refine lintegral_mono fun ζ => ?_
        obtain ⟨n', hn', H'⟩ := H (K ζ)
        calc _ ≤ ∫⁻ ζ', (ENNReal.ofReal (a ^ p * 3 ^ p * 2 ^ p) +
              ENNReal.ofReal (x * J3 d (s.2 : E) n (K ζ)) +
                ENNReal.ofReal (x * J3 d (dirK h σ d κ s.1 s.2 (K ζ) : E) n' ζ')) ∂stdGaussian E := by
              refine lintegral_mono fun ζ' => ?_
              rw [← ENNReal.ofReal_add y0 (J0 _ _ _),
                ← ENNReal.ofReal_add (add_nonneg y0 (J0 _ _ _)) (J0 _ _ _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have k1 := WW1_pow d (s.2 : E) n (K ζ) p
              have k2 := WW1_pow d (dirK h σ d κ s.1 s.2 (K ζ) : E) n' ζ' p
              have w1 := WW1_nonneg d (s.2 : E) n (K ζ)
              have w2 := WW1_nonneg d (dirK h σ d κ s.1 s.2 (K ζ) : E) n' ζ'
              have e1 : max (dist (obs (stepK h σ d κ ν K (s, (ζ, ζ')))) (Fl h σ T (obs s)) - C2 * |ν ^ 2 * d ^ 2 - T|) 0 ≤
                  a * (WW1 d (s.2 : E) n (K ζ) + WW1 d (dirK h σ d κ s.1 s.2 (K ζ) : E) n' ζ' + 2) := by
                refine max_le ?_ (by positivity)
                have := H' ζ'
                rw [mul_add] at this
                rw [ha]
                change dist (obs (step h σ d κ ν s (K ζ, ζ'))) (Fl h σ T (obs s)) - _ ≤ _
                linarith
              calc _ ≤ (a * (WW1 d (s.2 : E) n (K ζ) + WW1 d (dirK h σ d κ s.1 s.2 (K ζ) : E) n' ζ' + 2)) ^ p :=
                    pow_le_pow_left₀ (le_max_right _ _) e1 p
                _ ≤ a ^ p * (3 ^ p * (WW1 d (s.2 : E) n (K ζ) ^ p +
                      WW1 d (dirK h σ d κ s.1 s.2 (K ζ) : E) n' ζ' ^ p + 2 ^ p)) := by
                    rw [mul_pow]
                    exact mul_le_mul_of_nonneg_left (Concentration.pow3 w1 w2 (by norm_num) p) (by positivity)
                _ ≤ a ^ p * (3 ^ p * (5 ^ p * (p ! + (2 * p)!) * J3 d (s.2 : E) n (K ζ) +
                      5 ^ p * (p ! + (2 * p)!) * J3 d (dirK h σ d κ s.1 s.2 (K ζ) : E) n' ζ' + 2 ^ p)) := by
                    gcongr
                _ = _ := by rw [hx]; ring
          _ ≤ _ := (int_JI P hK (unit_dir _) hn' _ x0).trans_eq (by ring)
    _ ≤ _ := int_JK P hK h4 (unit_dir _) hn _ x0

end RTS.CoordDrift
