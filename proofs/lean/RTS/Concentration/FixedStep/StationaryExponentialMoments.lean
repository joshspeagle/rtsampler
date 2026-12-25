import RTS.Concentration.FixedStep.NoisyStepMoments

/-!
# Exponential moments of `|x|/√D` under a stationary law (paper: `lem:apx-drift`)
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.StepDrift

open Sampler LyapunovStep NoisyStep StepNoise StepMoments NoisyDrift

section abstract
variable {α : Type*} [MeasurableSpace α]

/-- A stationary law integrates a Lyapunov function, by truncation. -/
theorem drift_stationary {μ : Measure α} [IsProbabilityMeasure μ] {G : α → ℝ≥0∞} (hG : Measurable G)
    (hfin : ∀ s, G s ≠ ∞) {q b : ℝ≥0∞} (hq : q < 1) (hb : b ≠ ∞)
    (h : ∀ N : ℕ, ∫⁻ s, min (G s) N ∂μ ≤ ∫⁻ s, min (q * G s + b) N ∂μ) :
    ∫⁻ s, G s ∂μ ≤ b / (1 - q) := by
  have key : ∀ N : ℕ, ∫⁻ s in {s | G s ≤ N}, G s ∂μ ≤ b / (1 - q) := by
    intro N
    have mA : MeasurableSet {s | G s ≤ N} := measurableSet_le hG measurable_const
    have h := h N
    rw [← lintegral_add_compl _ mA, ← lintegral_add_compl (fun s => min (q * G s + b) N) mA] at h
    have e1 : ∫⁻ s in {s | G s ≤ N}, min (G s) N ∂μ = ∫⁻ s in {s | G s ≤ N}, G s ∂μ :=
      setLIntegral_congr_fun mA fun s hs => min_eq_left hs
    have e2 : ∫⁻ s in {s | G s ≤ N}ᶜ, min (G s) N ∂μ = N * μ {s | G s ≤ N}ᶜ := by
      rw [← setLIntegral_const]
      exact setLIntegral_congr_fun mA.compl fun s hs => min_eq_right (not_le.mp hs).le
    have e3 : ∫⁻ s in {s | G s ≤ N}ᶜ, min (q * G s + b) N ∂μ ≤ N * μ {s | G s ≤ N}ᶜ := by
      rw [← setLIntegral_const]; exact lintegral_mono fun s => min_le_right _ _
    have e4 : ∫⁻ s in {s | G s ≤ N}, min (q * G s + b) N ∂μ ≤
        q * ∫⁻ s in {s | G s ≤ N}, G s ∂μ + b := by
      calc _ ≤ ∫⁻ s in {s | G s ≤ N}, (q * G s + b) ∂μ := lintegral_mono fun s => min_le_left _ _
        _ = q * ∫⁻ s in {s | G s ≤ N}, G s ∂μ + b * μ {s | G s ≤ N} := by
            rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hG, setLIntegral_const]
        _ ≤ _ := by gcongr; exact mul_le_of_le_one_right' prob_le_one
    have Nf : N * μ {s | G s ≤ N}ᶜ ≠ ∞ := ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)
    rw [e1, e2] at h
    have h2 := ENNReal.le_of_add_le_add_right Nf (h.trans (add_le_add e4 e3))
    have If : ∫⁻ s in {s | G s ≤ N}, G s ∂μ ≠ ∞ := by
      refine ne_top_of_le_ne_top (b := N * μ {s | G s ≤ N})
        (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) ?_
      rw [← setLIntegral_const]; exact setLIntegral_mono measurable_const fun s hs => hs
    generalize ∫⁻ s in {s | G s ≤ N}, G s ∂μ = I at *
    rw [ENNReal.le_div_iff_mul_le (.inl (tsub_pos_of_lt hq).ne') (.inl (by simp)),
      ENNReal.mul_sub (fun _ _ => If), mul_one, tsub_le_iff_left, mul_comm I q]
    exact h2
  have mono : Monotone fun N : ℕ => {s | G s ≤ N} := fun a b hab s hs =>
    le_trans (show G s ≤ a from hs) (by exact_mod_cast hab)
  have un : ⋃ N : ℕ, {s | G s ≤ N} = Set.univ := by
    refine Set.eq_univ_of_forall fun s => ?_
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (hfin s)
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  rw [← setLIntegral_univ, ← un, setLIntegral_iUnion_of_directed _ mono.directed_le]
  exact iSup_le key

end abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {h σ T d κ ν θ : ℝ}

/-- The hypotheses on one member of the family. -/
structure Par (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h σ T d κ ν : ℝ) : Prop where
  h0 : 0 < h
  hσ : 0 < σ
  hT : 0 ≤ T
  hd : 0 ≤ d
  hD : d ^ 2 = Module.finrank ℝ E
  h16 : 16 ≤ Module.finrank ℝ E
  hκ : κ = d ^ 2 / (d ^ 2 - 1)
  hν : 0 ≤ ν
  hνT : |ν ^ 2 * d ^ 2 - T| ≤ 1

theorem Par.d4 (P : Par E h σ T d κ ν) : 4 ≤ d := by
  refine le_of_sq_le_sq ?_ P.hd
  rw [P.hD]; have := P.h16; norm_num; exact_mod_cast this

theorem Par.k1 (P : Par E h σ T d κ ν) : 1 ≤ κ ∧ |κ - 1| ≤ 2 / d := by
  have := P.d4
  have p : 0 < d ^ 2 - 1 := by nlinarith
  have e : κ - 1 = 1 / (d ^ 2 - 1) := by rw [P.hκ]; field_simp; ring
  have e0 : 0 ≤ κ - 1 := by rw [e]; positivity
  refine ⟨by linarith, ?_⟩
  rw [abs_of_nonneg e0, e, div_le_div_iff₀ p (by linarith)]
  nlinarith

/-- One step of the chain applied to a function. -/
noncomputable def PP (h σ d κ ν : ℝ) (f : E × Dir E → ℝ≥0∞) (s : E × Dir E) : ℝ≥0∞ :=
  ∫⁻ ζ, ∫⁻ ζ', f (step h σ d κ ν s (ζ, ζ')) ∂stdGaussian E ∂stdGaussian E

theorem PP_mono {f g : E × Dir E → ℝ≥0∞} (hfg : f ≤ g) : PP h σ d κ ν f ≤ PP h σ d κ ν g :=
  fun _ => lintegral_mono fun _ => lintegral_mono fun _ => hfg _

theorem PP_const (c : ℝ≥0∞) : PP h σ d κ ν (fun _ : E × Dir E => c) = fun _ => c := by
  funext s; simp [PP]

theorem measurable_PP {f : E × Dir E → ℝ≥0∞} (hf : Measurable f) :
    Measurable (PP h σ d κ ν f) := by
  have m : Measurable fun p : ((E × Dir E) × E) × E => f (step h σ d κ ν p.1.1 (p.1.2, p.2)) :=
    (hf.comp measurable_step).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (m.lintegral_prod_right').lintegral_prod_right'

theorem int_J {d : ℝ} (hd : 0 ≤ d) (hD : d ^ 2 = Module.finrank ℝ E)
    (h16 : 16 ≤ Module.finrank ℝ E) {u n : E} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (a : ℝ≥0∞) {c : ℝ}
    (hc : 0 ≤ c) : ∫⁻ ζ, (a + ENNReal.ofReal (c * J3 d u n ζ)) ∂stdGaussian E ≤
      a + ENNReal.ofReal (c * (6 * exp 4)) := by
  rw [lintegral_add_left measurable_const]
  simp only [ENNReal.ofReal_mul hc, lintegral_const, measure_univ, mul_one]
  rw [lintegral_const_mul _ (measurable_J3 _ _ _).ennreal_ofReal]
  gcongr
  exact (lintegral_J3 hd hD h16 hu hn).trans_eq (by rw [ENNReal.ofReal_mul (by norm_num)])

set_option maxHeartbeats 1000000 in
/-- The constant `24 e⁴ e^{-θd}` bounds the probability that some noise is not moderate. -/
theorem two_step_drift (h0 : 0 < h) (hσ : 0 < σ) (θ : ℝ) : ∃ rs, 0 ≤ rs ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → 0 < θ →
    (T + 1) * θ ≤ 1 / 20 → ∀ t : ℝ, 0 ≤ t → ∀ s : E × Dir E, rs ≤ ‖s.1‖ →
      PP h σ d κ ν (PP h σ d κ ν fun s => ENNReal.ofReal (exp (t * ‖s.1‖))) s ≤
        ENNReal.ofReal ((exp (-(t * h / 10)) + 24 * exp 4 * exp (2 * t * h - θ * d)) *
          exp (t * ‖s.1‖)) := by
  obtain ⟨ρW, r0, K⟩ := kick_far h0 hσ
  refine ⟨ρW + 22 * h, by positivity, ?_⟩
  intro E _ _ _ _ _ d κ ν P θ0 hθ t ht s hs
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

end RTS.StepDrift
