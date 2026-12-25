import RTS.Concentration.FullRefreshes.CycleMapAttracts
import RTS.Concentration.Coordinates.AnisotropicConcentration
import RTS.Concentration.LimitMap.UniformDirectionCosine

/-!
# The noisy chain with full velocity refreshes (paper: `ass:C`(ii) with full refreshes, `ass:F`)

`cycK` starts a trajectory at the position `X` with a direction `u` uniform on the unit sphere, applies `K` steps of the noisy
drift-kick-drift integrator without friction refresh, and returns the new position. The number of steps is `k i` for a control
`i` with an arbitrary law on a finite set. `rate`: if the refreshed limit map halves distances to `(R, 0)` for all sequences of
controls, then `|X|²/D` concentrates at `R` under every stationary law, with moments of the error of order `D^{-p/2}`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

set_option linter.unusedSectionVars false

namespace RTS.CoordCycle

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift AdaptedDistance LimitMap CoordNoise CoordPath CoordDrift
  CoordCycleMap

section general

variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N]

theorem state_meas (hΦ : Measurable Φ) (s : S) (m : ℕ) : Measurable fun ω : ℕ → Ω => (run Φ s ω m, ω m) :=
  ((measurable_run hΦ m).comp measurable_prodMk_left).prodMk (measurable_pi_apply m)

/-- From a fixed state, the state at time `m` and the next noise are independent. -/
theorem state_law (hΦ : Measurable Φ) (s : S) (m : ℕ) :
    (seqL N).map (fun ω => (run Φ s ω m, ω m)) = ((law Φ N)^[m] (dirac s)).prod N := by
  have m1 : Measurable fun p : S × (ℕ → Ω) => (run Φ p.1 p.2 m, p.2 m) :=
    (measurable_run hΦ m).prodMk ((measurable_pi_apply m).comp measurable_snd)
  rw [← run_law hΦ m, Measure.dirac_prod, Measure.map_map m1 measurable_prodMk_left]
  rfl

theorem Op_run (hΦ : Measurable Φ) {f : S → ℝ≥0∞} (hf : Measurable f) (s : S) (m : ℕ) :
    ∫⁻ ω, f (run Φ s ω m) ∂seqL N = (Op Φ N)^[m] f s := by
  have := prob_iter (N := N) (μ := dirac s) hΦ m
  have h : ∫⁻ ω, f (run Φ s ω m) ∂seqL N = ∫⁻ q, f q.1 ∂((law Φ N)^[m] (dirac s)).prod N := by
    rw [← state_law hΦ s m, lintegral_map (f := fun q : S × Ω => f q.1) (hf.comp measurable_fst) (state_meas hΦ s m)]
  rw [h, lintegral_prod (fun q : S × Ω => f q.1) (hf.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]
  rw [lint_iter hΦ hf, lintegral_dirac' _ (CoordExist.measurable_Op_iter hΦ hf m)]

/-- A measurable property of the state and the next noise that holds almost surely at every state holds along the run. -/
theorem ae_run (hΦ : Measurable Φ) {G : Set (S × Ω)} (mG : MeasurableSet G) (h : ∀ s, ∀ᵐ w ∂N, (s, w) ∈ G) (s : S) (m : ℕ) :
    ∀ᵐ ω ∂seqL N, (run Φ s ω m, ω m) ∈ G := by
  have := prob_iter (N := N) (μ := dirac s) hΦ m
  have h1 : ∀ᵐ q ∂((law Φ N)^[m] (dirac s)).prod N, q ∈ G := (Measure.ae_prod_mem_iff_ae_ae_mem mG).mpr (.of_forall h)
  rw [← state_law hΦ s m, ae_map_iff (p := fun q => q ∈ G) (state_meas hΦ s m).aemeasurable mG] at h1
  exact h1

theorem cont_run [TopologicalSpace S] (hΦ : Measurable Φ) {G : Set (S × Ω)} (mG : MeasurableSet G)
    (h : ∀ s, ∀ᵐ w ∂N, (s, w) ∈ G) (hG : ∀ p ∈ G, ContinuousAt (fun s => Φ (s, p.2)) p.1) (s : S) (m : ℕ) :
    ∀ᵐ ω ∂seqL N, ContinuousAt (fun s => run Φ s ω m) s := by
  induction m with
  | zero => exact .of_forall fun ω => continuousAt_id
  | succ m ih =>
    filter_upwards [ih, ae_run hΦ mG h s m] with ω a b
    exact ContinuousAt.comp (g := fun s' => Φ (s', ω m)) (hG _ b) a

end general

theorem add_pow_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : ℕ) : (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have m0 : 0 ≤ max a b := le_max_of_le_left ha
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := pow_le_pow_left₀ (by positivity) (by linarith [le_max_left a b, le_max_right a b]) p
    _ = 2 ^ p * max a b ^ p := mul_pow _ _ _
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rcases max_choice a b with e | e <;> rw [e]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)

section drift

variable {h σ : ℝ}

/-- **Drift over a trajectory** of at least 22 steps. -/
theorem drift_k (h0 : 0 < h) (hσ : 0 < σ) (c : ℝ) : ∃ rs, 0 ≤ rs ∧ ∃ D₀, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c → D₀ ≤ d →
      ∀ k : ℕ, 22 ≤ k → ∀ s : E × Dir E,
        (Op (stepK h σ d κ 0 K) (NL E))^[k] (fun s => ENNReal.ofReal (exp (1 / (80 * h) * d * ‖s.1‖))) s ≤
          ENNReal.ofReal (exp (1 / (80 * h) * d * rs)) + 2⁻¹ * ENNReal.ofReal (exp (1 / (80 * h) * d * ‖s.1‖)) := by
  obtain ⟨r₀, r0, H⟩ := two_step_drift (T := 0) h0 hσ (1 / 20) c
  refine ⟨r₀ + 4 * h, by positivity, max (4 * c) (max (800 * 4096) (800 * BK c)), ?_⟩
  intro E _ _ _ _ _ d κ K P hK hd k hk s
  have h4 : 4 * c ≤ d := (le_max_left _ _).trans hd
  have hd1 : 800 * 4096 ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have hd2 : 800 * BK c ≤ d := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (80 * h) * d := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = d / 800 := ⟨_, rfl⟩
  have y1 : 4096 ≤ y := by rw [hy]; linarith
  have y2 : BK c ≤ y := by rw [hy]; linarith
  have th : t * h = 10 * y := by rw [ht, hy]; field_simp; norm_num
  have t0 : 0 ≤ t := by rw [ht]; have : 0 ≤ d := by linarith
                        positivity
  rw [← ht]
  have b0 := BK_pos c
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (E × Dir E) × (E × E) → E × Dir E, Φ = stepK h σ d κ 0 K := ⟨_, rfl⟩
  have mΦ : Measurable Φ := by rw [hΦ]; exact measurable_stepK
  obtain ⟨G, hG⟩ : ∃ G : E × Dir E → ℝ≥0∞, G = fun s => ENNReal.ofReal (exp (t * ‖s.1‖)) := ⟨_, rfl⟩
  have mG : Measurable G := by rw [hG]; fun_prop
  have rad : ∀ s ω, ‖(Φ (s, ω)).1‖ ≤ ‖s.1‖ + h := fun s ω => by rw [hΦ]; exact (step_radius h0 s _).1
  rw [← hG, ← hΦ]
  obtain ⟨B, hB⟩ : ∃ B, B = exp (t * (r₀ + 2 * h)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = 2 * exp (-y) := ⟨_, rfl⟩
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have ey : exp (-y) ≤ 1 / 4097 := by
    rw [exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp y])
  have q1 : q ≤ 1 / 2 := by rw [hq]; linarith
  -- two steps
  have two : ∀ s, (Op Φ (NL E))^[2] G s ≤ ENNReal.ofReal B + ENNReal.ofReal q * G s := fun s => by
    rcases le_or_gt r₀ ‖s.1‖ with hs | hs
    · refine le_add_left ?_
      have := H E d κ 0 K P hK h4 (by norm_num) (by norm_num) t t0 s hs
      rw [hΦ, hG]
      refine this.trans ?_
      rw [← ENNReal.ofReal_mul q0]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
      have e1 : -(t * h / 10) = -y := by rw [th]; ring
      have e2 : 2 * t * h - 1 / 20 * d = -y + -(19 * y) := by
        have : 2 * t * h = 2 * (t * h) := by ring
        rw [this, th, hy]; ring
      rw [e1, e2, exp_add, hq]
      have e3 : 4 * BK c * exp (-(19 * y)) ≤ 1 := by
        rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
        linarith [add_one_le_exp (19 * y)]
      nlinarith [exp_pos (-y), mul_le_mul_of_nonneg_right e3 (exp_pos (-y)).le]
    · refine le_add_right ?_
      rw [Function.iterate_succ_apply', Function.iterate_one]
      refine Op_le fun ω => Op_le fun ω' => ?_
      rw [hG]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hB]
      refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ t0)
      have a := rad s ω
      have b := rad (Φ (s, ω)) ω'
      linarith
  -- `2n` steps
  have it : ∀ n : ℕ, ∀ s, (Op Φ (NL E))^[2 * n] G s ≤ ENNReal.ofReal (2 * B) + ENNReal.ofReal (q ^ n) * G s := by
    have B0 : 0 ≤ B := by rw [hB]; positivity
    intro n
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [show 2 * (n + 1) = 2 * n + 2 by ring, Function.iterate_add_apply]
      refine (CoordExist.Op_iter_mono (fun s => two s) (2 * n) s).trans ?_
      rw [CoordExist.Op_iter_affine mΦ ENNReal.ofReal_ne_top]
      refine (add_le_add_right (mul_le_mul_right (ih s) _) _).trans ?_
      rw [mul_add, ← mul_assoc, ← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_mul q0, ← add_assoc,
        ← ENNReal.ofReal_add B0 (by positivity), ← pow_succ']
      gcongr
      nlinarith
  -- one more step
  have E1 : ∀ r : ℕ, r ≤ 1 → ∀ s, (Op Φ (NL E))^[r] G s ≤ 0 + ENNReal.ofReal (exp (t * h)) * G s := fun r hr s => by
    rw [zero_add]
    interval_cases r
    · rw [Function.iterate_zero_apply]
      refine le_mul_of_one_le_left' ?_
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_exp (by positivity))
    · rw [Function.iterate_one, hG]
      refine Op_le fun ω => ?_
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      have := mul_le_mul_of_nonneg_left (rad s ω) t0
      linarith
  obtain ⟨n, r, hr, hn, rfl⟩ : ∃ n r : ℕ, r ≤ 1 ∧ 11 ≤ n ∧ k = 2 * n + r := ⟨k / 2, k % 2, by omega, by omega, by omega⟩
  rw [Function.iterate_add_apply]
  refine (CoordExist.Op_iter_mono (fun s => E1 r hr s) (2 * n) s).trans ?_
  rw [CoordExist.Op_iter_affine mΦ ENNReal.ofReal_ne_top]
  beta_reduce
  rw [zero_add]
  refine (mul_le_mul_right (it n s) _).trans ?_
  rw [mul_add, ← ENNReal.ofReal_mul (exp_pos _).le, ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (exp_pos _).le]
  have f1 : exp (t * h) * (2 * B) ≤ exp (t * (r₀ + 4 * h)) := by
    have a : exp (t * (r₀ + 4 * h)) = exp (t * h) * B * exp (t * h) := by rw [hB, ← exp_add, ← exp_add]; congr 1; ring
    have b : 2 ≤ exp (t * h) := by rw [th]; linarith [add_one_le_exp (10 * y)]
    have c0 : 0 ≤ exp (t * h) * B := by rw [hB]; positivity
    rw [a]; nlinarith
  have f2 : exp (t * h) * q ^ n ≤ 1 / 2 := by
    have a : q ^ n ≤ q ^ 11 := pow_le_pow_of_le_one q0 (by linarith) hn
    have b : exp (t * h) * q ^ 11 = 2048 * exp (-y) := by
      rw [hq, mul_pow, ← exp_nat_mul, th]
      rw [show exp (10 * y) * (2 ^ 11 * exp ((11 : ℕ) * -y)) = 2048 * (exp (10 * y) * exp ((11 : ℕ) * -y)) by norm_num; ring,
        ← exp_add]
      congr 2; push_cast; ring
    have := mul_le_mul_of_nonneg_left a (exp_pos (t * h)).le
    linarith
  have e : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  rw [e, hG]
  gcongr

end drift

end RTS.CoordCycle
