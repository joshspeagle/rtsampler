import RTS.Concentration.FullRefreshes.RefreshCycle

/-!
# Concentration of the radius under full velocity refreshes (paper: `ass:C`(ii) with full refreshes, `ass:F`)

`cycK` starts a trajectory at the position `X` with a direction uniform on the unit sphere, applies `k i` steps of the noisy
drift-kick-drift integrator without friction refresh, and returns the new position. The control `i` has an arbitrary law on a
finite set. `rate`: if the refreshed limit map halves distances to `(R, 0)` for all sequences of controls, then `|X|²/D`
concentrates at `R` under every stationary law, with moments of the error of order `D^{-p/2}`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

set_option linter.unusedSectionVars false

namespace RTS.CoordCycleChain

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift AdaptedDistance LimitMap CoordNoise CoordPath CoordDrift
  CoordCycleMap CoordCycle

section track

variable {h σ : ℝ}

/-- **Tracking.** `j` steps of the chain follow `j` steps of the limit map. -/
theorem track (h0 : 0 < h) (hσ : 0 < σ) (c : ℝ) (p : ℕ) {M : ℝ} (M0 : 0 ≤ M) (j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c → 4 * c ≤ d → ∀ (s : E × Dir E) (z : ℝ × ℝ),
      ‖s.1‖ + j * h ≤ M → z.2 ^ 2 ≤ z.1 → √z.1 + j * h ≤ M →
      (Op (stepK h σ d κ 0 K) (NL E))^[j] (fun s' => ENNReal.ofReal (dist (obs s') ((Fl h σ 0)^[j] z) ^ p)) s ≤
        ENNReal.ofReal (C * ((1 / d) ^ p + dist (obs s) z ^ p)) := by
  obtain ⟨C1, C10, HC⟩ := planar_close (T := 0) h0 hσ le_rfl M0
  obtain ⟨L, hL⟩ := iter_lip h0 hσ (le_refl (0 : ℝ)) 1 (M ^ 2)
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = C1 + 2 * ((M + h) ^ 2 + (M + h)) := ⟨_, rfl⟩
  have C20 : 0 ≤ C2 := by rw [hC2]; positivity
  have KN0 := KN_nonneg c p
  have L0 : (0 : ℝ) ≤ L := L.2
  induction j with
  | zero =>
    refine ⟨1, zero_le_one, ?_⟩
    intro E _ _ _ _ _ d κ K P hK h4 s z hs hz hz'
    rw [Function.iterate_zero_apply, Function.iterate_zero_apply, one_mul]
    have : 0 ≤ (1 / d) ^ p := by have := P.hd; positivity
    exact ENNReal.ofReal_le_ofReal (by linarith)
  | succ j ih =>
    obtain ⟨C, C0, H⟩ := ih
    refine ⟨C * (1 + 2 ^ p * (C2 ^ p * KN c p + (L : ℝ) ^ p)), by positivity, ?_⟩
    intro E _ _ _ _ _ d κ K P hK h4 s z hs hz hz'
    have d0 := P.hd
    push_cast at hs hz'
    have jh : 0 ≤ (j : ℝ) * h := by positivity
    have z0 : 0 ≤ z.1 := (sq_nonneg _).trans hz
    have e1 : (Fl h σ 0)^[j + 1] z = (Fl h σ 0)^[j] (Fl h σ 0 z) := Function.iterate_succ_apply _ _ _
    rw [Function.iterate_succ_apply', e1]
    have rad : ∀ w, ‖(stepK h σ d κ 0 K (s, w)).1‖ ≤ ‖s.1‖ + h := fun w => (step_radius h0 s _).1
    have stp : ∀ w, (Op (stepK h σ d κ 0 K) (NL E))^[j]
        (fun s' => ENNReal.ofReal (dist (obs s') ((Fl h σ 0)^[j] (Fl h σ 0 z)) ^ p)) (stepK h σ d κ 0 K (s, w)) ≤
        ENNReal.ofReal (C * ((1 / d) ^ p + dist (obs (stepK h σ d κ 0 K (s, w))) (Fl h σ 0 z) ^ p)) := fun w =>
      H E d κ K P hK h4 _ _ (by linarith [rad w]) (Fl_mem h0 hσ le_rfl hz) (by linarith [Fl_radius (T := 0) h0 hσ hz])
    refine (lintegral_mono stp).trans ?_
    have a0 : 0 ≤ (1 / d) ^ p := by positivity
    have lip : dist (Fl h σ 0 (obs s)) (Fl h σ 0 z) ≤ L * dist (obs s) z := by
      have m1 : obs s ∈ XM (M ^ 2) := ⟨obs_le s, pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2⟩
      have m2 : z ∈ XM (M ^ 2) := ⟨hz, (sqrt_le_left M0).mp (by linarith)⟩
      simpa using hL.dist_le_mul _ m1 _ m2
    have pt : ∀ w, ENNReal.ofReal (C * ((1 / d) ^ p + dist (obs (stepK h σ d κ 0 K (s, w))) (Fl h σ 0 z) ^ p)) ≤
        ENNReal.ofReal (C * ((1 / d) ^ p + 2 ^ p * ((L : ℝ) ^ p * dist (obs s) z ^ p))) + ENNReal.ofReal (C * 2 ^ p) *
          ENNReal.ofReal ((max (dist (obs (stepK h σ d κ 0 K (s, w))) (Fl h σ 0 (obs s)) - C2 * |(0 : ℝ) ^ 2 * d ^ 2 -
            0|) 0) ^ p) := by
      intro w
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e2 : C2 * |(0 : ℝ) ^ 2 * d ^ 2 - 0| = 0 := by simp
      rw [e2, sub_zero, max_eq_left dist_nonneg]
      have t1 := (dist_triangle (obs (stepK h σ d κ 0 K (s, w))) (Fl h σ 0 (obs s)) (Fl h σ 0 z)).trans (add_le_add_right lip _)
      have t2 := (pow_le_pow_left₀ dist_nonneg t1 p).trans (add_pow_two dist_nonneg (by positivity) p)
      rw [mul_pow] at t2
      have t3 := mul_le_mul_of_nonneg_left t2 C0
      linarith
    refine (lintegral_mono pt).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ,
      mul_one]
    have om := one_step_moment P hK h4 M0 C10 HC p s (by linarith)
    rw [← hC2] at om
    refine (add_le_add_right (mul_le_mul_right om _) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e3 : (C2 * (0 + 1) * (1 / d)) ^ p = C2 ^ p * (1 / d) ^ p := by rw [zero_add, mul_one, mul_pow]
    rw [e3]
    have D0 : 0 ≤ dist (obs s) z ^ p := by positivity
    have g1 : 0 ≤ C * 2 ^ p * (L : ℝ) ^ p * (1 / d) ^ p := by positivity
    have g2 : 0 ≤ C * (1 + 2 ^ p * (C2 ^ p * KN c p)) * dist (obs s) z ^ p := by positivity
    linarith

end track

section chain

variable {A : Type} [MeasurableSpace A] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {h σ d κ c : ℝ} {K : E →L[ℝ] E} {k : A → ℕ} {Λ : Measure A}

/-- One trajectory of `k i` steps from the position `X` with initial direction `u`. -/
noncomputable def cycK (h σ d κ : ℝ) (K : E →L[ℝ] E) (k : A → ℕ) (p : E × (A × (Dir E × (ℕ → E × E)))) : E :=
  (run (stepK h σ d κ 0 K) (p.1, p.2.2.1) p.2.2.2 (k p.2.1)).1

/-- The law of the control, the fresh direction and the kick noise of a trajectory. -/
noncomputable def cycN (Λ : Measure A) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] : Measure (A × (Dir E × (ℕ → E × E))) := Λ.prod ((unif E).prod (seqL (NL E)))

instance [Nontrivial E] [IsProbabilityMeasure Λ] : IsProbabilityMeasure (cycN Λ E) := by unfold cycN; infer_instance

theorem measurable_cycK [Countable A] [MeasurableSingletonClass A] : Measurable (cycK h σ d κ K k) := by
  have m : Measurable fun q : A × (E × (Dir E × (ℕ → E × E))) => (run (stepK h σ d κ 0 K) (q.2.1, q.2.2.1) q.2.2.2
    (k q.1)).1 := by
    refine measurable_from_prod_countable_right fun i => ?_
    exact measurable_fst.comp ((measurable_run measurable_stepK (k i)).comp
      ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))
  exact m.comp ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))

/-- The one-trajectory operator through the operator of one step. -/
theorem Op_cyc [Countable A] [MeasurableSingletonClass A] [Nontrivial E] [IsProbabilityMeasure Λ] {f : E → ℝ≥0∞}
    (hf : Measurable f)
    (X : E) : Op (cycK h σ d κ K k) (cycN Λ E) f X =
      ∫⁻ i, ∫⁻ u, (Op (stepK h σ d κ 0 K) (NL E))^[k i] (fun s => f s.1) (X, u) ∂unif E ∂Λ := by
  have m := hf.comp (measurable_cycK (h := h) (σ := σ) (d := d) (κ := κ) (K := K) (k := k))
  have m1 : Measurable fun w : A × (Dir E × (ℕ → E × E)) => f (cycK h σ d κ K k (X, w)) := m.comp measurable_prodMk_left
  rw [Op, cycN, lintegral_prod _ m1.aemeasurable]
  refine lintegral_congr fun i => ?_
  rw [lintegral_prod (fun y : Dir E × (ℕ → E × E) => f (cycK h σ d κ K k (X, i, y)))
    (m1.comp measurable_prodMk_left).aemeasurable]
  refine lintegral_congr fun u => ?_
  exact Op_run measurable_stepK (hf.comp measurable_fst) (X, u) (k i)

/-- The observable `(|X|²/D, 0)`. -/
def obsC (X : E) : ℝ × ℝ := (‖X‖ ^ 2, 0)

theorem measurable_obsC : Measurable (obsC : E → ℝ × ℝ) := by unfold obsC; fun_prop

theorem obsC_one (X : E) : √(obsC X).1 = ‖X‖ := sqrt_sq (norm_nonneg _)

theorem sup_int [IsProbabilityMeasure Λ] {f : A → ℝ≥0∞} {x : ℝ≥0∞} (H : ∀ i, f i ≤ x) : ∫⁻ i, f i ∂Λ ≤ x :=
  (lintegral_mono H).trans_eq (by simp)

end chain

/-- Exponential moments of the radius under every stationary law of the refreshed chain. -/
theorem drift_cyc {h σ : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (c : ℝ) : ∃ rs, 0 ≤ rs ∧ ∃ D₀, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c → D₀ ≤ d →
    ∀ (A : Type) [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] (k : A → ℕ) (Λ : Measure A)
      [IsProbabilityMeasure Λ],
      (∀ i, 22 ≤ k i) → ∀ X : E, Op (cycK h σ d κ K k) (cycN Λ E) (fun X => ENNReal.ofReal (exp (1 / (80 * h) * d * ‖X‖))) X ≤
        ENNReal.ofReal (exp (1 / (80 * h) * d * rs)) + 2⁻¹ * ENNReal.ofReal (exp (1 / (80 * h) * d * ‖X‖)) := by
  obtain ⟨rs, r0, D₀, H⟩ := drift_k h0 hσ c
  refine ⟨rs, r0, D₀, ?_⟩
  intro E _ _ _ _ _ d κ K P hK hd A _ _ _ k Λ _ hk X
  have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.h16)
  rw [Op_cyc (by fun_prop)]
  exact sup_int fun i => sup_int fun u => H E d κ K P hK hd (k i) (hk i) (X, u)

/-- The exponential moment that follows from the drift. -/
theorem exp_of_drift {A E : Type} [MeasurableSpace A] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [Countable A] [MeasurableSingletonClass A] {h σ d κ t rs : ℝ}
      {K : E →L[ℝ] E}
    {k : A → ℕ} {Λ : Measure A} [IsProbabilityMeasure Λ] {μ : Measure E} [IsProbabilityMeasure μ]
    (DR : ∀ X : E, Op (cycK h σ d κ K k) (cycN Λ E) (fun X => ENNReal.ofReal (exp (t * ‖X‖))) X ≤
        ENNReal.ofReal (exp (t * rs)) + 2⁻¹ * ENNReal.ofReal (exp (t * ‖X‖)))
    (hμ : Stat (cycK h σ d κ K k) (cycN Λ E) μ) :
    ∫⁻ X, ENNReal.ofReal (exp (t * ‖X‖)) ∂μ ≤ ENNReal.ofReal (2 * exp (t * rs)) := by
  have mG : Measurable fun X : E => ENNReal.ofReal (exp (t * ‖X‖)) := by fun_prop
  refine (CoordConcentration.stat_moment measurable_cycK hμ mG (fun _ => ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top 1
    DR).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num)]; simp

set_option maxHeartbeats 800000 in
/-- **Concentration of the radius at the ends of the trajectories**, from an attracting refreshed limit map. -/
theorem rate {h σ : ℝ} (h0 : 0 < h) (hσ : 0 < σ) {A : Type} [Fintype A] [Nonempty A] (k : A → ℕ) (hk : ∀ i, 22 ≤ k i)
    {z₀ : ℝ × ℝ}
    (half : ∀ M, ∃ n, n ≠ 0 ∧ ∀ z ∈ XM M, CoordRate.W (fun i => cyc h σ (k i)) z₀ n z ≤ 2⁻¹ * dist z z₀) (c : ℝ) {p : ℕ}
    (hp : p ≠ 0) : ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c → D₀ ≤ d →
      ∀ [MeasurableSpace A] [MeasurableSingletonClass A] (Λ : Measure A) [IsProbabilityMeasure Λ] (μ : Measure E),
        IsProbabilityMeasure μ → Stat (cycK h σ d κ K k) (cycN Λ E) μ →
        ∫⁻ X, ENNReal.ofReal (dist (obsC X) z₀ ^ p) ∂μ ≤ ENNReal.ofReal (Cp * (1 / d) ^ p) := by
  obtain ⟨rs, rs0, D1, DR⟩ := drift_cyc h0 hσ c
  obtain ⟨b, b0, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ ∀ i, (k i : ℝ) * h ≤ b :=
    ⟨∑ i, (k i : ℝ) * h, Finset.sum_nonneg fun i _ => by positivity, fun i =>
      Finset.single_le_sum (f := fun i => (k i : ℝ) * h) (fun i _ => by positivity) (Finset.mem_univ i)⟩
  obtain ⟨M, hM⟩ : ∃ M, M = rs + 1 + b := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  choose C C0 HT using fun i => track h0 hσ c p M0 (k i)
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, C i := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun i _ => C0 i
  have CS : ∀ i, C i ≤ S := fun i => by rw [hS]; exact Finset.single_le_sum (f := C) (fun i _ => C0 i) (Finset.mem_univ i)
  have mN0 := RadiusCos.mN_nonneg p
  obtain ⟨C3, hC3⟩ : ∃ C3, C3 = S * (1 + √(RadiusCos.mN p) * M ^ p) := ⟨_, rfl⟩
  have C30 : 0 ≤ C3 := by rw [hC3]; positivity
  obtain ⟨Cp, Cp0, D2, H⟩ := CoordRate.rate (A := A) (F := fun i => cyc h σ (k i)) (c := z₀) b0
    (fun i => measurable_cyc (k i)) (grow h0 hσ hb) (lip h0 hσ k) half rs0 (by positivity : 0 < 1 / (80 * h)) C30 hp
  refine ⟨Cp, Cp0, max D2 (max D1 (4 * c)), ?_⟩
  intro E _ _ _ _ _ d κ K P hK hd _ _ Λ _ μ _ hμ
  have d2 := (le_max_left _ _).trans hd
  have d1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have h4 := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.h16)
  have dp : 0 < d := by linarith [P.d4]
  have rad : ∀ (X : E) (w : A × (Dir E × (ℕ → E × E))), ‖cycK h σ d κ K k (X, w)‖ ≤ ‖X‖ + b := fun X w => by
    have : ∀ j : ℕ, ‖(run (stepK h σ d κ 0 K) (X, w.2.1) w.2.2 j).1‖ ≤ ‖X‖ + j * h := by
      intro j
      induction j with
      | zero => change ‖X‖ ≤ ‖X‖ + ((0 : ℕ) : ℝ) * h; simp
      | succ j ih =>
        have := (step_radius (σ := σ) (d := d) (κ := κ) (ν := 0) h0 (run (stepK h σ d κ 0 K) (X, w.2.1) w.2.2 j)
          (K (w.2.2 j).1, (w.2.2 j).2)).1
        have e : run (stepK h σ d κ 0 K) (X, w.2.1) w.2.2 (j + 1) =
          step h σ d κ 0 (run (stepK h σ d κ 0 K) (X, w.2.1) w.2.2 j) (K (w.2.2 j).1, (w.2.2 j).2) := rfl
        rw [e]; push_cast; linarith
    exact (this _).trans (by linarith [hb w.1])
  have key := H E (A × (Dir E × (ℕ → E × E))) (cycK h σ d κ K k) (cycN Λ E) obsC
    (fun w => w.1) d 0 μ measurable_cycK measurable_obsC
    (fun X => by simp [obsC]) (fun X w => by rw [obsC_one, obsC_one]; exact rad X w) (fun X hX => ?_) le_rfl d2 hμ ?_
  · simpa only [mul_zero, sub_zero, max_eq_left (dist_nonneg (α := ℝ × ℝ))] using key
  · -- one trajectory
    rw [obsC_one] at hX
    simp only [mul_zero, sub_zero, max_eq_left (dist_nonneg (α := ℝ × ℝ))]
    have mc : Measurable fun w : A × (Dir E × (ℕ → E × E)) =>
        ENNReal.ofReal (dist (obsC (cycK h σ d κ K k (X, w))) (cyc h σ (k w.1) (obsC X)) ^ p) := by
      have m1 : Measurable fun w : A × (Dir E × (ℕ → E × E)) => cyc h σ (k w.1) (obsC X) :=
        (measurable_of_countable fun i => cyc h σ (k i) (obsC X)).comp measurable_fst
      exact (((measurable_obsC.comp (measurable_cycK.comp measurable_prodMk_left)).dist m1).pow_const p).ennreal_ofReal
    rw [cycN, lintegral_prod _ mc.aemeasurable]
    refine sup_int fun i => ?_
    rw [lintegral_prod (fun y : Dir E × (ℕ → E × E) => ENNReal.ofReal (dist (obsC (cycK h σ d κ K k (X, i, y)))
      (cyc h σ (k i) (obsC X)) ^ p)) (mc.comp measurable_prodMk_left).aemeasurable]
    have z0 : ((‖X‖ ^ 2, 0) : ℝ × ℝ).2 ^ 2 ≤ ((‖X‖ ^ 2, 0) : ℝ × ℝ).1 := by simp
    have Mi : ‖X‖ + k i * h ≤ M := by rw [hM]; linarith [hb i]
    calc _ ≤ ∫⁻ u, ENNReal.ofReal (S * ((1 / d) ^ p + |⟪(u : E), X⟫| ^ p)) ∂unif E := by
          refine lintegral_mono fun u => ?_
          have ml : Measurable fun s : E × Dir E => ENNReal.ofReal (dist (obs s) ((Fl h σ 0)^[k i] (‖X‖ ^ 2, 0)) ^ p) :=
            ((measurable_obs.dist measurable_const).pow_const p).ennreal_ofReal
          have b1 := HT i E d κ K P hK h4 (X, u) (‖X‖ ^ 2, 0) Mi z0 (by rw [sqrt_sq (norm_nonneg _)]; exact Mi)
          rw [← Op_run measurable_stepK ml] at b1
          refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg ?_ p)).trans (b1.trans ?_)
          · exact dist_zero (obs (run (stepK h σ d κ 0 K) (X, u) ω (k i))) ((Fl h σ 0)^[k i] (‖X‖ ^ 2, 0))
          · refine ENNReal.ofReal_le_ofReal ?_
            have e : dist (obs (X, u)) (‖X‖ ^ 2, 0) = |⟪(u : E), X⟫| := by
              rw [Prod.dist_eq]; simp [obs, real_inner_comm]
            rw [e]
            exact mul_le_mul_of_nonneg_right (CS i) (by positivity)
      _ ≤ ENNReal.ofReal (S * (1 / d) ^ p) + ENNReal.ofReal S * ENNReal.ofReal (√(RadiusCos.mN p) * (‖X‖ * (1 / d)) ^ p) := by
          have e : ∀ u : Dir E, ENNReal.ofReal (S * ((1 / d) ^ p + |⟪(u : E), X⟫| ^ p)) =
              ENNReal.ofReal (S * (1 / d) ^ p) + ENNReal.ofReal S * ENNReal.ofReal (|⟪(u : E), X⟫| ^ p) := fun u => by
            rw [← ENNReal.ofReal_mul S0, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
          simp only [e]
          rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
            measure_univ, mul_one]
          gcongr
          exact RadiusCos.cos_abs X p dp P.hD
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul S0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have x1 : ‖X‖ ≤ M := by rw [hM]; linarith
          have x2 := pow_le_pow_left₀ (norm_nonneg X) x1 p
          rw [hC3, mul_pow]
          have : S * (√(RadiusCos.mN p) * (‖X‖ ^ p * (1 / d) ^ p)) ≤ S * (√(RadiusCos.mN p) * (M ^ p * (1 / d) ^ p)) := by gcongr
          linarith
  · simp only [obsC_one]
    exact exp_of_drift (DR E d κ K P hK d1 A k Λ hk) hμ

end RTS.CoordCycleChain
