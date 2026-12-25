import RTS.Concentration.FullRefreshes.CycleRadiusConcentration

/-!
# Radius concentration under full refreshes in friction scaling (paper: `ass:C`(ii) with full refreshes, `ass:F`)

* `exists_stationary`: the refreshed chain has a stationary law in every dimension `D ≥ D₀`.
* `inside`: along a trajectory from a stationary endpoint law the scalars `(|x|²/D, x·u/√D)` stay near `(R, 0)`.
* `refreshed`: for `γₙ > 0` and trajectories of `K` steps with `a ≤ K h ≤ b`, any `0 < a ≤ b`, there is `h₀` such that for all
  `h ≤ h₀` with `σ² h = 2 γₙ` a stationary law exists and the scalars concentrate at `(R_σ, 0)`, at the ends of the trajectories
  and at every step inside them. No angle is excluded.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

set_option linter.unusedSectionVars false

namespace RTS.CoordCycleConc

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift AdaptedDistance LimitMap CoordNoise CoordPath CoordDrift
  CoordCycleMap CoordCycle CoordCycleChain

section exist

variable {A : Type} [MeasurableSpace A] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {h σ d κ c : ℝ} {K : E →L[ℝ] E} {k : A → ℕ} {Λ : Measure A}

/-- States and noises at which one step is continuous in the state. -/
def reg (h σ d κ : ℝ) (K : E →L[ℝ] E) : Set ((E × Dir E) × (E × E)) :=
  {p | (κ * h) • (-mid h p.1.1 p.1.2 + (σ / d) • K p.2.1) ≠ 0}

theorem meas_reg : MeasurableSet (reg (E := E) h σ d κ K) := by
  have c : Continuous fun p : (E × Dir E) × (E × E) => (κ * h) • (-mid h p.1.1 p.1.2 + (σ / d) • K p.2.1) := by
    unfold mid; fun_prop
  exact (c.measurable (measurableSet_singleton 0)).compl

theorem ae_reg [Nontrivial E] (P : Par E h σ 0 d κ 0) (hK : K ≠ 0) (s : E × Dir E) : ∀ᵐ ω ∂NL E, (s, ω) ∈ reg h σ d κ K := by
  have d0 : 0 < d := by linarith [P.d4]
  have kh : 0 < κ * h := mul_pos (by linarith [P.k1.1]) P.h0
  have σd : 0 < σ / d := div_pos P.hσ d0
  have : ∀ᵐ ζ ∂stdGaussian E, (κ * h) • (-mid h s.1 s.2 + (σ / d) • K ζ) ≠ 0 := by
    filter_upwards [CoordConcentration.gauss_pointK hK ((σ / d)⁻¹ • mid h s.1 s.2)] with ζ hζ h0
    apply hζ
    have := (smul_eq_zero.mp h0).resolve_left kh.ne'
    rw [neg_add_eq_zero] at this
    rw [this, smul_smul, inv_mul_cancel₀ σd.ne', one_smul]
  exact Measure.quasiMeasurePreserving_fst.ae this

theorem cont_reg (p : (E × Dir E) × (E × E)) (hp : p ∈ reg h σ d κ K) :
    ContinuousAt (fun s => stepK h σ d κ 0 K (s, p.2)) p.1 := by
  refine Existence.continuousAt_step p.1 (K p.2.1, p.2.2) hp fun h0 => ?_
  have nu := unit_dir (dirK h σ d κ p.1.1 p.1.2 (K p.2.1))
  rw [zero_smul, add_zero] at h0
  rw [h0, norm_zero] at nu; exact zero_ne_one nu

section path
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {Φ : S × Ω → S} {N : Measure Ω} [IsProbabilityMeasure N]

theorem meas_all (hΦ : Measurable Φ) {G : Set (S × Ω)} (mG : MeasurableSet G) :
    MeasurableSet {q : S × (ℕ → Ω) | ∀ j, (run Φ q.1 q.2 j, q.2 j) ∈ G} := by
  rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun j => ((measurable_run hΦ j).prodMk ((measurable_pi_apply j).comp measurable_snd)) mG

theorem cont_all [TopologicalSpace S] {G : Set (S × Ω)} (hG : ∀ p ∈ G, ContinuousAt (fun s => Φ (s, p.2)) p.1) {s : S}
    {ω : ℕ → Ω}
    (h : ∀ j, (run Φ s ω j, ω j) ∈ G) (m : ℕ) : ContinuousAt (fun s => run Φ s ω m) s := by
  induction m with
  | zero => exact continuousAt_id
  | succ m ih => exact ContinuousAt.comp (g := fun s' => Φ (s', ω m)) (hG _ (h m)) ih

theorem ae_all (hΦ : Measurable Φ) {G : Set (S × Ω)} (mG : MeasurableSet G) (h : ∀ s, ∀ᵐ w ∂N, (s, w) ∈ G) (ρ : Measure S)
    [SFinite ρ] : ∀ᵐ q ∂ρ.prod (seqL N), ∀ j, (run Φ q.1 q.2 j, q.2 j) ∈ G :=
  (Measure.ae_prod_mem_iff_ae_ae_mem (meas_all hΦ mG)).mpr (.of_forall fun s => ae_all_iff.mpr fun j => ae_run hΦ mG h s j)

end path

/-- One trajectory is continuous at every start for almost every value of the noise. -/
theorem ae_cont [Nontrivial E] [IsProbabilityMeasure Λ] (P : Par E h σ 0 d κ 0) (hK : K ≠ 0) (X : E) :
    ∀ᵐ w ∂cycN Λ E, ContinuousAt (fun X => cycK h σ d κ K k (X, w)) X := by
  have mX : Measurable fun u : Dir E => (X, u) := measurable_prodMk_left
  have h0 := ae_all (Φ := stepK h σ d κ 0 K) (N := NL E) measurable_stepK meas_reg (ae_reg P hK) ((unif E).map fun u => (X, u))
  have e : ((unif E).map fun u : Dir E => (X, u)).prod (seqL (NL E)) =
      ((unif E).prod (seqL (NL E))).map (Prod.map (fun u => (X, u)) id) := by
    rw [← Measure.map_prod_map _ _ mX measurable_id, Measure.map_id]
  rw [e] at h0
  have h1 := ae_of_ae_map (mX.prodMap measurable_id).aemeasurable h0
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := Λ) (ν := (unif E).prod (seqL (NL E)))).ae h1
  filter_upwards [h2] with w hw
  have c1 : ContinuousAt (fun X : E => (X, w.2.1)) X := by fun_prop
  have c2 := cont_all (Φ := stepK h σ d κ 0 K) cont_reg (s := (X, w.2.1)) (ω := w.2.2) hw (k w.1)
  exact (ContinuousAt.comp (g := fun s => run (stepK h σ d κ 0 K) s w.2.2 (k w.1)) (f := fun X : E => (X, w.2.1)) c2 c1).fst

end exist

/-- **Existence of a stationary law** of the chain of trajectory endpoints. -/
theorem exists_stationary {h σ : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (c : ℝ) : ∃ D₀, ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c → D₀ ≤ d →
    ∀ (A : Type) [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] (k : A → ℕ) (Λ : Measure A)
      [IsProbabilityMeasure Λ],
      (∀ i, 22 ≤ k i) → ∃ μ : Measure E, IsProbabilityMeasure μ ∧ Stat (cycK h σ d κ K k) (cycN Λ E) μ := by
  obtain ⟨rs, -, D₀, H⟩ := drift_cyc h0 hσ c
  refine ⟨D₀, ?_⟩
  intro E _ _ _ _ _ d κ K P hK hd A _ _ _ k Λ _ hk
  have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.h16)
  have d0 : 0 < d := by linarith [P.d4]
  obtain ⟨t, ht⟩ : ∃ t, t = 1 / (80 * h) * d := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have H := H E d κ K P hK hd A k Λ hk
  rw [← ht] at H
  have mG : Measurable fun X : E => ENNReal.ofReal (exp (t * ‖X‖)) := by fun_prop
  refine CoordExist.exists_stat measurable_cycK (ae_cont P (CoordConcentration.K_ne hK)) mG (fun n => ?_) one_ne_zero
    ENNReal.ofReal_ne_top H 0 (fun j hj => ?_)
  · refine ⟨Metric.closedBall 0 (n / t), isCompact_closedBall _ _, fun X hX => ?_⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀' t0]
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (exp_pos _).le] at hX
    linarith [add_one_le_exp (t * ‖X‖)]
  · interval_cases j
    exact ENNReal.ofReal_ne_top

/-- **Scalars inside a trajectory.** At every step `j ≤ J` after a refresh they stay near the fixed point `(R, 0)` of the limit
map, with the moments of the endpoint radius. -/
theorem inside {h σ : ℝ} (h0 : 0 < h) (hσ : 0 < σ) {R : ℝ} (R0 : 0 < R) (fix : Fl h σ 0 (R, 0) = (R, 0)) (c : ℝ) (p : ℕ)
    (J : ℕ) :
    ∃ C, 0 ≤ C ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      [MeasurableSpace E] [BorelSpace E] (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c → D₀ ≤ d →
      ∀ (μ : Measure E) [IsProbabilityMeasure μ], ∀ j ≤ J,
        ∫⁻ s, ENNReal.ofReal (dist (obs s) (R, 0) ^ p) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))) ≤
          ENNReal.ofReal (C * (1 / d) ^ p) + ENNReal.ofReal C * ∫⁻ X, ENNReal.ofReal (dist (obsC X) (R, 0) ^ p) ∂μ := by
  -- radii above `m` are far from `√R`
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * (√R + J * h + 1) := ⟨_, rfl⟩
  have m1 : 2 ≤ m := by rw [hm]; have : 0 ≤ √R + J * h := by positivity
                        linarith
  obtain ⟨M, hM⟩ : ∃ M, M = m + J * h + √R := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  choose C C0 HT using fun j => track h0 hσ c p M0 j
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j ∈ Finset.range (J + 1), C j := ⟨_, rfl⟩
  have S0 : 0 ≤ S := by rw [hS]; exact Finset.sum_nonneg fun j _ => C0 j
  have CS : ∀ j ≤ J, C j ≤ S := fun j hj => by
    rw [hS]; exact Finset.single_le_sum (f := C) (fun j _ => C0 j) (Finset.mem_range.mpr (by omega))
  have mN0 := RadiusCos.mN_nonneg p
  refine ⟨S * (1 + √(RadiusCos.mN p) * m ^ p) + S + 9 ^ p, by positivity, 4 * c, ?_⟩
  intro E _ _ _ _ _ d κ K P hK h4 μ _ j hj
  have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.h16)
  have dp : 0 < d := by linarith [P.d4]
  have jJ : (j : ℝ) * h ≤ J * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h0.le
  have mf : Measurable fun s : E × Dir E => ENNReal.ofReal (dist (obs s) (R, 0) ^ p) :=
    ((measurable_obs.dist measurable_const).pow_const p).ennreal_ofReal
  have mg := CoordExist.measurable_Op_iter (N := NL E) (measurable_stepK (h := h) (σ := σ) (d := d) (κ := κ) (ν := 0)
    (K := K)) mf j
  rw [lint_iter measurable_stepK mf, lintegral_prod _ mg.aemeasurable]
  have itf : (Fl h σ 0)^[j] (R, 0) = (R, 0) := Function.iterate_fixed fix j
  have dX : ∀ X : E, dist (obsC X) (R, 0) = |‖X‖ ^ 2 - R| := fun X => by
    rw [Prod.dist_eq]; simp [obsC, Real.dist_eq]
  -- one start
  have key : ∀ X : E, ∫⁻ u, (Op (stepK h σ d κ 0 K) (NL E))^[j] (fun s => ENNReal.ofReal (dist (obs s) (R, 0) ^ p))
    (X, u) ∂unif E ≤
      ENNReal.ofReal (S * (1 + √(RadiusCos.mN p) * m ^ p) * (1 / d) ^ p) +
        ENNReal.ofReal (S + 9 ^ p) * ENNReal.ofReal (dist (obsC X) (R, 0) ^ p) := fun X => by
    have a0 : 0 ≤ (1 / d) ^ p := by positivity
    rcases le_or_gt ‖X‖ m with hX | hX
    · -- small radii: tracking
      calc _ ≤ ∫⁻ u, ENNReal.ofReal (S * ((1 / d) ^ p + (dist (obsC X) (R, 0) ^ p + |⟪(u : E), X⟫| ^ p))) ∂unif E := by
            refine lintegral_mono fun u => ?_
            have b1 := HT j E d κ K P hK h4 (X, u) (R, 0) (by rw [hM]; have := sqrt_nonneg R; linarith) (by simpa using R0.le)
              (by rw [hM]; simp only; linarith)
            rw [itf] at b1
            refine b1.trans (ENNReal.ofReal_le_ofReal ?_)
            have e : dist (obs (X, u)) (R, 0) ^ p ≤ dist (obsC X) (R, 0) ^ p + |⟪(u : E), X⟫| ^ p := by
              have e1 : dist (obs (X, u)) (R, 0) = max (dist (obsC X) (R, 0)) |⟪(u : E), X⟫| := by
                rw [dX, Prod.dist_eq]; simp [obs, Real.dist_eq, real_inner_comm]
              rw [e1]
              rcases max_choice (dist (obsC X) (R, 0)) |⟪(u : E), X⟫| with e | e <;> rw [e]
              · exact le_add_of_nonneg_right (by positivity)
              · exact le_add_of_nonneg_left (by positivity)
            have c1 : 0 ≤ (1 / d) ^ p + dist (obs (X, u)) (R, 0) ^ p := by positivity
            exact (mul_le_mul_of_nonneg_right (CS j hj) c1).trans (mul_le_mul_of_nonneg_left (by linarith) S0)
        _ ≤ ENNReal.ofReal (S * ((1 / d) ^ p + dist (obsC X) (R, 0) ^ p)) +
              ENNReal.ofReal S * ENNReal.ofReal (√(RadiusCos.mN p) * (‖X‖ * (1 / d)) ^ p) := by
            have e : ∀ u : Dir E, ENNReal.ofReal (S * ((1 / d) ^ p + (dist (obsC X) (R, 0) ^ p + |⟪(u : E), X⟫| ^ p))) =
                ENNReal.ofReal (S * ((1 / d) ^ p + dist (obsC X) (R, 0) ^ p)) +
                  ENNReal.ofReal S * ENNReal.ofReal (|⟪(u : E), X⟫| ^ p) := fun u => by
              rw [← ENNReal.ofReal_mul S0, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
            simp only [e]
            rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const,
              measure_univ,
              mul_one]
            gcongr
            exact RadiusCos.cos_abs X p dp P.hD
        _ ≤ _ := by
            rw [← ENNReal.ofReal_mul S0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
              (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have x2 := pow_le_pow_left₀ (norm_nonneg X) hX p
            rw [mul_pow]
            have g1 : S * (√(RadiusCos.mN p) * (‖X‖ ^ p * (1 / d) ^ p)) ≤ S * (√(RadiusCos.mN p) * (m ^ p * (1 / d) ^ p)) :=
              by gcongr
            have g2 : 0 ≤ 9 ^ p * dist (obsC X) (R, 0) ^ p := by positivity
            linarith
    · -- large radii
      refine le_trans ?_ (le_add_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left S0)) _))
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
      refine sup_int fun u => ?_
      rw [← Op_run measurable_stepK mf]
      refine sup_int fun ω => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg ?_ p)
      have rad : ∀ i : ℕ, ‖(run (stepK h σ d κ 0 K) (X, u) ω i).1‖ ≤ ‖X‖ + i * h := by
        intro i
        induction i with
        | zero => change ‖X‖ ≤ ‖X‖ + ((0 : ℕ) : ℝ) * h; simp
        | succ i ih =>
          have := (step_radius (σ := σ) (d := d) (κ := κ) (ν := 0) h0 (run (stepK h σ d κ 0 K) (X, u) ω i)
            (K (ω i).1, (ω i).2)).1
          have e : run (stepK h σ d κ 0 K) (X, u) ω (i + 1) =
            step h σ d κ 0 (run (stepK h σ d κ 0 K) (X, u) ω i) (K (ω i).1, (ω i).2) := rfl
          rw [e]; push_cast; linarith
      obtain ⟨s, hs⟩ : ∃ s, s = run (stepK h σ d κ 0 K) (X, u) ω j := ⟨_, rfl⟩
      have rs := rad j
      rw [← hs] at rs ⊢
      have q0 := sqrt_nonneg R
      have q1 := sq_sqrt R0.le
      have n0 := norm_nonneg s.1
      have x1 : √R + J * h + 1 ≤ ‖X‖ / 2 := by rw [hm] at hX; linarith
      have jh0 : 0 ≤ (J : ℝ) * h := by positivity
      have n1 : ‖s.1‖ ≤ 3 / 2 * ‖X‖ := by linarith
      have o1 : |(obs s).2| ≤ ‖s.1‖ := by
        have := abs_real_inner_le_norm s.1 (s.2 : E)
        rwa [unit_dir, mul_one] at this
      have r1 : √R ≤ ‖X‖ / 2 := by linarith
      have r2 : R ≤ ‖X‖ ^ 2 / 4 := by nlinarith
      have x0 : 2 < ‖X‖ := by linarith
      rw [dX, abs_of_nonneg (by nlinarith), Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      refine max_le ?_ ?_
      · simp only [obs]
        rw [abs_le]
        constructor <;> nlinarith
      · simp only [sub_zero]
        refine o1.trans ?_
        nlinarith
  refine (lintegral_mono key).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ,
    mul_one]
  gcongr
  · linarith [show (0:ℝ) ≤ S + 9 ^ p by positivity]
  · linarith [show (0:ℝ) ≤ S * (1 + √(RadiusCos.mN p) * m ^ p) by positivity]

/-- **Radius concentration with full refreshes in friction scaling** (`ass:C`(ii) with full refreshes, and the same for
anisotropic noise). The number of steps of a trajectory is `k i` for a control `i` with any law `Λ` on a finite set, with `a ≤ k
i h ≤ b`. For one `h₀(γₙ, a, b)` and all `h ≤ h₀`: a stationary law of the endpoints exists for `D ≥ D₀`, and under every
stationary law the endpoint radius and the scalars at every step `j ≤ J` after a refresh concentrate at `(R_σ, 0)` with moments
of order `D^{-p/2}`, `D = d²`. -/
theorem refreshed {γn : ℝ} (hγ : 0 < γn) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : ∃ h0, 0 < h0 ∧ ∃ C₀, 0 ≤ C₀ ∧
    ∀ h σ : ℝ, 0 < h → h ≤ h0 → 0 < σ → σ ^ 2 * h = 2 * γn →
      ∃ Rs, 0 < Rs ∧ |Rs - 1| ≤ C₀ * h ∧ Fl h σ 0 (Rs, 0) = (Rs, 0) ∧
        ∀ (A : Type) [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A] (k : A → ℕ),
          (∀ i, a ≤ k i * h) → (∀ i, k i * h ≤ b) → ∀ c : ℝ,
          (∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
            [BorelSpace E]
            (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c → D₀ ≤ d → ∀ (Λ : Measure A) [IsProbabilityMeasure Λ],
              ∃ μ : Measure E, IsProbabilityMeasure μ ∧ Stat (cycK h σ d κ K k) (cycN Λ E) μ) ∧
          (∀ p : ℕ, p ≠ 0 → ∀ J : ℕ, ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
            [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c →
              D₀ ≤ d →
            ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (μ : Measure E), IsProbabilityMeasure μ →
              Stat (cycK h σ d κ K k) (cycN Λ E) μ →
              ∫⁻ X, ENNReal.ofReal (|‖X‖ ^ 2 - Rs| ^ p) ∂μ ≤ ENNReal.ofReal (Cp * (1 / d) ^ p) ∧
              ∀ j ≤ J, ∫⁻ s, ENNReal.ofReal (dist (obs s) (Rs, 0) ^ p) ∂((law (stepK h σ d κ 0 K) (NL E))^[j]
                (μ.prod (unif E))) ≤
                ENNReal.ofReal (Cp * (1 / d) ^ p)) := by
  obtain ⟨h1, h10, -, C₀, C00, H⟩ := halving hγ ha hb
  refine ⟨min h1 (a / 22), lt_min h10 (by positivity), C₀, C00, fun h σ hh hh0 hσ hσγ => ?_⟩
  obtain ⟨Rs, R0, R1, fix, half⟩ := H h σ hh (hh0.trans (min_le_left _ _)) hσ hσγ
  refine ⟨Rs, R0, R1, fix, ?_⟩
  intro A _ _ _ _ k ka kb c
  have k22 : ∀ i, 22 ≤ k i := fun i => by
    have h2 := hh0.trans (min_le_right _ _)
    have h3 : (22 : ℝ) * h ≤ k i * h := by linarith [ka i]
    exact_mod_cast le_of_mul_le_mul_right h3 hh
  refine ⟨?_, fun p hp J => ?_⟩
  · obtain ⟨D₀, ex⟩ := exists_stationary hh hσ c
    refine ⟨D₀, ?_⟩
    intro E _ _ _ _ _ d κ K P hK hd Λ _
    exact ex E d κ K P hK hd A k Λ k22
  · obtain ⟨C1, C10, D1, H1⟩ := rate hh hσ k k22 (half A k ka kb) c hp
    obtain ⟨C2, C20, D2, H2⟩ := inside hh hσ R0 fix c p J
    refine ⟨C1 + (C2 + C2 * C1), by positivity, max D1 D2, ?_⟩
    intro E _ _ _ _ _ d κ K P hK hd Λ _ μ _ hμ
    have d0 := P.hd
    have b1 := H1 E d κ K P hK ((le_max_left _ _).trans hd) Λ μ inferInstance hμ
    have x0 : 0 ≤ (1 / d) ^ p := by positivity
    refine ⟨?_, fun j hj => ?_⟩
    · have e : ∀ X : E, dist (obsC X) (Rs, 0) = |‖X‖ ^ 2 - Rs| := fun X => by rw [Prod.dist_eq]; simp [obsC, Real.dist_eq]
      simp only [← e]
      exact b1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) x0))
    · refine (H2 E d κ K P hK ((le_max_right _ _).trans hd) μ j hj).trans ((add_le_add_right (mul_le_mul_right b1 _) _).trans ?_)
      rw [← ENNReal.ofReal_mul C20, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : 0 ≤ C1 * (1 / d) ^ p := by positivity
      linarith

end RTS.CoordCycleConc
