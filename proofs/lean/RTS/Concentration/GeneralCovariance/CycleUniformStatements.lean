import RTS.Concentration.GeneralCovariance.CycleMeansUniform

/-!
# Full refreshes: all statements with constants that do not depend on the step (`thm:uniform` for trajectories, `ass:C`)

`ends_int`: a stationary law of the trajectory ends is the mixture over the number of steps of the laws after that many steps.
`uniform_refreshed` collects existence, all moments and the means: under every stationary law of the trajectory ends the
means of `|X|²/D - R_σ` and `X·u/√D` are `O(1/D)`, at the ends and at every step after a refresh. -/

open MeasureTheory Measure Real ProbabilityTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.StepUCycleAll

open Sampler NoisyStep DstarNear StepMoments StepDrift LyapunovStep LocalContraction DstarState DstarJoint DstarMean
  DstarMeanRate DstarQuad CoordDrift CoordPath CoordCycleChain StepUCycle
open StepUNoise StepUObs StepUQuad StepUCycleLin StepUCycleMean
open CoordNoise (Nrm)

theorem measurable_iterOp {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Φ : S × Ω → S} (mΦ : Measurable Φ) {f : S → ℝ≥0∞} (mf : Measurable f) (n : ℕ) : Measurable ((Op Φ P)^[n] f) := by
  induction n with
  | zero => exact mf
  | succ n ih => rw [Function.iterate_succ_apply']; exact measurable_Op mΦ ih

section ends
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {A : Type} [MeasurableSpace A] [Countable A] [MeasurableSingletonClass A] {h σ d κ : ℝ} {K : E →L[ℝ] E} {k : A → ℕ}
  {Λ : Measure A} [IsProbabilityMeasure Λ]

/-- The ends of the trajectories as a mixture over the number of steps. -/
theorem ends_int [Nontrivial E] {μ : Measure E} [IsProbabilityMeasure μ] (St : Stat (cycK h σ d κ K k) (cycN Λ E) μ)
    {f : E → ℝ≥0∞} (mf : Measurable f) : ∫⁻ X, f X ∂μ =
      ∫⁻ i, ∫⁻ s, f s.1 ∂((law (stepK h σ d κ 0 K) (NL E))^[k i] (μ.prod (unif E))) ∂Λ := by
  have mg : Measurable fun s : E × Dir E => f s.1 := mf.comp measurable_fst
  rw [St.lint measurable_cycK mf]
  simp only [Op_cyc mf]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun i => ?_
    rw [lint_iter measurable_stepK mg, lintegral_prod _ (measurable_iterOp measurable_stepK mg (k i)).aemeasurable]
  · refine Measurable.aemeasurable ?_
    refine measurable_from_prod_countable_left fun i => ?_
    exact (measurable_iterOp (P := NL E) (Φ := stepK h σ d κ 0 K) measurable_stepK mg (k i)).lintegral_prod_right'

end ends

set_option maxHeartbeats 1000000 in
/-- **Concentration uniformly in the step with full refreshes.** A trajectory starts with a uniform direction and has `k i`
steps, `k i h ≥ a`, for a control `i` with any law on a countable set. The kick noise is `K ζ`, `tr K Kᵀ = D`, `|K|² ≤ c`. -/
theorem uniform_refreshed {γn a : ℝ} (hγ : 0 < γn) (ha : 0 < a) : ∃ (h₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ h₀ ≤ 1 ∧ 0 ≤ C₀ ∧
    (∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ C₀ * h ∧ ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧
    ∀ c : ℝ, ∃ D₀ : ℝ,
      -- existence
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (K : E →L[ℝ] E) (h σ d κ : ℝ), Par E h σ 0 d κ 0 → σ ^ 2 * h = 2 * γn → Nrm K c → h ≤ h₀ → D₀ ≤ d ^ 2 →
        ∀ (A : Type) [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] (k : A → ℕ), (∀ i, a ≤ k i * h) →
        ∀ (Λ : Measure A) [IsProbabilityMeasure Λ],
          ∃ μ : Measure E, IsProbabilityMeasure μ ∧ Stat (cycK h σ d κ K k) (cycN Λ E) μ) ∧
      -- moments
      (∀ p : ℝ, 0 < p → ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ : ℝ), Par E h σ 0 d κ 0 → σ ^ 2 * h = 2 * γn → Nrm K c →
        h ≤ h₀ → D₀ ≤ d ^ 2 → ∀ (A : Type) [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] (k : A → ℕ),
        (∀ i, a ≤ k i * h) → ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (μ : Measure E), IsProbabilityMeasure μ →
        Stat (cycK h σ d κ K k) (cycN Λ E) μ →
          (∫⁻ X, ENNReal.ofReal (|‖X‖ ^ 2 - Rs h| ^ p) ∂μ ≤ ENNReal.ofReal (C * (1 / d) ^ p) ∧
            ∫⁻ X, ENNReal.ofReal (|‖X‖ ^ 2 - 1| ^ p) ∂μ ≤ ENNReal.ofReal (C * (h + 1 / d) ^ p)) ∧
          ∀ j : ℕ, ∫⁻ s, ENNReal.ofReal (rad (Rs h) (obs s) ^ p) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))) ≤
              ENNReal.ofReal (C * (1 / d) ^ p) ∧
            ∫⁻ s, ENNReal.ofReal (rad 1 (obs s) ^ p) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))) ≤
              ENNReal.ofReal (C * (h + 1 / d) ^ p)) ∧
      -- means
      ∃ C, 0 ≤ C ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ : ℝ), Par E h σ 0 d κ 0 → σ ^ 2 * h = 2 * γn → Nrm K c →
        h ≤ h₀ → D₀ ≤ d ^ 2 → ∀ (A : Type) [Countable A] [MeasurableSpace A] [MeasurableSingletonClass A] (k : A → ℕ),
        (∀ i, a ≤ k i * h) → ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (μ : Measure E), IsProbabilityMeasure μ →
        Stat (cycK h σ d κ K k) (cycN Λ E) μ →
          (Integrable (fun X => ‖X‖ ^ 2) μ ∧ |∫ X, ‖X‖ ^ 2 ∂μ - Rs h| ≤ C / d ^ 2) ∧
          ∀ j : ℕ, Integrable (fun s => ‖s.1‖ ^ 2) ((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))) ∧
            |∫ s, ‖s.1‖ ^ 2 ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))) - Rs h| ≤ C / d ^ 2 ∧
            |∫ s, ⟪s.1, (s.2 : E)⟫ ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E)))| ≤ C / d ^ 2 := by
  obtain ⟨h₂, C₀, Rs, h20, h21, C00, HR, HP⟩ := refreshed hγ ha
  obtain ⟨θ, -, θ0, θ1, θ2, θ3, -⟩ := StepUStep.params (Γ := 0) hγ ha
  obtain ⟨h₄, h40, h41, h44, HM⟩ := mean_rec hγ C00 θ0 θ1 θ2 θ3
  obtain ⟨h₀, e₀⟩ : ∃ h₀, h₀ = min h₂ h₄ := ⟨_, rfl⟩
  have l2 : h₀ ≤ h₂ := by rw [e₀]; exact min_le_left _ _
  have l4 : h₀ ≤ h₄ := by rw [e₀]; exact min_le_right _ _
  refine ⟨h₀, C₀, Rs, by rw [e₀]; positivity, l2.trans h21, C00, fun h h0 hh => HR h h0 (hh.trans l2), fun c => ?_⟩
  obtain ⟨D₂, HE, HP⟩ := HP c
  obtain ⟨A₁, A10, HM⟩ := HM c
  refine ⟨max D₂ (Dc c), ?_, fun p hp => ?_, ?_⟩
  · intro E _ _ _ _ _ K h σ d κ P hs hK hh hD
    exact HE E K h σ d κ P hs hK (hh.trans l2) ((le_max_left _ _).trans hD)
  · obtain ⟨C, C0, H⟩ := HP p hp
    refine ⟨C, C0, ?_⟩
    intro E _ _ _ _ _ K h σ d κ P hs hK hh hD
    exact H E K h σ d κ P hs hK (hh.trans l2) ((le_max_left _ _).trans hD)
  obtain ⟨C₂, C20, H⟩ := HP 2 (by norm_num)
  obtain ⟨c₀, hc0⟩ : ∃ c₀, c₀ = θ / 32 := ⟨_, rfl⟩
  have c00 : 0 < c₀ := by rw [hc0]; positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = exp (-(c₀ * a) / 2) := ⟨_, rfl⟩
  have ρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have ρ1 : 0 < 1 - ρ := by
    have : ρ < 1 := by rw [hρ, exp_lt_one_iff]; have := mul_pos c00 ha; linarith
    linarith
  have ρ2 : ρ ^ 2 = exp (-(c₀ * a)) := by rw [hρ, ← exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨T, hT⟩ : ∃ T, T = √(2 * A₁ / c₀) := ⟨_, rfl⟩
  have T0 : 0 ≤ T := by rw [hT]; exact sqrt_nonneg _
  have T2 : T ^ 2 = 2 * A₁ / c₀ := by rw [hT]; exact sq_sqrt (by positivity)
  obtain ⟨B, hB⟩ : ∃ B, B = T / (1 - ρ) + T := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  refine ⟨(2 * B + 24) * (1 + C₂), by positivity, ?_⟩
  intro E _ _ _ _ _ K h σ d κ P hs hK hh hD A _ _ _ k hk Λ _ μ hμ St
  have R : Reg E γn 0 h σ d κ 0 := ⟨by simpa using P, hs, by simp⟩
  have nt : Nontrivial E := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by norm_num) P.h16)
  have h0 := P.h0
  have d0 := R.dpos
  have h1 : h ≤ 1 := (hh.trans l2).trans h21
  have NS : Ns K c d := Ns.of_le hK d0.le P.hD ((le_max_right _ _).trans hD)
  obtain ⟨r1, r2⟩ := HR h h0 (hh.trans l2)
  have hR4 : |Rs h - 1| ≤ 1 / 4 := r1.trans ((mul_le_mul_of_nonneg_left (hh.trans l4) C00).trans h44)
  have ch : c₀ * h ≤ 1 := by rw [hc0]; nlinarith
  obtain ⟨X, hX⟩ : ∃ X, X = (1 + C₂) / d ^ 2 := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; positivity
  -- the laws along the trajectory
  obtain ⟨ν, hν⟩ : ∃ ν : ℕ → Measure (E × Dir E), ν = fun j => (law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E)) :=
    ⟨_, rfl⟩
  have ν0 : ν 0 = μ.prod (unif E) := by rw [hν]; rfl
  have νs : ∀ j, ν (j + 1) = law (stepK h σ d κ 0 K) (NL E) (ν j) := fun j => by
    rw [hν]; exact Function.iterate_succ_apply' _ _ _
  have pν : ∀ j, IsProbabilityMeasure (ν j) := fun j => by
    rw [hν]; exact prob_iter measurable_stepK j
  have M2 : ∀ j, Integrable (fun s => ((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) (ν j) ∧
      ∫ s, (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ∂ν j ≤ C₂ / d ^ 2 := fun j => by
    refine sq_of_lp C20 d0 ?_
    rw [hν]
    exact ((H E K h σ d κ P hs hK (hh.trans l2) ((le_max_left _ _).trans hD) A k hk Λ μ hμ St).2 j).1
  have MX : ∀ j, 1 / d ^ 2 + ∫ s, (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ∂ν j ≤ X := fun j => by
    rw [hX, add_div]; linarith [(M2 j).2]
  -- the means of the cut-off coordinates
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, α = fun j => ∫ s, V2 (obs s) ∂ν j - Rs h := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℝ, β = fun j => ∫ s, V1 (obs s) ∂ν j := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, y = fun j => qp (1 / 2 + lev h a j * (θ ^ 2 / 4)) θ (α j) (β j) := ⟨_, rfl⟩
  have RC : ∀ j, y (j + 1) ≤ (1 - c₀ * h) * y j + h * (A₁ * X ^ 2) := fun j => by
    have := HM E K h σ d κ R NS (hh.trans l4) (Rs h) r1 (r2 σ 0 hs) (ν j) (pν j) (M2 j).1 X (MX j) (lev h a j) (lev h a (j + 1))
      (lev_nonneg h0 ha j) (lev_mono h0 ha j) (lev_le _) (lev_step h0 ha j)
    rw [hy, hα, hβ, hc0]
    simp only [νs]
    exact this
  have it := iter_rec c00 ch (by positivity : 0 ≤ A₁ * X ^ 2) RC
  have eT : A₁ * X ^ 2 / c₀ = (T * X) ^ 2 / 2 := by rw [mul_pow, T2]; ring
  rw [eT] at it
  -- the start of a trajectory
  have mo := measurable_obs (E := E)
  have m1 : Measurable fun s : E × Dir E => V1 (obs s) := contDiff_V1.continuous.measurable.comp mo
  have m2 : Measurable fun s : E × Dir E => V2 (obs s) := contDiff_V2.continuous.measurable.comp mo
  have β0 : β 0 = 0 := by
    rw [hβ]; simp only
    rw [ν0, integral_prod _ (integrable_bdd m1 ⟨4, fun s => (cut_bdd (obs_le s)).1⟩)]
    have e : ∀ x : E, ∫ u : Dir E, V1 (obs (x, u)) ∂unif E = 0 := fun x => by
      have : ∀ u : Dir E, V1 (obs (x, u)) = smoothTransition (4 - ‖x‖ ^ 2) * ⟪(u : E), x⟫ := fun u => by
        rw [real_inner_comm]; rfl
      simp only [this]
      rw [integral_const_mul, CleanSeriesPath.mean_inner, mul_zero]
    simp only [e, integral_zero]
  have y0 : y 0 = α 0 ^ 2 / 2 := by
    rw [hy]; simp only
    rw [lev_zero, β0]; unfold qp; ring
  -- the end of a trajectory
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ρ * |α 0| + T * X := ⟨_, rfl⟩
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have en : ∀ i, |α (k i)| ≤ Z := fun i => by
    have e1 : lev h a (k i) = 1 := lev_one ha (hk i)
    have q := qp_refresh θ (α (k i)) (β (k i))
    have q2 : α (k i) ^ 2 / 2 ≤ y (k i) := by
      rw [hy]; simp only
      rw [e1, one_mul]
      refine le_trans (le_of_eq ?_) q
      unfold qp; ring
    have q3 := it (k i)
    have q4 := mul_le_mul_of_nonneg_right (pow_le c00 ch (hk i)) (by rw [y0]; positivity : 0 ≤ y 0)
    rw [← ρ2, y0] at q4
    refine abs_le_of_sq_le_sq ?_ Z0
    have q5 : 0 ≤ ρ * |α 0| * (T * X) := by positivity
    have q6 : (ρ * |α 0|) ^ 2 = ρ ^ 2 * α 0 ^ 2 := by rw [mul_pow, sq_abs]
    rw [hZ]
    have q7 : (ρ * |α 0| + T * X) ^ 2 = (ρ * |α 0|) ^ 2 + 2 * (ρ * |α 0| * (T * X)) + (T * X) ^ 2 := by ring
    rw [y0] at q3
    rw [q7, q6]; linarith
  -- stationarity
  have V20 : ∀ s : E × Dir E, 0 ≤ V2 (obs s) := fun s =>
    mul_nonneg (smoothTransition.nonneg _) (sq_nonneg ‖s.1‖)
  have lin : ∀ j, ∫⁻ s, ENNReal.ofReal (V2 (‖s.1‖ ^ 2, 0)) ∂ν j = ENNReal.ofReal (Rs h + α j) := fun j => by
    have := pν j
    have e : Rs h + α j = ∫ s, V2 (obs s) ∂ν j := by rw [hα]; ring
    rw [e, ofReal_integral_eq_lintegral_ofReal (integrable_bdd m2 ⟨4, fun s => (cut_bdd (obs_le s)).2⟩) (.of_forall V20)]
    rfl
  have mf : Measurable fun X : E => ENNReal.ofReal (V2 (‖X‖ ^ 2, 0)) :=
    (contDiff_V2.continuous.measurable.comp (by fun_prop : Measurable fun X : E => (‖X‖ ^ 2, (0 : ℝ)))).ennreal_ofReal
  have stt : ENNReal.ofReal (Rs h + α 0) = ∫⁻ i, ENNReal.ofReal (Rs h + α (k i)) ∂Λ := by
    have e1 : ∫⁻ X, ENNReal.ofReal (V2 (‖X‖ ^ 2, 0)) ∂μ = ENNReal.ofReal (Rs h + α 0) := by
      have mg : Measurable fun s : E × Dir E => ENNReal.ofReal (V2 (‖s.1‖ ^ 2, 0)) := mf.comp measurable_fst
      rw [← lin 0, ν0, lintegral_prod _ mg.aemeasurable]
      refine lintegral_congr fun X => ?_
      simp
    rw [← e1, ends_int St mf]
    refine lintegral_congr fun i => ?_
    rw [← lin (k i), hν]
  have α0 : |α 0| ≤ Z := by
    have p0 : 0 ≤ Rs h + α 0 := by
      have : Rs h + α 0 = ∫ s, V2 (obs s) ∂ν 0 := by rw [hα]; ring
      rw [this]; exact integral_nonneg V20
    have rs0 : 0 ≤ Rs h := by have := (abs_le.mp hR4).1; linarith
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : ENNReal.ofReal (Rs h - Z) ≤ ENNReal.ofReal (Rs h + α 0) := by
        rw [stt]
        calc ENNReal.ofReal (Rs h - Z) = ∫⁻ _ : A, ENNReal.ofReal (Rs h - Z) ∂Λ := by simp
          _ ≤ _ := lintegral_mono fun i => ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (en i)).1])
      have := (ENNReal.ofReal_le_ofReal_iff p0).mp this
      linarith
    · have : ENNReal.ofReal (Rs h + α 0) ≤ ENNReal.ofReal (Rs h + Z) := by
        rw [stt]
        exact sup_int fun i => ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (en i)).2])
      have := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp this
      linarith
  have α1 : |α 0| ≤ T * X / (1 - ρ) := by
    rw [le_div_iff₀ ρ1]; rw [hZ] at α0; linarith
  -- all steps
  have all : ∀ j, |α j| ≤ 2 * (B * X) ∧ |β j| ≤ 2 * (B * X) := fun j => by
    have lv := lev_nonneg h0 ha j
    have s0 : 0 ≤ θ ^ 2 / 4 := by positivity
    have q := qp_ge θ0.le θ1 (by linarith [mul_nonneg lv s0] : 1 / 2 ≤ 1 / 2 + lev h a j * (θ ^ 2 / 4)) (α j) (β j)
    have q2 : (α j ^ 2 + β j ^ 2) / 4 ≤ y j := by rw [hy]; exact q
    have q3 := it j
    have q4 : (1 - c₀ * h) ^ j * y 0 ≤ 1 * y 0 :=
      mul_le_mul_of_nonneg_right (pow_le_one₀ (by linarith) (by linarith [mul_pos c00 h0])) (by rw [y0]; positivity)
    have q5 : α 0 ^ 2 ≤ (T * X / (1 - ρ)) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) α1 2
    have q6 : (T * X / (1 - ρ)) ^ 2 + (T * X) ^ 2 ≤ (B * X) ^ 2 := by
      have e : B * X = T * X / (1 - ρ) + T * X := by rw [hB]; ring
      have p : 0 ≤ T * X / (1 - ρ) * (T * X) := by positivity
      rw [e, add_sq]; linarith
    have BX : 0 ≤ B * X := by positivity
    rw [y0] at q3 q4
    have q7 : α j ^ 2 + β j ^ 2 ≤ (2 * (B * X)) ^ 2 := by rw [mul_pow]; linarith [sq_nonneg (B * X)]
    exact ⟨abs_le_of_sq_le_sq (by linarith [sq_nonneg (β j)]) (by positivity),
      abs_le_of_sq_le_sq (by linarith [sq_nonneg (α j)]) (by positivity)⟩
  have eC : (2 * B + 24) * (1 + C₂) / d ^ 2 = 2 * (B * X) + 24 * X := by rw [hX]; ring
  rw [eC]
  have fin : ∀ j, Integrable (fun s : E × Dir E => ‖s.1‖ ^ 2) (ν j) ∧
      |∫ s, ‖s.1‖ ^ 2 ∂ν j - Rs h| ≤ 2 * (B * X) + 24 * X ∧ |∫ s, ⟪s.1, (s.2 : E)⟫ ∂ν j| ≤ 2 * (B * X) + 24 * X := fun j => by
    have := pν j
    obtain ⟨iR, iv, d1, d2⟩ := coord_diff hR4 (M2 j).1
    have i0 : 0 ≤ 1 / d ^ 2 := by positivity
    have MM : 24 * ∫ s, (((obs s).1 - Rs h) ^ 2 + (obs s).2 ^ 2) ∂ν j ≤ 24 * X := by linarith [MX j]
    refine ⟨iR, ?_, ?_⟩
    · have e : ∫ s, ‖s.1‖ ^ 2 ∂ν j - Rs h = (∫ s, (obs s).1 ∂ν j - ∫ s, V2 (obs s) ∂ν j) + α j := by
        rw [hα]; simp only
        have : ∫ s, ‖s.1‖ ^ 2 ∂ν j = ∫ s, (obs s).1 ∂ν j := rfl
        rw [this]; ring
      rw [e]; exact (abs_add_le _ _).trans (by linarith [d1.trans MM, (all j).1])
    · have e : ∫ s, ⟪s.1, (s.2 : E)⟫ ∂ν j = (∫ s, (obs s).2 ∂ν j - ∫ s, V1 (obs s) ∂ν j) + β j := by
        rw [hβ]; simp only
        have : ∫ s, ⟪s.1, (s.2 : E)⟫ ∂ν j = ∫ s, (obs s).2 ∂ν j := rfl
        rw [this]; ring
      rw [e]; exact (abs_add_le _ _).trans (by linarith [d2.trans MM, (all j).2])
  refine ⟨?_, fun j => by have := fin j; rw [hν] at this; exact this⟩
  obtain ⟨f1, f2, -⟩ := fin 0
  rw [ν0] at f1 f2
  have mn : Measurable fun X : E => ‖X‖ ^ 2 := by fun_prop
  have mp : MeasurePreserving (Prod.fst : E × Dir E → E) (μ.prod (unif E)) μ := measurePreserving_fst
  have ie : ∫ s : E × Dir E, ‖s.1‖ ^ 2 ∂μ.prod (unif E) = ∫ X, ‖X‖ ^ 2 ∂μ := by
    rw [← mp.map_eq, integral_map mp.measurable.aemeasurable (by rw [mp.map_eq]; exact mn.aestronglyMeasurable), mp.map_eq]
  rw [ie] at f2
  exact ⟨(mp.integrable_comp mn.aestronglyMeasurable).mp f1, f2⟩

end RTS.StepUCycleAll
