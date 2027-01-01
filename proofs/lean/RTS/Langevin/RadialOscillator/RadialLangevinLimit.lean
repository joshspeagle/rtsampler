import RTS.Langevin.RadialOscillator.RadialFluctuationsHighDim
import RTS.Langevin.RadialOscillator.OscillatorAutocorrelation
import RTS.Concentration.FixedStep.ConcentrationSequences

/-!
# The radial fluctuations in the Langevin limit (paper: `res:radial`)

The order of limits is `D → ∞` at fixed step, then `h → 0` at fixed friction. The noise is `σ² h = 2 γₙ` and the partial
refresh has a factor `1/√(1 + T)` that is `1 - γᵣ h` up to `(3/2) (γᵣ h)²` (`Adm`).

* `radial`: for `h ≤ h₀` and `D → ∞`, the pair `((|x|² - E|x|²)/√D, x·u)` of the stationary chain converges, at any finite set of
  steps, to a stationary linear chain with normal noise, and the autocorrelations of `|x|²` converge to those of its first
  component. For `h → 0` the covariance of the limit chain tends to `diag (2, 1)`, `h` times its autocorrelation time tends to
  `γ = γₙ + γᵣ`, the cost in datum-gradients tends to `σ₁² γ / (2 γₙ)`, and the chain at the steps `⌊τ/h⌋` converges to the
  stationary damped oscillator `ϱ' = 2 w`, `w' = -ϱ - γ w + √(2 γ) B'`.
* The autocorrelation time of the oscillator itself is `RadiusOscTimes.osc_time`.
* `exists_chains`: such sequences of stationary chains exist.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.RadiusRadial

open Sampler NoisyStep StepMoments StepDrift LimitLinear RadiusOscLaw RadiusLinPath RadiusOscDim RadiusOscSmall RadiusOscEq
  RadiusOscFdd
open NfxConc (Seq)

/-- Parameters of the friction scaling at the step `h`. The refresh factor is `1 - γᵣ h` up to `(3/2) (γᵣ h)²`. -/
structure Adm (γn γr h σ T : ℝ) : Prop where
  h0 : 0 < h
  s0 : 0 < σ
  noise : σ ^ 2 * h = 2 * γn
  T0 : 0 ≤ T
  refresh : RefreshFactor.Near γr h T

/-- Admissible parameters exist for every small step, with the factor `1 - γᵣ h`. -/
theorem exists_adm {γn γr h : ℝ} (hn : 0 < γn) (hr : 0 ≤ γr) (h0 : 0 < h) (h1 : γr * h < 1) : ∃ σ T, Adm γn γr h σ T ∧ rf T = 1 - γr * h := by
  have p : 0 < 1 - γr * h := by linarith
  have q : 1 - γr * h ≤ 1 := by linarith [mul_nonneg hr h0.le]
  have e : rf (1 / (1 - γr * h) ^ 2 - 1) = 1 - γr * h := by
    rw [rf, add_sub_cancel, sqrt_div zero_le_one, sqrt_one, sqrt_sq p.le, one_div_one_div]
  refine ⟨√(2 * γn / h), 1 / (1 - γr * h) ^ 2 - 1, ⟨h0, by positivity, ?_, ?_, .of_eq e⟩, e⟩
  · rw [sq_sqrt (by positivity)]; field_simp
  · rw [sub_nonneg, le_div_iff₀ (by positivity), one_mul]
    exact pow_le_one₀ p.le q

/-- `b bᵀ` is the covariance of a stationary law of the limit chain. -/
def St (h σ T R : ℝ) {r : ℕ} (b : Matrix (Fin 2) (Fin r) ℝ) : Prop :=
  JJ h σ T R * (b * bᵀ) * (JJ h σ T R)ᵀ + NN h σ T R * (NN h σ T R)ᵀ = b * bᵀ

/-- A property that holds eventually along every sequence of steps `h → 0` holds for all small steps. -/
theorem small_of_seq {A P : ℝ → ℝ → ℝ → Prop} (pos : ∀ h σ T, A h σ T → 0 < h)
    (H : ∀ h σ T : ℕ → ℝ, (∀ j, A (h j) (σ j) (T j)) → Tendsto h atTop (𝓝 0) → ∀ᶠ j in atTop, P (h j) (σ j) (T j)) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h σ T, A h σ T → h ≤ h₀ → P h σ T := by
  by_contra hc
  push Not at hc
  have c : ∀ j : ℕ, ∃ h σ T, A h σ T ∧ h ≤ 1 / ((j : ℝ) + 1) ∧ ¬ P h σ T := fun j => hc _ (by positivity)
  choose h σ T a b c using c
  have l : Tendsto h atTop (𝓝 0) := squeeze_zero (fun j => (pos _ _ _ (a j)).le) b tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j, hj⟩ := (H h σ T a l).exists
  exact c j hj

variable {γn γr : ℝ}

/-- Sequences of admissible parameters are in the friction scaling of the Langevin limit. -/
theorem regime {Rs : ℝ → ℝ} {C₀ h₁ : ℝ} (hR : ∀ h, 0 < h → h ≤ h₁ → 0 < Rs h ∧ |Rs h - 1| ≤ C₀ * h) {h σ T : ℕ → ℝ}
    (a : ∀ j, Adm γn γr (h j) (σ j) (T j)) (hh : ∀ j, h j ≤ h₁) (l : Tendsto h atTop (𝓝 0)) :
    LimitLinear.Regime γn γr h σ T fun j => Rs (h j) where
  h_pos j := (a j).h0
  h_lim := l
  s_pos j := (a j).s0
  noise j := (a j).noise
  T_nonneg j := (a j).T0
  refresh := RefreshFactor.Near.tendsto (fun j => (a j).h0) l fun j => (a j).refresh
  R_pos j := (hR _ (a j).h0 (hh j)).1
  R_lim := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun j => norm_nonneg _) (fun j => (hR _ (a j).h0 (hh j)).2) ?_)
    simpa using l.const_mul C₀

/-- For small steps the limit chain is stable and has a stationary law with a nondegenerate first component. -/
theorem fixed_ok (hγ : 0 < γn + γr) {Rs : ℝ → ℝ} {C₀ h₁ : ℝ} (h10 : 0 < h₁)
    (hR : ∀ h, 0 < h → h ≤ h₁ → 0 < Rs h ∧ |Rs h - 1| ≤ C₀ * h) :
    ∃ h₀ : ℝ, 0 < h₀ ∧ h₀ ≤ h₁ ∧ ∀ h σ T, Adm γn γr h σ T → h ≤ h₀ →
      (∀ i j, Tendsto (fun k => (JJ h σ T (Rs h) ^ k) i j) atTop (𝓝 0)) ∧
        ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St h σ T (Rs h) b ∧ 0 < (b * bᵀ) 0 0 := by
  obtain ⟨h₂, h20, H2⟩ := small_of_seq (A := fun h σ T => Adm γn γr h σ T ∧ h ≤ h₁)
    (P := fun h σ T => ∀ z ∈ spectrum ℂ ((JJ h σ T (Rs h)).map ((↑) : ℝ → ℂ)), ‖z‖ < 1) (fun h σ T a => a.1.h0)
    fun h σ T a l => stable_small (regime hR (fun j => (a j).1) (fun j => (a j).2) l) hγ
  obtain ⟨h₃, h30, H3⟩ := small_of_seq (A := fun h σ T => Adm γn γr h σ T ∧ h ≤ min h₁ h₂)
    (P := fun h σ T => ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St h σ T (Rs h) b ∧ 0 < (b * bᵀ) 0 0) (fun h σ T a => a.1.h0)
    fun h σ T a l => by
      have a1 := fun j => (a j).1
      have e1 : ∀ j, h j ≤ h₁ := fun j => (a j).2.trans (min_le_left _ _)
      have ex : ∀ j, ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St (h j) (σ j) (T j) (Rs (h j)) b := fun j =>
        LinChainLimit.exists_stationary (H2 _ _ _ ⟨a1 j, e1 j⟩ ((a j).2.trans (min_le_right _ _))) _
      choose r b hb using ex
      have lS := S_lim (regime hR a1 e1 l) hγ (S := fun j => b j * (b j)ᵀ)
          (fun j => by rw [transpose_mul, transpose_transpose]) hb
      have l0 : Tendsto (fun j => (b j * (b j)ᵀ) 0 0) atTop (𝓝 2) := by simpa using LinChainLimit.entry lS 0 0
      exact (l0.eventually_const_lt two_pos).mono fun j hj => ⟨r j, b j, hb j, hj⟩
  refine ⟨min h₃ (min h₁ h₂), by positivity, (min_le_right _ _).trans (min_le_left _ _), fun h σ T a hh => ?_⟩
  have e3 : h ≤ h₃ := hh.trans (min_le_left _ _)
  have e12 : h ≤ min h₁ h₂ := hh.trans (min_le_right _ _)
  exact ⟨LinChainLimit.pow_entry (H2 h σ T ⟨a, e12.trans (min_le_left _ _)⟩ (e12.trans (min_le_right _ _))),
      H3 h σ T ⟨a, e12⟩ e3⟩

/-- `√D` and `D/(D-1)`. -/
noncomputable def dm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ := √(Module.finrank ℝ E : ℝ)
noncomputable def kp (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 1)

theorem dm_sq (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : dm E ^ 2 = Module.finrank ℝ E :=
    sq_sqrt (Nat.cast_nonneg _)

/-- The concentration theorem gives the hypotheses of the fixed step limit, from some index on. -/
theorem core (hn : 0 < γn) (hr : 0 ≤ γr) : ∃ (h₁ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₁ ∧
    (∀ h, 0 < h → h ≤ h₁ → 0 < Rs h ∧ |Rs h - 1| ≤ C₀ * h) ∧ ∀ h σ T, Adm γn γr h σ T → h ≤ h₁ →
      ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
        [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i)))
        [∀ i, IsProbabilityMeasure (μ i)], Seq h σ T E ν μ → ∃ N,
            HDim h σ T (Rs h) (fun i => E (i + N)) (fun i => dm (E (i + N)))
          (fun i => kp (E (i + N))) (fun i => ν (i + N)) fun i => μ (i + N) := by
  obtain ⟨h₀, D₀, C₀, Rs, h00, h01, C00, HR, -, HP, C, C1, HM⟩ := StepUUniform.uniform_one hn (Γ := γr + 1) (by linarith)
  obtain ⟨C4, C40, H4⟩ := HP 4 (by norm_num)
  refine ⟨min h₀ (1 / (2 * (C₀ + 1))), C₀, Rs, by positivity, fun h a b => ?_, ?_⟩
  · have e := (HR h a (b.trans (min_le_left _ _))).1
    have k : C₀ * h ≤ 1 / 2 := by
      calc C₀ * h ≤ (C₀ + 1) * (1 / (2 * (C₀ + 1))) := by
            gcongr
            · linarith
            · exact b.trans (min_le_right _ _)
        _ = 1 / 2 := by field_simp
    exact ⟨by linarith [(abs_le.mp e).1], e⟩
  · intro h σ T a hh E _ _ _ _ _ ν μ _ S
    have hh0 : h ≤ h₀ := hh.trans (min_le_left _ _)
    have fin : Tendsto (fun i => (Module.finrank ℝ (E i) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp S.dim
    have l1 : Tendsto (fun i => 1 / √(1 + ν i ^ 2 * (Module.finrank ℝ (E i) : ℝ))) atTop (𝓝 (1 / √(1 + T))) := by
      have h1 : √(1 + T) ≠ 0 := (sqrt_pos.mpr (by linarith [a.T0])).ne'
      have a1 : ContinuousAt (fun x : ℝ => √(1 + x)) T := by fun_prop
      have c : ContinuousAt (fun x : ℝ => 1 / √(1 + x)) T := continuousAt_const.div a1 h1
      exact c.tendsto.comp S.refr
    have ev : ∀ᶠ i in atTop, 16 ≤ Module.finrank ℝ (E i) ∧ |ν i ^ 2 * (Module.finrank ℝ (E i) : ℝ) - T| ≤ 1 ∧
        1 - (γr + 1) * h ≤ 1 / √(1 + ν i ^ 2 * (Module.finrank ℝ (E i) : ℝ)) ∧ D₀ ≤ (Module.finrank ℝ (E i) : ℝ) ∧
        Stationary h σ (dm (E i)) (kp (E i)) (ν i) (μ i) := by
      filter_upwards [S.dim.eventually_ge_atTop 16, Metric.tendsto_nhds.mp S.refr 1 one_pos,
        l1.eventually_const_lt (show 1 - (γr + 1) * h < 1 / √(1 + T) by linarith [a.h0, a.refresh.1]), fin.eventually_ge_atTop D₀, S.law]
        with i h1 h2 h3 h4 h5
      exact ⟨h1, by rw [← Real.dist_eq]; exact h2.le, h3.le, h4, h5.2⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp ev
    have g := fun i => hN (i + N) (Nat.le_add_left N i)
    have P := fun i => NfxConc.par (E := E (i + N)) a.h0 a.s0 a.T0 (g i).1 (S.nonneg (i + N)) (g i).2.1
    have Rg : ∀ i, DstarState.Reg (E (i + N)) γn (γr + 1) h σ (dm (E (i + N))) (kp (E (i + N))) (ν (i + N)) := fun i => by
      have p := P i
      exact ⟨⟨p.h0, p.hσ, by positivity, p.hd, p.hD, p.h16, p.hκ, p.hν, by simp⟩, a.noise, by rw [dm_sq]; exact (g i).2.2.1⟩
    have dD : ∀ i, D₀ ≤ dm (E (i + N)) ^ 2 := fun i => by rw [dm_sq]; exact (g i).2.2.2.1
    have sh := tendsto_add_atTop_nat N
    have k0 : 0 < Rs h := by
      have e := (HR h a.h0 hh0).1
      have k : C₀ * h ≤ 1 / 2 := by
        calc C₀ * h ≤ (C₀ + 1) * (1 / (2 * (C₀ + 1))) := by
              gcongr
              · exact a.h0.le
              · linarith
              · exact hh.trans (min_le_right _ _)
          _ = 1 / 2 := by field_simp
      linarith [(abs_le.mp e).1]
    exact ⟨N, {
      R0 := k0
      fix := (HR h a.h0 hh0).2 σ T a.noise
      par := P
      dim := (tendsto_sqrt_atTop.comp fin).comp sh
      refr := by simp only [dm_sq]; exact S.refr.comp sh
      stat := fun i => (g i).2.2.2.2
      mom := ⟨C4, C40, .of_forall fun i => by
        have k := (H4 (E (i + N)) h σ _ _ _ (Rg i) hh0 (dD i) (μ (i + N)) inferInstance (g i).2.2.2.2).1
        simpa only [Real.rpow_ofNat] using k⟩
      int := .of_forall fun i => (HM (E (i + N)) h σ _ _ _ (Rg i) hh0 (dD i) (μ (i + N)) inferInstance (g i).2.2.2.2).1
      mean := ⟨C, C1, .of_forall fun i => (HM (E (i + N)) h σ _ _ _ (Rg i) hh0 (dD i) (μ (i + N)) inferInstance
          (g i).2.2.2.2).2.1⟩ }⟩

/-- **The radial fluctuations in the Langevin limit** (`res:radial`). -/
theorem radial (hn : 0 < γn) (hr : 0 ≤ γr) : ∃ (h₀ C₀ : ℝ) (Rs : ℝ → ℝ), 0 < h₀ ∧ (∀ h, 0 < h → h ≤ h₀ → |Rs h - 1| ≤ C₀ * h) ∧
    -- `D → ∞` at fixed step
    (∀ h σ T, Adm γn γr h σ T → h ≤ h₀ → ∃ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St h σ T (Rs h) b ∧ 0 < (b * bᵀ) 0 0 ∧
      ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
        [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i)))
        [∀ i, IsProbabilityMeasure (μ i)], Seq h σ T E ν μ →
        (∀ {m : ℕ} (k : Fin m → ℕ), Tendsto (fun i => radAt h σ (dm (E i)) (kp (E i)) (ν i) (∫ s, ‖s.1‖ ^ 2 ∂μ i) (μ i) k) atTop
          (𝓝 (atS (JJ h σ T (Rs h)) (NN h σ T (Rs h)) b k))) ∧
        ∀ n, Tendsto (fun i => radCorr h σ (dm (E i)) (kp (E i)) (ν i) (μ i) n) atTop (𝓝 (rho (JJ h σ T (Rs h)) (b * bᵀ) n))) ∧
    -- `h → 0` at fixed friction
    ∀ (h σ T : ℕ → ℝ) (r : ℕ → ℕ) (b : ∀ j, Matrix (Fin 2) (Fin (r j)) ℝ), (∀ j, Adm γn γr (h j) (σ j) (T j)) → (∀ j, h j ≤ h₀) →
      Tendsto h atTop (𝓝 0) → (∀ j, St (h j) (σ j) (T j) (Rs (h j)) (b j)) →
      Tendsto (fun j => b j * (b j)ᵀ) atTop (𝓝 !![2, 0; 0, 1]) ∧
      Tendsto (fun j => h j * (2 * ∑' n, rho (JJ (h j) (σ j) (T j) (Rs (h j))) (b j * (b j)ᵀ) n - 1)) atTop (𝓝 (γn + γr)) ∧
      (∀ s : ℝ, Tendsto (fun j => s / σ j ^ 2 * (2 * ∑' n, rho (JJ (h j) (σ j) (T j) (Rs (h j))) (b j * (b j)ᵀ) n - 1)) atTop
        (𝓝 (s * (γn + γr) / (2 * γn)))) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
        ∀ Y : (Fin 2 → ℝ) → Ω → ℝ → Fin 2 → ℝ, IsOsc (γn + γr) B P Y → ∀ {m : ℕ} (τ : Fin m → ℝ), (∀ q, 0 ≤ τ q) →
          Tendsto (fun j => atS (JJ (h j) (σ j) (T j) (Rs (h j))) (NN (h j) (σ j) (T j) (Rs (h j))) (b j) fun q =>
              ⌊τ q / h j⌋₊) atTop
            (𝓝 (oscAt Y P τ)) := by
  have hγ : 0 < γn + γr := by linarith
  obtain ⟨h₁, C₀, Rs, h10, HR, HC⟩ := core hn hr
  obtain ⟨h₀, h00, h01, HF⟩ := fixed_ok hγ h10 HR
  refine ⟨h₀, C₀, Rs, h00, fun h a b => (HR h a (b.trans h01)).2, fun h σ T a hh => ?_, fun h σ T r b a hh l st => ?_⟩
  · obtain ⟨hA, r, b, st, pos⟩ := HF h σ T a hh
    refine ⟨r, b, st, pos, fun E _ _ _ _ _ ν μ _ S => ?_⟩
    obtain ⟨N, c⟩ := HC h σ T a (hh.trans h01) E ν μ S
    refine ⟨fun k => ?_, fun n => ?_⟩
    · exact (tendsto_add_atTop_iff_nat (f := fun i => radAt h σ (dm (E i)) (kp (E i)) (ν i) (∫ s, ‖s.1‖ ^ 2 ∂μ i) (μ i) k) N).mp
        (fixed_step c hA st k)
    · exact (tendsto_add_atTop_iff_nat (f := fun i => radCorr h σ (dm (E i)) (kp (E i)) (ν i) (μ i) n) N).mp
        (fixed_corr c hA st pos n)
  · have H := regime HR a (fun j => (hh j).trans h01) l
    have sy : ∀ j, (b j * (b j)ᵀ)ᵀ = b j * (b j)ᵀ := fun j => by rw [transpose_mul, transpose_transpose]
    have t := time_lim H hγ sy st
    refine ⟨S_lim H hγ sy st, t, fun s => ?_, fun P _ B hB Y hY m τ hτ => lin_limit H hγ hB hY st hτ⟩
    have k := t.const_mul (s / (2 * γn))
    rw [show s / (2 * γn) * (γn + γr) = s * (γn + γr) / (2 * γn) by ring] at k
    refine k.congr fun j => ?_
    have h1 := (a j).noise
    have h2 := (a j).h0.ne'
    have h3 := (a j).s0.ne'
    rw [← h1]
    field_simp

/-- **Such sequences of stationary chains exist**, for every step, noise level and refresh level. -/
theorem exists_chains {h σ T : ℝ} (h0 : 0 < h) (hσ : 0 < σ) (hT : 0 ≤ T) : ∃ (N : ℕ) (ν : ℕ → ℝ)
    (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + N)) × Dir (EuclideanSpace ℝ (Fin (n + N))))),
        (∀ n, IsProbabilityMeasure (μ n)) ∧
      Seq h σ T (fun n => EuclideanSpace ℝ (Fin (n + N))) ν μ ∧ ∀ n, Existence.Inv (μ n) := by
  obtain ⟨ν, μ, S, hI⟩ := NfxConc.exists_seq h0 hσ hT
  obtain ⟨N, hN⟩ := eventually_atTop.mp (S.law.and hI)
  have g := fun i => hN (i + N) (Nat.le_add_left N i)
  have sh := tendsto_add_atTop_nat N
  exact ⟨N, fun n => ν (n + N), fun n => μ (n + N), fun n => (g n).1.1, ⟨S.dim.comp sh, fun n => S.nonneg _, S.refr.comp sh,
    .of_forall fun n => (g n).1⟩, fun n => (g n).2⟩

end RTS.RadiusRadial
