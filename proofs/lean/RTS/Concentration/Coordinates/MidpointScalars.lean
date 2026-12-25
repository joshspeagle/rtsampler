import RTS.Concentration.FullRefreshes.CycleHighDim
import RTS.Concentration.Coordinates.CoordinatesNoFullRefresh

/-!
# The midpoint scalars and one step of a coordinate (paper: `ass:C`(ii),(iii), `lem:apx-coord`(ii))

These are the statements of the paper about the midpoint `y` of a step and about one step of a coordinate, for every law of the
number of steps of a trajectory.

* `limit`: without full refreshes `(|y|²/D, y·u/√D) → (R_σ + h²/4, h/2)` in probability along every sequence of stationary laws.
* `refreshed`: with full refreshes the distance has moments of order `D^{-p/2}` at every step after a refresh.
* `limit_refreshed`: with full refreshes the same limit in probability along every sequence of stationary laws.
* `one_step`, `one_step_refreshed`: `e:coord-step`, uniformly in the stationary law, the noise matrix and the direction.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix Filter Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordMidpoint

open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordProb CoordPath CoordDrift CoordConcentration LimitLinear CoordStable
  CoordStep CoordMoment CoordChain CoordNoisy CoordCycleChain CoordRefreshStep CoordRefreshHigh

/-- Mean distances that tend to zero give convergence in probability. -/
theorem in_prob {S : ℕ → Type} [∀ i, MeasurableSpace (S i)] {μ : ∀ i, Measure (S i)} {X : ∀ i, S i → ℝ}
    (mX : ∀ i, Measurable (X i)) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ᶠ i in atTop, ∫⁻ s, ENNReal.ofReal (X i s) ∂μ i ≤ ENNReal.ofReal (r i)) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun i => μ i {s | η ≤ X i s}) atTop (𝓝 0) := by
  have e0 : ENNReal.ofReal η ≠ 0 := (ENNReal.ofReal_pos.mpr hη).ne'
  have lim : Tendsto (fun i => ENNReal.ofReal (r i) / ENNReal.ofReal η) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const (ENNReal.tendsto_ofReal hr) (Or.inr e0)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim (.of_forall fun _ => bot_le) ?_
  filter_upwards [h] with i hi
  refine le_trans (measure_mono fun s (hs : η ≤ X i s) => ?_)
    ((meas_ge_le_lintegral_div (μ := μ i) (f := fun s => ENNReal.ofReal (X i s)) (ε := ENNReal.ofReal η)
      (ENNReal.measurable_ofReal.comp (mX i)).aemeasurable e0 ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right hi _))
  exact ENNReal.ofReal_le_ofReal hs

section one
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem measurable_mobs (h : ℝ) : Measurable (mobs (E := E) h) := by
  have m1 : Measurable fun s : E × Dir E => mid h s.1 s.2 := by unfold mid; fun_prop
  exact (m1.norm.pow_const 2).prodMk (m1.inner (measurable_subtype_coe.comp measurable_snd))

/-- Moments of the boundary scalars around `(R, 0)` bound those of the midpoint scalars around `(R + h²/4, h/2)`. -/
theorem mid_moment {h R C : ℝ} (h0 : 0 < h) (p : ℕ) {ρ : Measure (E × Dir E)}
    (H : ∫⁻ s, ENNReal.ofReal (dist (obs s) (R, 0) ^ p) ∂ρ ≤ ENNReal.ofReal C) :
    ∫⁻ s, ENNReal.ofReal (dist (mobs h s) (R + h ^ 2 / 4, h / 2) ^ p) ∂ρ ≤ ENNReal.ofReal ((1 + h) ^ p * C) := by
  have h1 : (0 : ℝ) ≤ 1 + h := by linarith
  refine le_trans (lintegral_mono (g := fun s : E × Dir E => ENNReal.ofReal ((1 + h) ^ p) *
    ENNReal.ofReal (dist (obs s) (R, 0) ^ p)) fun s => ?_) ?_
  · beta_reduce
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    have k := mobs_dist h0.le s R 0
    rw [mul_zero, add_zero, zero_add] at k
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg k p)
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_right H _

end one

/-! ### Without full refreshes -/

/-- **`e:midpoint-limit` without full refreshes**: along every sequence of stationary chains with `D → ∞`, with noise matrices
that satisfy `tr K Kᵀ = D` and `‖K‖² ≤ c`, the midpoint scalars converge in probability to `(R_σ + h²/4, h/2)`. -/
theorem limit {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 →
    ∃ R, 0 < R ∧ Fl h σ T (R, 0) = (R, 0) ∧ ∀ (c : ℝ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)]
      [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
      (d κ ν : ℕ → ℝ) (K : ∀ i, E i →L[ℝ] E i) (μ : ∀ i, Measure (E i × Dir (E i))), Chains h σ T c E d κ ν K μ →
      ∀ η : ℝ, 0 < η → Tendsto (fun i => μ i {s | η ≤ dist (mobs h s) (R + h ^ 2 / 4, h / 2)}) atTop (𝓝 0) := by
  obtain ⟨h0, h00, C₀, -, H⟩ := concentrates hγ hr
  refine ⟨h0, h00, fun h σ T S hh => ?_⟩
  obtain ⟨⟨R, R0, fix⟩, H⟩ := H h σ T S hh
  refine ⟨R, R0, fix, ?_⟩
  intro c E _ _ _ _ _ d κ ν K μ C η η0
  obtain ⟨-, -, H⟩ := H R R0 fix
  obtain ⟨-, rat, -⟩ := H c
  obtain ⟨C₁, C10, D₀, H⟩ := rat 1 one_ne_zero
  have l1 : Tendsto (fun i => 1 / d i) atTop (𝓝 0) := by simpa [Pi.inv_def] using C.dim.inv_tendsto_atTop
  have l2 : Tendsto (fun i => |ν i ^ 2 * d i ^ 2 - T|) atTop (𝓝 0) := by
    have := (C.refresh.sub_const T).abs
    simpa using this
  have l3 : Tendsto (fun i => C₁ * (1 / d i + |ν i ^ 2 * d i ^ 2 - T|) ^ 1) atTop (𝓝 0) := by
    have := ((l1.add l2).pow 1).const_mul C₁
    simpa using this
  refine in_prob (fun i => (measurable_mobs h).dist measurable_const) l3 ?_ η0
  filter_upwards [C.dim.eventually_ge_atTop D₀] with i hi
  have := H (E i) (d i) (κ i) (ν i) (K i) (C.par i) (C.nrm i) hi (μ i) (C.prob i) (C.stat i)
  simpa only [pow_one] using this

/-- **`e:coord-step` without full refreshes**: under every stationary law a coordinate makes the step of the limit linear chain
with the inputs `(e·Kζ, e·ξ)`, up to an error that is small in mean square compared with one plus its second moment. -/
theorem one_step {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) : ∃ h0, 0 < h0 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h0 →
    ∃ R, 0 < R ∧ Fl h σ T (R, 0) = (R, 0) ∧ ∀ c ε : ℝ, 0 < ε → ∃ D₀, ∃ δ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E]
      [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ) (K : E →L[ℝ] E),
      Par E h σ T d κ ν → Nrm K c → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
        Stat (stepK h σ d κ ν K) (NL E) μ → ∀ e : E, ‖e‖ = 1 →
          ∫⁻ q, ENNReal.ofReal (‖co d e (stepK h σ d κ ν K q) - (M h σ T R *ᵥ co d e q.1 + N h σ T R 1 *ᵥ inp K e q.2)‖ ^ 2)
            ∂μ.prod (NL E) ≤ ENNReal.ofReal ε * ∫⁻ s, ENNReal.ofReal (‖co d e s‖ ^ 2) ∂μ + ENNReal.ofReal ε := by
  obtain ⟨h0, h00, C₀, -, H⟩ := CoordConcentration.concentration hγ hr
  refine ⟨h0, h00, fun h σ T S hh => ?_⟩
  obtain ⟨R, R0, -, fix, H⟩ := H h σ T S.h0 hh S.hσ S.noise S.hT S.refresh
  refine ⟨R, R0, fix, fun c ε hε => ?_⟩
  obtain ⟨-, mom, -, dev⟩ := H c
  obtain ⟨B1, D1, hB1⟩ := mom 1 one_pos
  obtain ⟨B, hB⟩ : ∃ B, B = 24 * exp 1 * max B1 0 := ⟨_, rfl⟩
  have B0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨η, η0, H2⟩ := err_L2 S.h0 S.hσ S.hT R0 c B0 hε
  obtain ⟨C₁, C10, D2, δ, δ0, hdev⟩ := dev 6 (by norm_num) η η0
  obtain ⟨D3, H2⟩ := H2 C₁ C10
  refine ⟨max D1 (max D2 D3), min η δ, lt_min η0 δ0, ?_⟩
  intro E _ _ _ _ _ d κ ν K P hK hd hν μ hμ hs e he
  have d1 := (le_max_left _ _).trans hd
  have d2 := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have d3 := ((le_max_right _ _).trans (le_max_right _ _)).trans hd
  have four : ∫⁻ s, ENNReal.ofReal ((1 + ‖s.1‖) ^ 4) ∂μ ≤ ENNReal.ofReal B := by
    refine le_trans (lintegral_mono (g := fun s : E × Dir E => ENNReal.ofReal (24 * exp 1) * ENNReal.ofReal (exp (1 * ‖s.1‖)))
      fun s => ?_) ?_
    · beta_reduce
      rw [← ENNReal.ofReal_mul (by positivity), one_mul]
      exact ENNReal.ofReal_le_ofReal (four_le_exp (norm_nonneg _))
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hB, ENNReal.ofReal_mul (p := 24 * exp 1) (by positivity)]
      exact mul_le_mul_right ((hB1 E d κ ν K P hK d1 μ hμ hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) _
  have := H2 E d κ ν K P hK d3 (hν.trans (min_le_left _ _)) μ hμ four
    (hdev E d κ ν K P hK d2 (hν.trans (min_le_right _ _)) μ hμ hs) e he
  simpa only [er, lin_eq] using this

/-! ### With full refreshes -/

/-- The rate of `CoordCycleConc.refreshed` for every law of the number of steps. -/
theorem rate_any {γn a b : ℝ} (hγ : 0 < γn) (ha : 0 < a) (hb : 0 ≤ b) : ∃ h0, 0 < h0 ∧ ∀ h σ : ℝ, 0 < h → h ≤ h0 → 0 < σ →
    σ ^ 2 * h = 2 * γn → ∃ R, 0 < R ∧ Fl h σ 0 (R, 0) = (R, 0) ∧ ∀ c : ℝ, ∀ p : ℕ, p ≠ 0 → ∀ J : ℕ, ∃ Cp, 0 ≤ Cp ∧ ∃ D₀,
      ∀ (A : Type) [MeasurableSpace A] (k : A → ℕ), Measurable k → (∀ i, a ≤ k i * h) → (∀ i, k i * h ≤ b) →
      ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c →
        D₀ ≤ d → ∀ μ : Measure E, IsProbabilityMeasure μ → Stat (cycK h σ d κ K k) (cycN Λ E) μ → ∀ j ≤ J,
          ∫⁻ s, ENNReal.ofReal (dist (obs s) (R, 0) ^ p) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))) ≤
            ENNReal.ofReal (Cp * (1 / d) ^ p) := by
  obtain ⟨h0, h00, C₀, -, H⟩ := CoordCycleConc.refreshed hγ ha hb
  refine ⟨h0, h00, fun h σ hh hh0 hσ hn => ?_⟩
  obtain ⟨R, R0, -, fix, H⟩ := H h σ hh hh0 hσ hn
  refine ⟨R, R0, fix, fun c p hp J => ?_⟩
  haveI : Finite (Steps h a b) := finite_steps hh
  haveI : Fintype (Steps h a b) := Fintype.ofFinite _
  by_cases hne : Nonempty (Steps h a b)
  · obtain ⟨Cp, C0, D₀, H⟩ := (H (Steps h a b) Subtype.val (fun i => i.2.1) (fun i => i.2.2) c).2 p hp J
    refine ⟨Cp, C0, D₀, ?_⟩
    intro A _ k mk ka kb Λ _ E _ _ _ _ _ d κ K P hK hd μ hμ hs
    haveI := nontriv P
    haveI : IsProbabilityMeasure (Λ.map (idx ka kb)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_idx mk ka kb).aemeasurable).mpr inferInstance
    exact (H E d κ K P hK hd (Λ.map (idx ka kb)) μ hμ ((stat_idx mk ka kb).mpr hs)).2
  · refine ⟨0, le_rfl, 0, ?_⟩
    intro A _ k _ ka kb Λ _
    haveI : Nonempty A := Λ.nonempty_of_neZero
    exact absurd ⟨idx ka kb (Classical.arbitrary A)⟩ hne

/-- **`ass:C`(ii),(iii) with full refreshes**, in the words of the paper. For `h ≤ h₀(γₙ, a, b)` and `σ² h = 2 γₙ`, under every
stationary law of the trajectory ends, for every law of the number `k` of steps with `a ≤ k h ≤ b` and every noise matrix with
`tr K Kᵀ = D` and `‖K‖² ≤ c`, the distance of the midpoint scalars from `(R_σ + h²/4, h/2)` has a `p`-th moment of at most
`C D^{-p/2}` at the steps `j ≤ J` after a refresh. The constants do not depend on the dimension, the laws or the noise matrix.
-/
theorem refreshed {γn a b : ℝ} (hγ : 0 < γn) (ha : 0 < a) (hb : 0 ≤ b) : ∃ h0, 0 < h0 ∧ ∀ h σ : ℝ, 0 < h → h ≤ h0 → 0 < σ →
    σ ^ 2 * h = 2 * γn → ∃ R, 0 < R ∧ Fl h σ 0 (R, 0) = (R, 0) ∧ ∀ c : ℝ, ∀ p : ℕ, p ≠ 0 → ∀ J : ℕ, ∃ Cp, 0 ≤ Cp ∧ ∃ D₀,
      ∀ (A : Type) [MeasurableSpace A] (k : A → ℕ), Measurable k → (∀ i, a ≤ k i * h) → (∀ i, k i * h ≤ b) →
      ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c →
        D₀ ≤ d → ∀ μ : Measure E, IsProbabilityMeasure μ → Stat (cycK h σ d κ K k) (cycN Λ E) μ → ∀ j ≤ J,
          ∫⁻ s, ENNReal.ofReal (dist (mobs h s) (R + h ^ 2 / 4, h / 2) ^ p)
            ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))) ≤ ENNReal.ofReal (Cp * (1 / d) ^ p) := by
  obtain ⟨h0, h00, H⟩ := rate_any hγ ha hb
  refine ⟨h0, h00, fun h σ hh hh0 hσ hn => ?_⟩
  obtain ⟨R, R0, fix, H⟩ := H h σ hh hh0 hσ hn
  refine ⟨R, R0, fix, fun c p hp J => ?_⟩
  obtain ⟨Cp, C0, D₀, H⟩ := H c p hp J
  refine ⟨(1 + h) ^ p * Cp, by positivity, D₀, ?_⟩
  intro A _ k mk ka kb Λ _ E _ _ _ _ _ d κ K P hK hd μ hμ hs j hj
  rw [mul_assoc]
  exact mid_moment hh p (H A k mk ka kb Λ E d κ K P hK hd μ hμ hs j hj)

/-- **`e:midpoint-limit` with full refreshes**: along every sequence of stationary chains with `D → ∞` the midpoint scalars at
every fixed step `j` after a refresh converge in probability to `(R_σ + h²/4, h/2)`. -/
theorem limit_refreshed {γn a b : ℝ} (hγ : 0 < γn) (ha : 0 < a) (hb : 0 ≤ b) : ∃ h0, 0 < h0 ∧ ∀ h σ : ℝ, 0 < h → h ≤ h0 →
    0 < σ → σ ^ 2 * h = 2 * γn → ∃ R, 0 < R ∧ Fl h σ 0 (R, 0) = (R, 0) ∧ ∀ (A : Type) [MeasurableSpace A] (k : A → ℕ),
      Measurable k → (∀ i, a ≤ k i * h) → (∀ i, k i * h ≤ b) → ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (c : ℝ)
      (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
      [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ : ℕ → ℝ) (K : ∀ i, E i →L[ℝ] E i) (μ : ∀ i, Measure (E i)),
      (∀ i, IsProbabilityMeasure (μ i)) → ChainsR h σ c k Λ E d κ K μ → ∀ (j : ℕ) (η : ℝ), 0 < η →
        Tendsto (fun i => ((law (stepK h σ (d i) (κ i) 0 (K i)) (NL (E i)))^[j] ((μ i).prod (unif (E i))))
          {s | η ≤ dist (mobs h s) (R + h ^ 2 / 4, h / 2)}) atTop (𝓝 0) := by
  obtain ⟨h0, h00, H⟩ := refreshed hγ ha hb
  refine ⟨h0, h00, fun h σ hh hh0 hσ hn => ?_⟩
  obtain ⟨R, R0, fix, H⟩ := H h σ hh hh0 hσ hn
  refine ⟨R, R0, fix, ?_⟩
  intro A _ k mk ka kb Λ _ c E _ _ _ _ _ d κ K μ hμ C j η η0
  obtain ⟨C₁, C10, D₀, H⟩ := H c 1 one_ne_zero j
  have l1 : Tendsto (fun i => C₁ * (1 / d i) ^ 1) atTop (𝓝 0) := by
    have : Tendsto (fun i => 1 / d i) atTop (𝓝 0) := by simpa [Pi.inv_def] using C.lim.inv_tendsto_atTop
    simpa using this.const_mul C₁
  refine in_prob (fun i => (measurable_mobs h).dist measurable_const) l1 ?_ η0
  filter_upwards [C.lim.eventually_ge_atTop D₀] with i hi
  have := H A k mk ka kb Λ (E i) (d i) (κ i) (K i) (C.par i) (C.nrm i) hi (μ i) (hμ i) (C.stat i) j le_rfl
  simpa only [pow_one] using this

/-- **`e:coord-step` with full refreshes**, at the steps `j ≤ J` after a refresh. -/
theorem one_step_refreshed {γn a b : ℝ} (hγ : 0 < γn) (ha : 0 < a) (hb : 0 ≤ b) : ∃ h0, 0 < h0 ∧ ∀ h σ : ℝ, 0 < h → h ≤ h0 →
    0 < σ → σ ^ 2 * h = 2 * γn → ∃ R, 0 < R ∧ Fl h σ 0 (R, 0) = (R, 0) ∧ ∀ c ε : ℝ, 0 < ε → ∀ J : ℕ, ∃ D₀,
      ∀ (A : Type) [MeasurableSpace A] (k : A → ℕ), Measurable k → (∀ i, a ≤ k i * h) → (∀ i, k i * h ≤ b) →
      ∀ (Λ : Measure A) [IsProbabilityMeasure Λ] (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ : ℝ) (K : E →L[ℝ] E), Par E h σ 0 d κ 0 → Nrm K c →
        D₀ ≤ d → ∀ μ : Measure E, IsProbabilityMeasure μ → Stat (cycK h σ d κ K k) (cycN Λ E) μ → ∀ j ≤ J, ∀ e : E, ‖e‖ = 1 →
          ∫⁻ q, ENNReal.ofReal (‖co d e (stepK h σ d κ 0 K q) - (M h σ 0 R *ᵥ co d e q.1 + N h σ 0 R 1 *ᵥ inp K e q.2)‖ ^ 2)
            ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))).prod (NL E) ≤
            ENNReal.ofReal ε * ∫⁻ s, ENNReal.ofReal (‖co d e s‖ ^ 2) ∂((law (stepK h σ d κ 0 K) (NL E))^[j] (μ.prod (unif E))) +
              ENNReal.ofReal ε := by
  obtain ⟨h0, h00, H⟩ := rate_any hγ ha hb
  refine ⟨h0, h00, fun h σ hh hh0 hσ hn => ?_⟩
  obtain ⟨R, R0, fix, H⟩ := H h σ hh hh0 hσ hn
  refine ⟨R, R0, fix, fun c ε hε J => ?_⟩
  obtain ⟨C₂, C20, D2, H2⟩ := H c 2 two_ne_zero J
  obtain ⟨C₆, C60, D6, H6⟩ := H c 6 (by norm_num) J
  have B0 : 0 ≤ 8 * (1 + 2 * R ^ 2) + 16 * C₂ := by positivity
  obtain ⟨D₀, H3⟩ := er_step hh hσ R0 c B0 C60 hε
  refine ⟨max D₀ (max D2 D6), ?_⟩
  intro A _ k mk ka kb Λ _ E _ _ _ _ _ d κ K P hK hd μ hμ hs j hj e he
  haveI := nontriv P
  have near := near_of P R0 C20 (H2 A k mk ka kb Λ E d κ K P hK (((le_max_left _ _).trans (le_max_right _ _)).trans hd) μ hμ hs)
    (H6 A k mk ka kb Λ E d κ K P hK (((le_max_right _ _).trans (le_max_right _ _)).trans hd) μ hμ hs)
  have := H3 E d κ K P hK ((le_max_left _ _).trans hd) _ (prob_iter measurable_stepK j) (near.mom j hj) (near.dev j hj) e he
  simpa only [er, lin_eq] using this

end RTS.CoordMidpoint
