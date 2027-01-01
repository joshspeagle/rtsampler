import RTS.Adjusted.OffShell.AdjustedChainFromMode

/-!
# The adjusted chain with a random choice of the scheme (paper: `prop:off-shell`(iii), (v))

A trajectory draws the compositions `ω` of its `K` steps from a law `Ξ`, independently of the state.

* `pos`: one iteration of the adjusted ray tracer with a full refresh, seen in the position. `stay_pow`: it stays at `x` for `n`
  iterations with probability at least `(1 - a)ⁿ`, where `a` is the acceptance rate from `x`.
* `first`: the first iteration from the mode ends at distance `K h`.
* `formula`, `low`, `high`: the acceptance rate for independent choices is `min 1 (exp (-h² κ)) + o(1)` with
  `κ = β̄ (r² - m(θ)) ≠ 0`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelChain

open Sampler FlowSteps ShadowThm ShadowDensity ShadowGauss MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign ShelRand ShelList ShelJoint
open GaussianStart (L0)

/-! ### Measurability -/

section pairing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type*} [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J] {l : J → List Sub} {K : ℕ}

theorem meas_st (h : ℝ) : Measurable fun p : Phase E × (Fin K → J) => st (fld (scr (L0 : E → ℝ))) ((steps l p.2).map (scale h)) p.1 :=
  measurable_from_prod_countable_left fun ω => (cont_word (steps l ω) continuous_const continuous_id).1.measurable

theorem meas_enW (h : ℝ) : Measurable fun p : Phase E × (Fin K → J) => en (L0 : E → ℝ) ((steps l p.2).map (scale h)) p.1 :=
  measurable_from_prod_countable_left fun ω => (cont_en (steps l ω) continuous_const continuous_id).measurable

end pairing

/-! ### One trajectory -/

section chain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {J : Type*} [Finite J] [MeasurableSpace J] [MeasurableSingletonClass J] (l : J → List Sub) (K : ℕ)

/-- The acceptance probability from `x` with the velocity `u` and the choices `ω`. -/
noncomputable def ac (h : ℝ) (p : E × (Dir E × (Fin K → J))) : ℝ≥0∞ := ShelLim.acc ((steps l p.2.2).map (scale h)) (p.1, p.2.1)

/-- The end of the trajectory. -/
noncomputable def fin (h : ℝ) (p : E × (Dir E × (Fin K → J))) : E :=
  (st (fld (scr (L0 : E → ℝ))) ((steps l p.2.2).map (scale h)) (p.1, p.2.1)).1

theorem meas_ac (h : ℝ) : Measurable (ac (E := E) l K h) := by
  have c : Measurable fun p : E × (Dir E × (Fin K → J)) => (((p.1, p.2.1), p.2.2) : Phase E × (Fin K → J)) :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  have m := (meas_enW (E := E) (l := l) (K := K) h).comp c
  simp only [Function.comp_def] at m
  have e : ac (E := E) l K h = fun p => ENNReal.ofReal (min 1 (exp (-en (L0 : E → ℝ) ((steps l p.2.2).map (scale h)) (p.1, p.2.1)))) := rfl
  rw [e]
  exact (measurable_const.min m.neg.exp).ennreal_ofReal

theorem meas_fin (h : ℝ) : Measurable (fin (E := E) l K h) :=
  measurable_fst.comp ((meas_st (E := E) (l := l) (K := K) h).comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)))

variable (Ξ : Measure (Fin K → J)) [IsProbabilityMeasure Ξ]

/-- The acceptance rate from `x`. -/
noncomputable def rate (h : ℝ) (x : E) : ℝ≥0∞ := ∫⁻ q, ac l K h (x, q) ∂(unif E).prod Ξ

/-- One iteration of the adjusted ray tracer with a full refresh, seen in the position. -/
noncomputable def pos (h : ℝ) : Kernel E E :=
  ExactChain.draw ((unif E).prod Ξ) (ac l K h) (fin l K h) Prod.fst (meas_ac l K h) (meas_fin l K h) measurable_fst

theorem ac_le (h : ℝ) (p : E × (Dir E × (Fin K → J))) : ac l K h p ≤ 1 := ShelLim.acc_le _ _

theorem rate_le (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (x : E) : rate l K Ξ h x ≤ 1 := by
  haveI := FarRate.nontriv hD
  calc rate l K Ξ h x ≤ ∫⁻ _, 1 ∂(unif E).prod Ξ := lintegral_mono fun q => ac_le l K h _
    _ = 1 := by simp

theorem markov (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) : IsMarkovKernel (pos (E := E) l K Ξ h) := by
  haveI := FarRate.nontriv hD
  exact ExactChain.markov_draw _ _ _ (ac_le l K h)

theorem stay_pow (hD : 2 ≤ Module.finrank ℝ E) (h : ℝ) (x : E) (n : ℕ) : (1 - rate l K Ξ h x) ^ n ≤ (pos l K Ξ h ^ n) x {x} := by
  have := FarRate.nontriv hD
  exact ShelMode.draw_stay (meas_ac l K h) (meas_fin l K h) (ac_le l K h) x n

/-- The first iteration from the mode ends at distance `K h` with probability one. -/
theorem first (hD : 2 ≤ Module.finrank ℝ E) (hl : ∀ j, Comp (l j)) {h : ℝ} (h0 : 0 ≤ h) : pos l K Ξ h (0 : E) {x | ‖x‖ = K * h} = 1 := by
  have := FarRate.nontriv hD
  exact ShelMode.draw_accept (meas_ac l K h) (meas_fin l K h) (measurableSet_eq_fun measurable_norm measurable_const) 0
    fun q => ShelMode.accept_mode (FarRate.cod_pos hD) hl q.2 h0 q.1

end chain

/-! ### The acceptance rate -/

section rates

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]
  {l : J → List Sub}

/-- **The acceptance rate for independent choices.** -/
theorem formula (hl : ∀ j, Comp (l j)) {r θ : ℝ} (θ0 : 0 < θ) (hκ : bbar P l * (r ^ 2 - ShelFlow.mt r θ) ≠ 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          |(rate l K (Measure.pi fun _ : Fin K => P) h x).toReal - min 1 (exp (-(h ^ 2 * (bbar P l * (r ^ 2 - ShelFlow.mt r θ)))))| ≤ ε := by
  obtain ⟨κ, hk⟩ : ∃ κ, κ = bbar P l * (r ^ 2 - ShelFlow.mt r θ) := ⟨_, rfl⟩
  rw [← hk] at hκ
  have κ0 : 0 < |κ| := abs_pos.mpr hκ
  obtain ⟨d, d0, D₀, hD₀, H⟩ := rand P hl r θ0 (show 0 < min (ε / 2) (min (|κ| / 2) (|κ| * (ε / 2) / 2)) by positivity)
  refine ⟨d, d0, D₀, hD₀, ?_⟩
  intro E _ _ _ _ _ hD K x h h0 h1 hx hK
  haveI := FarRate.nontriv (hD₀.trans hD)
  have a := H E hD K x h h0 h1 hx hK
  rw [← hk] at a ⊢
  have c : Measurable fun q : Dir E × (Fin K → J) => (((x, q.1), q.2) : Phase E × (Fin K → J)) :=
    (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have mW := (meas_enW (E := E) (l := l) (K := K) h).comp c
  simp only [Function.comp_def] at mW
  have e : rate l K (Measure.pi fun _ : Fin K => P) h x = ∫⁻ q, ENNReal.ofReal (min 1 (exp (-en (L0 : E → ℝ) ((steps l q.2).map (scale h)) (x, q.1))))
      ∂(unif E).prod (Measure.pi fun _ : Fin K => P) := rfl
  rw [e]
  refine rate_close (ν := (unif E).prod (Measure.pi fun _ : Fin K => P)) mW hκ ε0 h0 (min_le_left _ _)
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) ?_
  refine le_trans (le_of_eq ?_) a
  have ms : Measurable (Prod.swap : (Fin K → J) × Dir E → Dir E × (Fin K → J)) := measurable_swap
  rw [← Measure.prod_swap, Measure.map_apply ms]
  · rfl
  · exact measurableSet_le measurable_const ((mW.div_const _).sub_const _).abs

/-- **Rejection.** -/
theorem low (hl : ∀ j, Comp (l j)) {r θ : ℝ} (θ0 : 0 < θ) (hκ : 0 < bbar P l * (r ^ 2 - ShelFlow.mt r θ)) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ H₀ : ℝ, 0 < H₀ ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), H₀ ≤ h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          rate l K (Measure.pi fun _ : Fin K => P) h x ≤ ENNReal.ofReal ε := by
  obtain ⟨d, d0, D₀, hD₀, H⟩ := formula P hl θ0 hκ.ne' (half_pos ε0)
  exact ⟨d, d0, _, zero_lt_one.trans_le (le_max_left _ _), D₀, hD₀, fun E _ _ _ _ _ hD K x h h0 h1 hx hK =>
    reject_of hκ ε0 h0 (rate_le l K _ (hD₀.trans hD) h x) (H E hD K x h (zero_lt_one.trans_le ((le_max_left _ _).trans h0)) h1 hx hK)⟩

/-- **Acceptance.** -/
theorem high (hl : ∀ j, Comp (l j)) {r θ : ℝ} (θ0 : 0 < θ) (hκ : bbar P l * (r ^ 2 - ShelFlow.mt r θ) < 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ D₀ : ℕ, 2 ≤ D₀ ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      D₀ ≤ Module.finrank ℝ E → ∀ (K : ℕ) (x : E) (h : ℝ), 0 < h → h / √(Module.finrank ℝ E : ℝ) ≤ d →
        |‖x‖ / √(Module.finrank ℝ E : ℝ) - r| ≤ d → |K * h / √(Module.finrank ℝ E : ℝ) - θ| ≤ d →
          1 - ENNReal.ofReal ε ≤ rate l K (Measure.pi fun _ : Fin K => P) h x := by
  obtain ⟨d, d0, D₀, hD₀, H⟩ := formula P hl θ0 hκ.ne ε0
  exact ⟨d, d0, D₀, hD₀, fun E _ _ _ _ _ hD K x h h0 h1 hx hK => accept_of hκ ε0 (rate_le l K _ (hD₀.trans hD) h x) (H E hD K x h h0 h1 hx hK)⟩

end rates

end RTS.ShelChain
