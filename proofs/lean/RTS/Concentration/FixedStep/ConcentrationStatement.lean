import RTS.Concentration.FixedStep.RotationInvariantStationary

/-!
# `thm:concentration`

The chain on `N(0, I_D)` with kick noise of variance `σ² = 2γn/h` and partial refresh `ν`. `Par` collects
`d = √D`, `D ≥ 16`, `κ = D/(D-1)`, `ν ≥ 0` and `|ν²D - T| ≤ 1`. States are `(x/√D, u)`. The refresh factor `(1 + T)^(-1/2)` is
`1 - γᵣ h` up to `(3/2) (γᵣ h)²` (`RefreshFactor.Near`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RTS.ConcentrationTheorem

open Sampler NoisyStep StepMoments StepDrift Existence

/-- `thm:concentration`. One `D₀` and one constant serve every dimension and every stationary law. -/
theorem concentration {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) :
    ∃ h0, 0 < h0 ∧ ∃ C₀, 0 ≤ C₀ ∧ ∀ h σ T : ℝ, 0 < h → h ≤ h0 → 0 < σ → σ ^ 2 * h = 2 * γn → 0 ≤ T →
      RefreshFactor.Near γr h T → ∃ Rs, 0 < Rs ∧ |Rs - 1| ≤ C₀ * h ∧ Fl h σ T (Rs, 0) = (Rs, 0) ∧
      -- (i)
      (∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d →
          ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stationary h σ d κ ν μ ∧ Inv μ) ∧
      -- (iii)
      (∀ t : ℝ, 0 < t → ∃ B D₀ : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν →
          D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
            ∫⁻ s, ENNReal.ofReal (exp (t * ‖s.1‖)) ∂μ ≤ ENNReal.ofReal B) ∧
      -- (iv), `L^p`
      (∀ p : ℕ, p ≠ 0 → ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E]
        [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
          Stationary h σ d κ ν μ → ∫⁻ s, ENNReal.ofReal (dist (obs s) (Rs, 0) ^ p) ∂μ ≤
            ENNReal.ofReal (Cp * (1 / d + |ν ^ 2 * d ^ 2 - T|) ^ p)) ∧
      -- (iv), mean
      (∃ C, 0 ≤ C ∧ ∃ D₀, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν →
          D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
            |∫ s, ‖s.1‖ ^ 2 ∂μ - Rs| ≤ C * (1 / d ^ 2 + |ν ^ 2 * d ^ 2 - T|)) := by
  obtain ⟨h0, h00, C₀, C00, H⟩ := AdaptedDistance.halving hγ hr
  refine ⟨h0, h00, C₀, C00, fun h σ T hh hh0 hσ hσγ hT hTγ => ?_⟩
  obtain ⟨Rs, R0, R1, fix, hc⟩ := H h σ T hh hh0 hσ hσγ hT hTγ
  refine ⟨Rs, R0, R1, fix, exists_stationary hh hσ hT, fun t ht => ?_,
    fun p hp => ConcentrationRate.rate hh hσ hT hc hp, ?_⟩
  · obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 / (20 * (T + 1)) := ⟨_, rfl⟩
    have θ0 : 0 < θ := by rw [hθ]; positivity
    have θ1 : (T + 1) * θ ≤ 1 / 20 := by rw [hθ]; exact le_of_eq (by field_simp)
    obtain ⟨rs, -, EM⟩ := Concentration.exp_moment (T := T) hh hσ θ
    have q1 : exp (-(t * h / 10)) < 1 := exp_lt_one_iff.mpr (by have := mul_pos ht hh; linarith)
    obtain ⟨q, hq, hq1⟩ := exists_between q1
    have lim : Tendsto (fun d : ℝ => exp (-(t * h / 10)) + 24 * exp 4 * exp (2 * t * h - θ * d)) atTop
        (𝓝 (exp (-(t * h / 10)) + 24 * exp 4 * 0)) := by
      refine tendsto_const_nhds.add (Tendsto.const_mul _ (tendsto_exp_atBot.comp ?_))
      exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop θ0))
    rw [mul_zero, add_zero] at lim
    obtain ⟨D₀, hD⟩ := eventually_atTop.mp (lim.eventually_lt_const hq)
    refine ⟨exp (t * rs) / (1 - q), D₀, ?_⟩
    intro E _ _ _ _ _ d κ ν P hd μ _ hμ
    exact EM E d κ ν P θ0 θ1 t q ht.le hq1 (hD d hd).le μ inferInstance hμ
  · obtain ⟨C, C0, D₀, HM⟩ := MeanRate.mean_rate hh hσ hT (c := (Rs, 0)) (by simpa using R0) fix hc
    refine ⟨C, C0, D₀, ?_⟩
    intro E _ _ _ _ _ d κ ν P hd μ _ hμ
    obtain ⟨io, k⟩ := HM E d κ ν P hd μ inferInstance hμ
    refine le_trans ?_ k
    have e : (∫ s, obs s ∂μ).1 = ∫ s : E × Dir E, ‖s.1‖ ^ 2 ∂μ := fst_integral io
    have := norm_fst_le (∫ s, obs s ∂μ - (Rs, (0 : ℝ)))
    rwa [Prod.fst_sub, e, norm_eq_abs] at this

/-- `thm:concentration`(ii): along any sequence of dimensions with `ν²D → T`, every choice of
stationary laws concentrates at `(R_σ, 0)` in `L^p`, and therefore in probability. -/
theorem tendsto_moment {f : ℕ → ℝ≥0∞} {d ε : ℕ → ℝ} {C : ℝ} {p : ℕ} (hp : p ≠ 0)
    (hd : Tendsto d atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal (C * (1 / d n + |ε n|) ^ p)) :
    Tendsto f atTop (𝓝 0) := by
  have l : Tendsto (fun n => C * (1 / d n + |ε n|) ^ p) atTop (𝓝 0) := by
    have a : Tendsto (fun n => 1 / d n + |ε n|) atTop (𝓝 (0 + |0|)) :=
      (tendsto_const_nhds.div_atTop hd).add hε.abs
    simpa [hp] using (a.pow p).const_mul C
  have l2 := ENNReal.tendsto_ofReal l
  rw [ENNReal.ofReal_zero] at l2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l2 (.of_forall fun _ => zero_le) h

end RTS.ConcentrationTheorem
