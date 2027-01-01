import RTS.Concentration.FixedStep.ConcentrationStatement

/-!
# Real exponents (paper: `lem:apx-reduced`(ii), `thm:concentration`(ii), (iv))

On a probability space a bound on an integer moment gives the bound on every smaller real moment.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.RealExponent

open Sampler LyapunovStep NoisyStep StepNoise StepMoments StepDrift AdaptedDistance LimitMap

theorem lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (mf : Measurable f)
    (f0 : ∀ w, 0 ≤ f w) {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : p ≤ n) {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a)
    (h : ∫⁻ w, ENNReal.ofReal (f w ^ n) ∂μ ≤ ENNReal.ofReal (C * a ^ n)) :
    ∫⁻ w, ENNReal.ofReal (f w ^ p) ∂μ ≤ ENNReal.ofReal (C ^ (p / n) * a ^ p) := by
  have n0 : (0 : ℝ) < n := hp.trans_le hn
  have key := eLpNorm'_le_eLpNorm'_of_exponent_le (μ := μ) (f := f) hp hn mf.aestronglyMeasurable
  have e : ∀ q : ℝ, 0 < q → ∫⁻ w, ENNReal.ofReal (f w ^ q) ∂μ = eLpNorm' f q μ ^ q := fun q hq => by
    rw [eLpNorm', ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq.ne', ENNReal.rpow_one]
    refine lintegral_congr fun w => ?_
    rw [Real.enorm_eq_ofReal (f0 w), ENNReal.ofReal_rpow_of_nonneg (f0 w) hq.le]
  have h' : ∫⁻ w, ENNReal.ofReal (f w ^ (n : ℝ)) ∂μ ≤ ENNReal.ofReal (C * a ^ n) := by simpa using h
  rw [e n n0] at h'
  rw [e p hp]
  have a1 : eLpNorm' f n μ ≤ ENNReal.ofReal (C * a ^ n) ^ (1 / (n : ℝ)) := by
    have := ENNReal.rpow_le_rpow h' (by positivity : 0 ≤ 1 / (n : ℝ))
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel n0.ne', ENNReal.rpow_one] at this
  refine (ENNReal.rpow_le_rpow (key.trans a1) hp.le).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  congr 1
  rw [Real.mul_rpow hC (by positivity), ← Real.rpow_natCast a n, ← Real.rpow_mul ha]
  congr 2 <;> field_simp

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {h σ T d κ ν : ℝ}

theorem PP_eq {f : E × Dir E → ℝ≥0∞} (hf : Measurable f) (s : E × Dir E) :
    PP h σ d κ ν f s = ∫⁻ ω, f (step h σ d κ ν s ω) ∂NL E := by
  have m : Measurable fun ω : E × E => f (step h σ d κ ν s ω) :=
    hf.comp (measurable_step.comp (measurable_const.prodMk measurable_id))
  rw [NL, lintegral_prod _ m.aemeasurable]; rfl

/-- `lem:apx-reduced`(ii), first bound, for every real `p > 0`. -/
theorem one_step_moment (P : Par E h σ T d κ ν) {M C : ℝ} (hM : 0 ≤ M) (hC0 : 0 ≤ C) (hC : Close h σ T M C) {p : ℝ}
    (hp : 0 < p) (s : E × Dir E) (hs : ‖s.1‖ ≤ M) :
    ∫⁻ ω, ENNReal.ofReal (dist (obs (step h σ d κ ν s ω)) (Fl h σ T (obs s)) ^ p) ∂NL E ≤
      ENNReal.ofReal (Concentration.KN ⌈p⌉₊ ^ (p / ⌈p⌉₊) * (((C + 2 * ((M + h) ^ 2 + (M + h))) * (T + 1) *
        (1 / d + |ν ^ 2 * d ^ 2 - T|)) ^ p)) := by
  have h0 := P.h0; have hT := P.hT; have d0 := P.hd
  have mo : Measurable fun s' : E × Dir E => dist (obs s') (Fl h σ T (obs s)) := measurable_obs.dist measurable_const
  have ms : Measurable fun ω : E × E => step h σ d κ ν s ω := measurable_step.comp (measurable_const.prodMk measurable_id)
  refine lower (μ := NL E) (mo.comp ms) (fun _ => dist_nonneg) hp (Nat.le_ceil p) (Concentration.KN_nonneg _) (by positivity) ?_
  have := Concentration.one_step_moment P hM hC0 hC ⌈p⌉₊ s hs
  rw [PP_eq ((mo.pow_const _).ennreal_ofReal)] at this
  rwa [mul_comm (Concentration.KN _)]

end one

/-- `thm:concentration`(iv) for every real `p > 0`. -/
theorem rate {γn γr : ℝ} (hγ : 0 < γn) (hr : 0 ≤ γr) :
    ∃ h0, 0 < h0 ∧ ∀ h σ T : ℝ, 0 < h → h ≤ h0 → 0 < σ → σ ^ 2 * h = 2 * γn → 0 ≤ T → 1 / √(1 + T) = 1 - γr * h →
      ∃ Rs, 0 < Rs ∧ Fl h σ T (Rs, 0) = (Rs, 0) ∧ ∀ p : ℝ, 0 < p → ∃ Cp, 0 ≤ Cp ∧ ∃ D₀, ∀ (E : Type)
        [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
          Stationary h σ d κ ν μ → ∫⁻ s, ENNReal.ofReal (dist (obs s) (Rs, 0) ^ p) ∂μ ≤
            ENNReal.ofReal (Cp * (1 / d + |ν ^ 2 * d ^ 2 - T|) ^ p) := by
  obtain ⟨h0, h00, C₀, C00, H⟩ := ConcentrationTheorem.concentration hγ hr
  refine ⟨h0, h00, fun h σ T hh hh0 hσ hσγ hT hTγ => ?_⟩
  obtain ⟨Rs, R0, -, fix, -, -, H4, -⟩ := H h σ T hh hh0 hσ hσγ hT (.of_eq hTγ)
  refine ⟨Rs, R0, fix, fun p hp => ?_⟩
  obtain ⟨Cp, C0, D₀, HC⟩ := H4 ⌈p⌉₊ (Nat.ceil_pos.mpr hp).ne'
  refine ⟨Cp ^ (p / ⌈p⌉₊), by positivity, D₀, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd μ iμ hμ
  have d0 := P.hd
  exact lower (μ := μ) (measurable_obs.dist measurable_const) (fun _ => dist_nonneg) hp (Nat.le_ceil p) C0 (by positivity)
    (HC E d κ ν P hd μ iμ hμ)

end RTS.RealExponent
