import RTS.Langevin.SquareTimes.SquareAutocorrelationTimes

/-!
# The costs of `x₁²` and `|x|²` (paper: `thm:observable-times`(iii))

With batches of `B` data the gradient noise is `σ² = σ₁²/B`. For `D → ∞` and then `h → 0` the number of datum-gradients `B · iat` per
independent sample tends to `(1+γ²)/(2γγₙ) σ₁²` for the square of a coordinate and to `γ/(2γₙ) σ₁²` for `|x|²`, with `γ = γₙ + γᵣ`
(`observable_costs`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Matrix
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsCost

open Sampler NoisyStep StepMoments StepDrift Existence CoordPath CoordNoisy LangevinLimit IatPath IatNear IatLag ObsState ObsErg ObsTimes
  ObsLim ObsMain RadiusOscLaw RadiusRadial
open CoordChain (γ2)
open CoordLangevin (wseq)

variable {γn γr : ℝ}

theorem lim_e (hγ : 0 < γn) (hr : 0 ≤ γr) (C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T R, Scaled γn γr h σ T → h ≤ h1 →
    0 < R → |R - 1| ≤ C₀ * h → Fl h σ T (R, 0) = (R, 0) →
      |h * iat (acf (seqL γ2) wseq h σ T R fun x => x ^ 2) - (1 + (γn + γr) ^ 2) / (γn + γr)| ≤ ε := by
  by_contra hc
  push Not at hc
  choose h σ T R S hh R0 R1 F big using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  have hl : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun n => (S n).h0.le) hh tendsto_one_div_add_atTop_nhds_zero_nat
  have Rg := Scaled.regime S hl R0 R1
  have lim := (discrete_times Rg (by linarith) F CoordLangevin.noise_seq).2.2
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp lim) ε hε
  have := hn n le_rfl
  rw [Real.dist_eq] at this
  exact absurd (big n) (not_lt.mpr this.le)

theorem lim_r (hγ : 0 < γn) (hr : 0 ≤ γr) (C₀ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T R, Scaled γn γr h σ T → h ≤ h1 →
    0 < R → |R - 1| ≤ C₀ * h → ∀ (r : ℕ) (b : Matrix (Fin 2) (Fin r) ℝ), St h σ T R b → 0 < (b * bᵀ) 0 0 →
      Summable (RadiusLinPath.rho (JJ h σ T R) (b * bᵀ)) →
        |h * iat (RadiusLinPath.rho (JJ h σ T R) (b * bᵀ)) - (γn + γr)| ≤ ε := by
  by_contra hc
  push Not at hc
  choose h σ T R S hh R0 R1 r b st pos sm big using fun n : ℕ => hc (1 / ((n : ℝ) + 1)) (by positivity)
  have hl : Tendsto h atTop (𝓝 0) :=
    squeeze_zero (fun n => (S n).h0.le) hh tendsto_one_div_add_atTop_nhds_zero_nat
  have Rg := Scaled.regime S hl R0 R1
  have lim := RadiusOscSmall.time_lim Rg (by linarith) (S := fun j => b j * (b j)ᵀ)
    (fun j => by rw [transpose_mul, transpose_transpose]) st
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp lim) ε hε
  have := hn n le_rfl
  rw [Real.dist_eq] at this
  have e : iat (RadiusLinPath.rho (JJ (h n) (σ n) (T n) (R n)) (b n * (b n)ᵀ)) =
      2 * ∑' k, RadiusLinPath.rho (JJ (h n) (σ n) (T n) (R n)) (b n * (b n)ᵀ) k - 1 := by
    rw [(sm n).tsum_eq_zero_add]
    have : RadiusLinPath.rho (JJ (h n) (σ n) (T n) (R n)) (b n * (b n)ᵀ) 0 = 1 := by
      rw [RadiusLinPath.rho, pow_zero, one_mul, div_self (pos n).ne']
    rw [this, iat]; ring
  have b := big n
  rw [e] at b
  exact absurd b (not_lt.mpr this.le)

/-- From the autocorrelation time to the cost. -/
theorem cost_of {h σ B σ1 t t₀ L ε : ℝ} (hγ : 0 < γn) (h0 : 0 < h) (hσ : 0 < σ) (noise : σ ^ 2 * h = 2 * γn) (hB : 0 < B)
    (hs : σ ^ 2 = σ1 ^ 2 / B) (h1 : |t - t₀| ≤ ε * γn / h) (h2 : |h * t₀ - L| ≤ ε * γn) :
    |B * t - L / (2 * γn) * σ1 ^ 2| ≤ ε * σ1 ^ 2 := by
  have e1 : B * σ ^ 2 = σ1 ^ 2 := by rw [hs, mul_div_cancel₀ _ hB.ne']
  have e2 : B = σ1 ^ 2 / (2 * γn) * h := by
    rw [← e1, ← noise]; field_simp
  have e3 : B * t - L / (2 * γn) * σ1 ^ 2 = σ1 ^ 2 / (2 * γn) * (h * (t - t₀) + (h * t₀ - L)) := by
    conv_lhs => rw [e2]
    ring
  have b1 : |h * (t - t₀)| ≤ ε * γn := by
    rw [abs_mul, abs_of_pos h0]
    calc h * |t - t₀| ≤ h * (ε * γn / h) := mul_le_mul_of_nonneg_left h1 h0.le
      _ = ε * γn := by field_simp
  rw [e3, abs_mul, abs_of_nonneg (by positivity : 0 ≤ σ1 ^ 2 / (2 * γn))]
  calc _ ≤ σ1 ^ 2 / (2 * γn) * (ε * γn + ε * γn) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add b1 h2)) (by positivity)
    _ = _ := by field_simp; ring

/-- **`thm:observable-times`(iii).** -/
theorem observable_costs (hγ : 0 < γn) (hr : 0 ≤ γr) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ T, Scaled γn γr h σ T → h ≤ h1 →
    ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
      [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E),
        IsProbabilityMeasure μ → Stationary h σ d κ ν μ → ∀ e : E, ‖e‖ = 1 → ∀ B σ1 : ℝ, 0 < B → σ ^ 2 = σ1 ^ 2 / B →
          |B * iat (cor h σ d κ ν μ (fE d e)) - (1 + (γn + γr) ^ 2) / (2 * (γn + γr) * γn) * σ1 ^ 2| ≤ ε * σ1 ^ 2 ∧
          |B * iat (cor h σ d κ ν μ (fR d e)) - (γn + γr) / (2 * γn) * σ1 ^ 2| ≤ ε * σ1 ^ 2 := by
  have hs : 0 < γn + γr := by linarith
  obtain ⟨h₀, C₀, Rs, h00, C00, H⟩ := observable_times hγ hr
  obtain ⟨h2, h20, He⟩ := lim_e hγ hr C₀ (mul_pos hε hγ)
  obtain ⟨h3, h30, Hr⟩ := lim_r hγ hr C₀ (mul_pos hε hγ)
  refine ⟨min h₀ (min h2 h3), lt_min h00 (lt_min h20 h30), fun h σ T S hh => ?_⟩
  obtain ⟨SR, hR, -, -, ⟨-, -, -, -, -, -, -, -, -, -, -, -, T1⟩, r, b, st, pos, ⟨C, θ, -, -, -, C0, θ0, θ1, -, -, rb, -, T2⟩⟩ :=
    H h σ T S (hh.trans (min_le_left _ _))
  have sm : Summable (RadiusLinPath.rho (JJ h σ T (Rs h)) (b * bᵀ)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one θ0.le θ1).mul_left C) rb
  have l1 := He h σ T (Rs h) S (hh.trans ((min_le_right _ _).trans (min_le_left _ _))) SR.hR hR SR.fix
  have l2 := Hr h σ T (Rs h) S (hh.trans ((min_le_right _ _).trans (min_le_right _ _))) SR.hR hR r b st pos sm
  have pp : 0 < ε * γn / h := div_pos (mul_pos hε hγ) S.h0
  obtain ⟨D₁, δ₁, δ10, K1⟩ := T1 _ pp
  obtain ⟨D₂, δ₂, δ20, K2⟩ := T2 _ pp
  refine ⟨max D₁ D₂, min δ₁ δ₂, lt_min δ10 δ20, ?_⟩
  intro E _ _ _ _ _ d κ ν P hd hν μ pμ hμ e he B σ1 hB hs1
  have k1 := K1 E d κ ν P ((le_max_left _ _).trans hd) (hν.trans (min_le_left _ _)) μ pμ hμ e he
  have k2 := K2 E d κ ν P ((le_max_right _ _).trans hd) (hν.trans (min_le_right _ _)) μ pμ hμ e he
  refine ⟨?_, cost_of hγ S.h0 S.hσ S.noise hB hs1 k2 l2⟩
  have := cost_of hγ S.h0 S.hσ S.noise hB hs1 k1 l1
  rwa [div_div, show (γn + γr) * (2 * γn) = 2 * (γn + γr) * γn by ring] at this

end RTS.ObsCost
