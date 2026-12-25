import RTS.Langevin.SquareTimes.SquareAutocorrelationTimes

/-!
# The costs of `x₁²` and `|x|²` (paper: `thm:observable-times`(iii))

With batches of `B` data the gradient noise is `σ² = σ₁²/B`. For `D → ∞` and then `h → 0` the number of datum-gradients `B · iat` per
independent sample tends to `(1+γ²)/(2γγₙ) σ₁²` for the square of a coordinate and to `γ/(2γₙ) σ₁²` for `|x|²`, with `γ = γₙ + γᵣ`
(`observable_costs`). Without refresh the largest cost of the three observables `x₁`, `x₁²` and `|x|²` tends to
`max{1, (1+γₙ²)/(2γₙ²)} σ₁²` (`largest_cost`), which is `σ₁²` for `γₙ ≥ 1` (`largest_one`). Such chains exist (`costs_exist`).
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
  have Rl : Tendsto R atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => R1 n) ?_)
    simpa using hl.const_mul C₀
  have Rg : LimitLinear.Regime γn γr h σ T R :=
    ⟨fun n => (S n).h0, hl, fun n => (S n).hσ, fun n => (S n).noise, fun n => (S n).hT, fun n => (S n).refresh, R0, Rl⟩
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
  have Rl : Tendsto R atTop (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun n => R1 n) ?_)
    simpa using hl.const_mul C₀
  have Rg : LimitLinear.Regime γn γr h σ T R :=
    ⟨fun n => (S n).h0, hl, fun n => (S n).hσ, fun n => (S n).noise, fun n => (S n).hT, fun n => (S n).refresh, R0, Rl⟩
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

theorem max_close {a b a' b' ε : ℝ} (h1 : |a - a'| ≤ ε) (h2 : |b - b'| ≤ ε) : |max a b - max a' b'| ≤ ε :=
  (abs_max_sub_max_le_max a b a' b').trans (max_le h1 h2)

/-- **The largest of the three costs without refresh.** -/
theorem largest_cost (hγ : 0 < γn) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h σ, 0 < h → 0 < σ → σ ^ 2 * h = 2 * γn → h ≤ h1 →
    ∃ D₀ : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
      [BorelSpace E] (d κ : ℝ), Par E h σ 0 d κ 0 → D₀ ≤ d → ∀ μ : Measure (E × Dir E),
        IsProbabilityMeasure μ → Stationary h σ d κ 0 μ → Inv μ → ∀ e : E, ‖e‖ = 1 → ∀ B σ1 : ℝ, 0 < B → σ ^ 2 = σ1 ^ 2 / B →
          |max (B * iat (IatCorr.rho h σ d κ 0 μ e)) (max (B * iat (cor h σ d κ 0 μ (fE d e))) (B * iat (cor h σ d κ 0 μ (fR d e)))) -
            max 1 ((1 + γn ^ 2) / (2 * γn ^ 2)) * σ1 ^ 2| ≤ ε * σ1 ^ 2 := by
  obtain ⟨h1, h10, H1⟩ := IatMain.cost hγ le_rfl hε
  obtain ⟨h2, h20, H2⟩ := observable_costs hγ le_rfl hε
  refine ⟨min h1 h2, lt_min h10 h20, fun h σ h0 hσ noise hh => ?_⟩
  have S : Scaled γn 0 h σ 0 := ⟨h0, hσ, noise, le_rfl, by norm_num⟩
  obtain ⟨D₁, δ₁, δ10, K1⟩ := H1 h σ 0 S (hh.trans (min_le_left _ _))
  obtain ⟨D₂, δ₂, δ20, K2⟩ := H2 h σ 0 S (hh.trans (min_le_right _ _))
  refine ⟨max D₁ D₂, ?_⟩
  intro E _ _ _ _ _ d κ P hd μ pμ hμ inv e he B σ1 hB hs
  have a := K1 E d κ 0 P ((le_max_left _ _).trans hd) (by simpa using δ10.le) μ pμ hμ inv e he B σ1 hB hs
  obtain ⟨b, c⟩ := K2 E d κ 0 P ((le_max_right _ _).trans hd) (by simpa using δ20.le) μ pμ hμ e he B σ1 hB hs
  simp only [add_zero] at a b c
  rw [show 2 * γn * γn = 2 * γn ^ 2 by ring] at b
  have m := max_close a (max_close b c)
  have s0 := sq_nonneg σ1
  rw [← max_mul_of_nonneg _ _ s0, ← max_mul_of_nonneg _ _ s0, div_self hγ.ne', show γn / (2 * γn) = 1 / 2 by field_simp] at m
  have e1 : max (1 : ℝ) (max ((1 + γn ^ 2) / (2 * γn ^ 2)) (1 / 2)) = max 1 ((1 + γn ^ 2) / (2 * γn ^ 2)) := by
    have : (1 : ℝ) / 2 ≤ (1 + γn ^ 2) / (2 * γn ^ 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [sq_nonneg γn]
    rw [max_eq_left this]
  rwa [e1] at m

/-- For `γₙ ≥ 1` the largest cost is that of the mean. -/
theorem largest_one (h1 : 1 ≤ γn) : max 1 ((1 + γn ^ 2) / (2 * γn ^ 2)) = 1 := by
  refine max_eq_left ?_
  rw [div_le_one (by positivity)]
  nlinarith

/-- **Chains that satisfy the hypotheses** exist in every large dimension, for every small step and every refresh level. -/
theorem chains_exist {h σ T R : ℝ} (S : Setup h σ T R) (D₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ (N : ℕ) (d κ ν : ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N)))) (e : EuclideanSpace ℝ (Fin N)),
      Par (EuclideanSpace ℝ (Fin N)) h σ T d κ ν ∧ D₀ ≤ d ∧ |ν ^ 2 * d ^ 2 - T| ≤ δ ∧ IsProbabilityMeasure μ ∧
        Stationary h σ d κ ν μ ∧ Inv μ ∧ ‖e‖ = 1 := by
  obtain ⟨d, κ, ν, N, μ, e, s, inv⟩ := exists_sq S
  obtain ⟨i, h1, h2⟩ := (s.ev D₀ hδ).exists
  exact ⟨i + N, d i, κ i, ν i, μ i, e i, s.par i, h1, h2, s.prob i, s.stat i, inv i, s.unit i⟩

/-- The scales of `thm:limit` for a given step. -/
theorem scaled_exists (hγ : 0 < γn) (hr : 0 ≤ γr) {h : ℝ} (h0 : 0 < h) (h1 : γr * h < 1) : ∃ σ T, Scaled γn γr h σ T := by
  have p : 0 < 1 - γr * h := by linarith
  have q : 1 - γr * h ≤ 1 := by have := mul_nonneg hr h0.le; linarith
  refine ⟨√(2 * γn / h), (1 - γr * h)⁻¹ ^ 2 - 1, h0, by positivity, ?_, ?_, ?_⟩
  · rw [sq_sqrt (by positivity)]; field_simp
  · have : 1 ≤ (1 - γr * h)⁻¹ := one_le_inv_iff₀.mpr ⟨p, q⟩
    nlinarith
  · rw [add_sub_cancel, sqrt_sq (by positivity), one_div, inv_inv]

/-- **The theorem applies**: for every small step there are chains in arbitrarily high dimension with these costs. -/
theorem costs_exist (hγ : 0 < γn) (hr : 0 ≤ γr) {ε : ℝ} (hε : 0 < ε) : ∃ h1, 0 < h1 ∧ ∀ h, 0 < h → h ≤ h1 → ∀ D₁ : ℝ,
    ∃ (σ T : ℝ) (N : ℕ) (d κ ν : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin N) × Dir (EuclideanSpace ℝ (Fin N)))) (e : EuclideanSpace ℝ (Fin N)),
      Scaled γn γr h σ T ∧ Par (EuclideanSpace ℝ (Fin N)) h σ T d κ ν ∧ D₁ ≤ d ∧ IsProbabilityMeasure μ ∧ Stationary h σ d κ ν μ ∧ ‖e‖ = 1 ∧
        ∀ B σ1 : ℝ, 0 < B → σ ^ 2 = σ1 ^ 2 / B →
          |B * iat (cor h σ d κ ν μ (fE d e)) - (1 + (γn + γr) ^ 2) / (2 * (γn + γr) * γn) * σ1 ^ 2| ≤ ε * σ1 ^ 2 ∧
          |B * iat (cor h σ d κ ν μ (fR d e)) - (γn + γr) / (2 * γn) * σ1 ^ 2| ≤ ε * σ1 ^ 2 := by
  obtain ⟨h₀, C₀, Rs, h00, C00, H⟩ := observable_times hγ hr
  obtain ⟨h2, h20, K⟩ := observable_costs hγ hr hε
  refine ⟨min (min h₀ h2) (1 / (2 * (γr + 1))), lt_min (lt_min h00 h20) (by positivity), fun h h0 hh D₁ => ?_⟩
  have hh1 := hh.trans (min_le_left _ _)
  have hh2 := hh.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hh2
  obtain ⟨σ, T, S⟩ := scaled_exists (γn := γn) hγ hr h0 (by nlinarith)
  obtain ⟨SR, -⟩ := H h σ T S (hh1.trans (min_le_left _ _))
  obtain ⟨D₀, δ, δ0, K'⟩ := K h σ T S (hh1.trans (min_le_right _ _))
  obtain ⟨N, d, κ, ν, μ, e, P, hd, hν, pμ, hμ, -, he⟩ := chains_exist SR (max D₁ D₀) δ0
  exact ⟨σ, T, N, d, κ, ν, μ, e, S, P, (le_max_left _ _).trans hd, pμ, hμ, he,
    K' _ d κ ν P ((le_max_right _ _).trans hd) hν μ pμ hμ e he⟩

end RTS.ObsCost
