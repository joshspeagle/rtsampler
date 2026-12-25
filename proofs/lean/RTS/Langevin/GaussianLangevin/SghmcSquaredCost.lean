import RTS.Bias.BiasRemarks.DiscreteAutocorrelation
import RTS.Langevin.GaussianLangevin.NoiseFrictionCost

/-!
# SGHMC with matched friction: exact cost of the squared record (paper: `app:cost-table`, `tab:costs`, `sec:cost`)

In the stationary chain of `eq:sghmc` the square of the mid-drift record has the discrete autocorrelation time
`(1 + γ²)/(γ h) - 1/2` at every stable step (`square_time`). With exactly matched friction (V1) and `σ² = σ₁²/B` the record
costs `σ₁²` datum-gradients at every stable step, and its square costs `σ₁² ((1 + γₙ⁻²)/2 - h/(4 γₙ))` (`cost_squares`). Some
stable step makes the larger of the two costs equal to `σ₁²` if and only if `B < σ₁²` (`attains`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix Finset

namespace RTS.TextNoiseSghmc

open TextNoiseAR TextNoiseCost LinChainCorr LinChain LinearLaw Langevin

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h γ σ Q₀ σ1 B : ℝ}

/-! ### The sum of the squared correlations -/

/-- A quadratic form in the record `x` and the momentum `y` that decreases by `x²` in each clean step (`V_step`). -/
noncomputable def V (h γ x y : ℝ) : ℝ :=
  (2 * γ ^ 2 + γ * h + 2) / (4 * γ * h) * x ^ 2 - (2 * γ * h + h ^ 2 - 4) / (4 * h) * (x * y) +
    (γ * h - 2) * (2 * γ * h + h ^ 2 - 4) / (16 * γ * h) * y ^ 2

theorem V_step (h0 : 0 < h) (hγ : 0 < γ) (x y : ℝ) :
    V h γ x y - V h γ ((1 - h ^ 2 / 2) * x + h / 2 * (2 - γ * h - h ^ 2 / 2) * y) (-h * x + (1 - γ * h - h ^ 2 / 2) * y) =
      x ^ 2 := by
  unfold V; field_simp; ring

theorem partial_sum (h0 : 0 < h) (hγ : 0 < γ) (n : ℕ) : ∑ k ∈ range n, (Am h γ ^ k) 0 0 ^ 2 =
    (2 * γ ^ 2 + γ * h + 2) / (4 * γ * h) - V h γ ((Am h γ ^ n) 0 0) ((Am h γ ^ n) 1 0) := by
  induction n with
  | zero => simp [V]
  | succ n ih =>
    have e0 : (Am h γ ^ (n + 1)) 0 0 =
        (1 - h ^ 2 / 2) * (Am h γ ^ n) 0 0 + h / 2 * (2 - γ * h - h ^ 2 / 2) * (Am h γ ^ n) 1 0 := by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]; simp [Am]
    have e1 : (Am h γ ^ (n + 1)) 1 0 = -h * (Am h γ ^ n) 0 0 + (1 - γ * h - h ^ 2 / 2) * (Am h γ ^ n) 1 0 := by
      rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]; simp [Am]
    rw [sum_range_succ, ih, e0, e1, ← V_step h0 hγ ((Am h γ ^ n) 0 0) ((Am h γ ^ n) 1 0)]
    ring

theorem square_sum (h0 : 0 < h) (hγ : 0 < γ) (hs : h ^ 2 + 2 * γ * h < 4) :
    2 * (∑' k, (Am h γ ^ k) 0 0 ^ 2) - 1 = (1 + γ ^ 2) / (γ * h) - 1 / 2 := by
  have t0 := (summable_entry (stable h0 hγ hs) 0 0).tendsto_atTop_zero
  have t1 := (summable_entry (stable h0 hγ hs) 1 0).tendsto_atTop_zero
  have c : Tendsto (fun n => V h γ ((Am h γ ^ n) 0 0) ((Am h γ ^ n) 1 0)) atTop (𝓝 0) := by
    have hc : Continuous fun p : ℝ × ℝ => V h γ p.1 p.2 := by unfold V; fun_prop
    have z : V h γ 0 0 = 0 := by simp [V]
    have := (hc.tendsto (0, 0)).comp (t0.prodMk_nhds t1)
    simpa only [z, Function.comp_def] using this
  have H : HasSum (fun k => (Am h γ ^ k) 0 0 ^ 2) ((2 * γ ^ 2 + γ * h + 2) / (4 * γ * h)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg fun k => sq_nonneg _]
    simp only [partial_sum h0 hγ]
    simpa using c.const_sub ((2 * γ ^ 2 + γ * h + 2) / (4 * γ * h))
  rw [H.tsum_eq]; field_simp; ring

/-- The mid-drift record of the stationary chain of `eq:sghmc`, at lag `k`. -/
noncomputable def record (h γ σ Q₀ : ℝ) (w : ℕ × Fin 2 → Ω → ℝ) (k : ℕ) (p : (Fin 2 → ℝ) × Ω) : ℝ :=
  mid h (path h γ σ Q₀ w p.1 p.2 k)

/-- **`app:cost-table`, SGHMC**: the discrete autocorrelation times of the mid-drift record and of its square, for every stable
step and every added noise `Q₀`. -/
theorem square_time {w : ℕ × Fin 2 → Ω → ℝ} (hw : Noise w P) (h0 : 0 < h) (hγ : 0 < γ) (hQ : 0 ≤ Q₀)
    (hq : 0 < h ^ 2 * σ ^ 2 + Q₀) (hs : h ^ 2 + 2 * γ * h < 4) :
    time (fun k => corr ((block ℝ (Sghmc.root h γ σ Q₀)).prod P) (record h γ σ Q₀ w 0) (record h γ σ Q₀ w k)) = 2 * γ / h ∧
    time (fun k => corr ((block ℝ (Sghmc.root h γ σ Q₀)).prod P) (fun p => record h γ σ Q₀ w 0 p ^ 2)
      (fun p => record h γ σ Q₀ w k p ^ 2)) = (1 + γ ^ 2) / (γ * h) - 1 / 2 := by
  refine ⟨sghmc_time hw h0 hγ hQ hq hs, ?_⟩
  rw [← square_sum h0 hγ hs, time]
  congr 2
  exact tsum_congr fun k => (sghmc_corr hw h0 hγ hQ hq hs k).2

/-- For every added noise the squared record is the faster one if and only if `γ² + γ h/2 ≥ 1` (`tab:costs`, row V3). -/
theorem square_le (h0 : 0 < h) (hγ : 0 < γ) : (1 + γ ^ 2) / (γ * h) - 1 / 2 ≤ 2 * γ / h ↔ 1 ≤ γ ^ 2 + γ * h / 2 := by
  have e : 2 * γ / h - ((1 + γ ^ 2) / (γ * h) - 1 / 2) = (γ ^ 2 + γ * h / 2 - 1) / (γ * h) := by field_simp; ring
  rw [← sub_nonneg, e, le_div_iff₀ (by positivity), zero_mul, sub_nonneg]

/-! ### Cost at matched friction -/

/-- `B` datum-gradients per step at the friction `γₙ = σ₁² h/(2 B)`: the record costs `σ₁²`, and its square costs at most `σ₁²`
if and only if `γₙ² + γₙ h/2 ≥ 1`. -/
theorem cost_squares (hB : 0 < B) (h0 : 0 < h) (hs : σ1 ≠ 0) : B * (2 * gn σ1 B h / h) = σ1 ^ 2 ∧
    B * ((1 + gn σ1 B h ^ 2) / (gn σ1 B h * h) - 1 / 2) =
      σ1 ^ 2 * ((1 + (gn σ1 B h ^ 2)⁻¹) / 2 - h / (4 * gn σ1 B h)) ∧
    (B * ((1 + gn σ1 B h ^ 2) / (gn σ1 B h * h) - 1 / 2) ≤ σ1 ^ 2 ↔ 1 ≤ gn σ1 B h ^ 2 + gn σ1 B h * h / 2) := by
  have s2 : 0 < σ1 ^ 2 := by positivity
  have g0 : 0 < gn σ1 B h := by unfold gn; positivity
  have e : B = σ1 ^ 2 * h / (2 * gn σ1 B h) := by unfold gn; field_simp
  have e1 : B * (2 * gn σ1 B h / h) = σ1 ^ 2 := by unfold gn; field_simp
  have e2 : B * ((1 + gn σ1 B h ^ 2) / (gn σ1 B h * h) - 1 / 2) =
      σ1 ^ 2 * ((1 + (gn σ1 B h ^ 2)⁻¹) / 2 - h / (4 * gn σ1 B h)) := by
    nth_rewrite 1 [e]
    generalize gn σ1 B h = g at *
    field_simp; ring
  refine ⟨e1, e2, ?_⟩
  rw [e2]
  generalize gn σ1 B h = g at *
  have f : σ1 ^ 2 * ((1 + (g ^ 2)⁻¹) / 2 - h / (4 * g)) = σ1 ^ 2 + σ1 ^ 2 / (2 * g ^ 2) * (1 - (g ^ 2 + g * h / 2)) := by
    field_simp; ring
  have p : 0 < σ1 ^ 2 / (2 * g ^ 2) := by positivity
  rw [f]
  constructor
  · intro H; by_contra H'; push_neg at H'; nlinarith [mul_pos p (sub_pos.mpr H')]
  · intro H; nlinarith [mul_nonneg p.le (sub_nonneg.mpr H)]

/-- A stable step with `γₙ² + γₙ h/2 ≥ 1` exists if and only if `B < σ₁²`. -/
theorem batch_range (hB : 0 < B) (hs : σ1 ≠ 0) :
    (∃ h, 0 < h ∧ h ^ 2 + 2 * gn σ1 B h * h < 4 ∧ 1 ≤ gn σ1 B h ^ 2 + gn σ1 B h * h / 2) ↔ B < σ1 ^ 2 := by
  have s2 : 0 < σ1 ^ 2 := by positivity
  have a1 : ∀ h : ℝ, h ^ 2 + 2 * gn σ1 B h * h = h ^ 2 * (B + σ1 ^ 2) / B := fun h => by unfold gn; field_simp
  have a2 : ∀ h : ℝ, gn σ1 B h ^ 2 + gn σ1 B h * h / 2 = σ1 ^ 2 * (h ^ 2 * (B + σ1 ^ 2)) / (4 * B ^ 2) := fun h => by
    unfold gn; field_simp; ring
  simp only [a1, a2]
  constructor
  · rintro ⟨h, h0, H1, H2⟩
    rw [div_lt_iff₀ hB] at H1
    rw [le_div_iff₀ (by positivity)] at H2
    have : B * B < σ1 ^ 2 * B := by nlinarith
    exact lt_of_mul_lt_mul_right this hB.le
  · intro H
    have q : 0 < 4 * B ^ 2 / (σ1 ^ 2 * (B + σ1 ^ 2)) := by positivity
    refine ⟨√(4 * B ^ 2 / (σ1 ^ 2 * (B + σ1 ^ 2))), Real.sqrt_pos.mpr q, ?_, ?_⟩
    · rw [Real.sq_sqrt q.le, div_lt_iff₀ hB]
      have : 4 * B ^ 2 / (σ1 ^ 2 * (B + σ1 ^ 2)) * (B + σ1 ^ 2) = 4 * B ^ 2 / σ1 ^ 2 := by field_simp
      rw [this, div_lt_iff₀ s2]
      nlinarith
    · rw [Real.sq_sqrt q.le, le_div_iff₀ (by positivity)]
      have : σ1 ^ 2 * (4 * B ^ 2 / (σ1 ^ 2 * (B + σ1 ^ 2)) * (B + σ1 ^ 2)) = 4 * B ^ 2 := by field_simp
      rw [this]; linarith

/-- **`tab:costs`, SGHMC (V1)**: with the exact noise level `σ² = σ₁²/B`, some stable step makes the larger cost of the record and
its square equal to `σ₁²` if and only if `B < σ₁²`. -/
theorem attains {w : ℕ × Fin 2 → Ω → ℝ} (hw : Noise w P) (hB : 0 < B) (hs : σ1 ≠ 0) :
    (∃ h, 0 < h ∧ h ^ 2 + 2 * gn σ1 B h * h < 4 ∧
      max (B * time fun k => corr ((block ℝ (Sghmc.root h (gn σ1 B h) √(σ1 ^ 2 / B) 0)).prod P)
          (record h (gn σ1 B h) √(σ1 ^ 2 / B) 0 w 0) (record h (gn σ1 B h) √(σ1 ^ 2 / B) 0 w k))
        (B * time fun k => corr ((block ℝ (Sghmc.root h (gn σ1 B h) √(σ1 ^ 2 / B) 0)).prod P)
          (fun p => record h (gn σ1 B h) √(σ1 ^ 2 / B) 0 w 0 p ^ 2)
          (fun p => record h (gn σ1 B h) √(σ1 ^ 2 / B) 0 w k p ^ 2)) = σ1 ^ 2) ↔ B < σ1 ^ 2 := by
  have s2 : 0 < σ1 ^ 2 := by positivity
  rw [← batch_range hB hs]
  refine exists_congr fun h => and_congr_right fun h0 => and_congr_right fun hst => ?_
  have g0 : 0 < gn σ1 B h := by unfold gn; positivity
  have q : 0 < h ^ 2 * √(σ1 ^ 2 / B) ^ 2 + 0 := by positivity
  have t := square_time hw h0 g0 le_rfl q hst
  have c := cost_squares hB h0 hs
  rw [t.1, t.2, c.1, ← c.2.2]
  exact max_eq_left_iff

end RTS.TextNoiseSghmc
