import RTS.Langevin.GaussianLangevin.OptimalDamping
import RTS.Basics.Analysis.ClosedFormInequalities

/-!
# Noise friction, temperature error and datum-gradient cost (paper: running text of `sec:weak`, `sec:strong`, `app:cost-table`)

`gn σ1 B h = σ₁² h / (2 B)` is the noise friction at the batch size `B` and the per-coordinate step `h`, `bias σ1 B h = σ₁²
h² / (12 B)` the leading temperature error, and `cost B τ h = B τ / h` the datum-gradients for one effective sample with
autocorrelation time `τ`. The theorems are the algebraic statements that the text makes about them.
-/

open Real Filter Topology

namespace RTS.TextNoiseCost

/-- Noise friction `γ_n = σ² h / 2` with `σ² = σ₁² / B` (`eq:noise-friction`). -/
noncomputable def gn (σ1 B h : ℝ) : ℝ := σ1 ^ 2 / B * h / 2

/-- Leading temperature error `σ² h² / 12` with `σ² = σ₁² / B`. -/
noncomputable def bias (σ1 B h : ℝ) : ℝ := σ1 ^ 2 / B * h ^ 2 / 12

/-- Datum-gradients for one effective sample (`eq:cost-unit`). -/
noncomputable def cost (B τ h : ℝ) : ℝ := B * τ / h

/-- Autocorrelation time of `x₁²` in the Langevin limit (`thm:limit`(iii)). -/
noncomputable def tauSq (γ : ℝ) : ℝ := (1 + γ ^ 2) / γ

variable {σ1 σ B h γ g ε ε₀ D : ℝ}

/-! ### Temperature error -/

/-- `eq:eta`: `σ² c h² / 12 = D/(D-1) σ² h_⊥² / 12` for `h = √D h_⊥` and `c = 1/(D-1)`. -/
theorem eta_eq (hD : 1 < D) (σ h : ℝ) :
    σ ^ 2 * (D - 1)⁻¹ * (√D * h) ^ 2 / 12 = D / (D - 1) * (σ ^ 2 * h ^ 2 / 12) := by
  have : D - 1 ≠ 0 := by linarith
  rw [mul_pow, sq_sqrt (by linarith)]; field_simp

/-- The leading error of SGLD is `3 (D-1)/D` times `η` (`sec:weak`). -/
theorem ula_ratio (hD : 1 < D) (hσ : σ ≠ 0) (h0 : h ≠ 0) :
    σ ^ 2 * h ^ 2 / 4 / (D / (D - 1) * (σ ^ 2 * h ^ 2 / 12)) = 3 * (D - 1) / D := by
  have : D - 1 ≠ 0 := by linarith
  have : D ≠ 0 := by linarith
  field_simp; norm_num

/-- `σ² h² / 12 = γ_n h / 6` (`sec:strong`). -/
theorem bias_eq (σ1 B h : ℝ) : bias σ1 B h = gn σ1 B h * h / 6 := by unfold bias gn; ring

/-- At fixed noise friction the temperature error vanishes with the step (`sec:strong`). -/
theorem bias_vanishes (g : ℝ) : Tendsto (fun h : ℝ => 2 * g / h * h ^ 2 / 12) (𝓝[>] 0) (𝓝 0) := by
  have e : (fun h : ℝ => g * h / 6) =ᶠ[𝓝[>] 0] fun h => 2 * g / h * h ^ 2 / 12 := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have : h ≠ 0 := ne_of_gt hh
    field_simp; ring
  refine Tendsto.congr' e (tendsto_nhdsWithin_of_tendsto_nhds ?_)
  have : Continuous fun h : ℝ => g * h / 6 := by fun_prop
  simpa using this.tendsto 0

/-- Friction scaling (`pf:friction`): `σ² = 2 γ_n √D / h` for `h = √D h_⊥`, and `σ h → 0`. -/
theorem friction_scaling (hD : 0 < D) (hg : 0 ≤ g) : (∀ σ h : ℝ, h ≠ 0 → g = σ ^ 2 * (h / √D) / 2 → σ ^ 2 = 2 * g * √D / h) ∧
    Tendsto (fun h : ℝ => √(2 * g * √D / h) * h) (𝓝[>] 0) (𝓝 0) := by
  have s0 : √D ≠ 0 := (sqrt_pos.mpr hD).ne'
  constructor
  · rintro σ h h0 rfl; field_simp
  · have e : (fun h : ℝ => √(2 * g * √D * h)) =ᶠ[𝓝[>] 0] fun h => √(2 * g * √D / h) * h := by
      filter_upwards [self_mem_nhdsWithin] with h hh
      have h1 : (0 : ℝ) < h := hh
      rw [← sqrt_sq h1.le, ← sqrt_mul (by positivity), sqrt_sq h1.le]
      congr 1; field_simp
    refine Tendsto.congr' e (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have : Continuous fun h : ℝ => √(2 * g * √D * h) := by fun_prop
    simpa using this.tendsto 0

/-- After the score is multiplied by `1 + η̂` the temperature is `(1 + η)/(1 + η̂)`, with the first-order error
`η - η̂ = (1 - σ̂²/σ²) η` (`ss:detemper`). -/
theorem rescaled {η r : ℝ} (hr : 1 + r * η ≠ 0) :
    (1 + η) / (1 + r * η) - 1 = (1 - r) * η - (1 - r) * η * (r * η) / (1 + r * η) := by
  rw [div_sub_one hr, eq_sub_iff_add_eq, ← add_div, div_eq_iff hr]; ring

/-! ### Cost -/

/-- `eq:cost-unit`. -/
theorem cost_unit (hB : B ≠ 0) (h0 : h ≠ 0) (hs : σ1 ≠ 0) (τ : ℝ) : cost B τ h = σ1 ^ 2 * τ / (2 * gn σ1 B h) := by
  unfold cost gn; field_simp

/-- `eq:cost-cancel`: with `τ(x₁) = 2 γ_n` the cost is `σ₁²` at every batch size and step. -/
theorem cost_first (hB : B ≠ 0) (h0 : h ≠ 0) (σ1 : ℝ) : cost B (2 * gn σ1 B h) h = σ1 ^ 2 := by
  unfold cost gn; field_simp

/-- Doubling the batch or halving the step halves the noise friction and doubles the gradients per unit orbital time
(`sec:cost-law`). -/
theorem doubling (σ1 B h : ℝ) : gn σ1 (2 * B) h = gn σ1 B h / 2 ∧ gn σ1 B (h / 2) = gn σ1 B h / 2 ∧
    2 * B / h = 2 * (B / h) ∧ B / (h / 2) = 2 * (B / h) := by
  unfold gn; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- A partial refresh multiplies the cost of `x₁` by `γ / γ_n` (`sec:cost-law`). -/
theorem cost_partial (hB : B ≠ 0) (h0 : h ≠ 0) (hs : σ1 ≠ 0) (γ : ℝ) :
    cost B (2 * γ) h = γ / gn σ1 B h * cost B (2 * gn σ1 B h) h := by
  unfold cost gn; field_simp

/-- Cost of `x₁²` (`sec:cost-law`): `σ₁² (γ + γ⁻¹)/(2 γ_n)`, which is `σ₁² (1 + γ_n⁻²)/2` without refresh. That is at most
`σ₁²` exactly for `γ_n ≥ 1`, with equality only at `γ_n = 1`. -/
theorem cost_square (hB : 0 < B) (h0 : 0 < h) (hs : σ1 ≠ 0) (hγ : γ ≠ 0) :
    cost B (tauSq γ) h = σ1 ^ 2 * (γ + γ⁻¹) / (2 * gn σ1 B h) ∧
    cost B (tauSq (gn σ1 B h)) h = σ1 ^ 2 * (1 + (gn σ1 B h ^ 2)⁻¹) / 2 ∧
    (cost B (tauSq (gn σ1 B h)) h ≤ σ1 ^ 2 ↔ 1 ≤ gn σ1 B h) ∧
    (cost B (tauSq (gn σ1 B h)) h = σ1 ^ 2 ↔ gn σ1 B h = 1) := by
  have g0 : 0 < gn σ1 B h := by unfold gn; positivity
  have s2 : 0 < σ1 ^ 2 := by positivity
  have e2 : cost B (tauSq (gn σ1 B h)) h = σ1 ^ 2 * (1 + (gn σ1 B h ^ 2)⁻¹) / 2 := by
    rw [cost_unit hB.ne' h0.ne' hs, tauSq]; field_simp; ring
  refine ⟨?_, e2, ?_, ?_⟩
  · rw [cost_unit hB.ne' h0.ne' hs, tauSq]
    have := g0.ne'
    field_simp; ring
  · rw [e2]
    generalize gn σ1 B h = g at g0
    constructor
    · intro H
      have h1 : (g ^ 2)⁻¹ ≤ 1 := by
        by_contra hc
        nlinarith [mul_lt_mul_of_pos_left (not_le.mp hc) s2]
      have h2 : 1 ≤ g ^ 2 := (inv_le_one₀ (by positivity)).mp h1
      nlinarith
    · intro H
      have h1 : (g ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left h1 s2.le]
  · rw [e2]
    generalize gn σ1 B h = g at g0
    constructor
    · intro H
      have h1 : (g ^ 2)⁻¹ = 1 := by
        have : σ1 ^ 2 * (g ^ 2)⁻¹ = σ1 ^ 2 * 1 := by linarith
        exact mul_left_cancel₀ s2.ne' this
      have h2 : g ^ 2 = 1 := inv_eq_one.mp h1
      nlinarith
    · rintro rfl; norm_num

/-- The two autocorrelation times pull in opposite directions (`ss:limit`): `2 γ` increases, `γ τ(x₁²) → 1` as `γ → 0`,
and the larger of the two is smallest at `γ = 1` only, where both are `2`. -/
theorem envelope : Tendsto (fun γ : ℝ => γ * tauSq γ) (𝓝[>] 0) (𝓝 1) ∧ Tendsto tauSq (𝓝[>] 0) atTop ∧
    (2 * 1 = (2 : ℝ) ∧ tauSq 1 = 2) ∧ ∀ γ : ℝ, 0 < γ → 2 ≤ max (2 * γ) (tauSq γ) ∧ (max (2 * γ) (tauSq γ) = 2 ↔ γ = 1) := by
  have key : ∀ γ : ℝ, 0 < γ → max (2 * γ) (tauSq γ) = 2 * max γ ((γ + γ⁻¹) / 2) := fun γ h => by
    have : tauSq γ = 2 * ((γ + γ⁻¹) / 2) := by unfold tauSq; field_simp; ring
    rw [this, mul_max_of_nonneg _ _ (by norm_num)]
  refine ⟨?_, ?_, ⟨by norm_num, by norm_num [tauSq]⟩, fun γ h => ⟨?_, ?_⟩⟩
  · have e : (fun γ : ℝ => 1 + γ ^ 2) =ᶠ[𝓝[>] 0] fun γ => γ * tauSq γ := by
      filter_upwards [self_mem_nhdsWithin] with γ hγ
      have : γ ≠ 0 := ne_of_gt hγ
      unfold tauSq; field_simp
    refine Tendsto.congr' e (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    have : Continuous fun γ : ℝ => 1 + γ ^ 2 := by fun_prop
    simpa using this.tendsto 0
  · refine tendsto_atTop_mono' _ ?_ tendsto_inv_nhdsGT_zero
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    have h1 : (0 : ℝ) < γ := hγ
    unfold tauSq
    rw [inv_eq_one_div]
    gcongr; nlinarith
  · rw [key γ h]; linarith [one_le_worst_cost h]
  · rw [key γ h, ← worst_cost_eq_one_iff h]
    constructor <;> intro H <;> linarith

/-- A splitting step with `n` score evaluations and friction `k γ_n` costs `n k σ₁²` (`tab:integrators`). -/
theorem scheme_cost (hB : B ≠ 0) (h0 : h ≠ 0) (σ1 n k : ℝ) : n * cost B (2 * (k * gn σ1 B h)) h = n * k * σ1 ^ 2 := by
  unfold cost gn; field_simp

/-! ### Rows of the cost table (`app:cost-table`) -/

/-- SGHMC (V3): the budget `γ_n/γ ≤ ε` means `γ ≥ γ_n/ε`, and then `x₁` costs at least `σ₁²/ε`, with equality at
`γ = γ_n/ε`. -/
theorem full_noise (hB : 0 < B) (h0 : 0 < h) (hs : σ1 ≠ 0) (hγ : 0 < γ) (hε : 0 < ε) :
    (gn σ1 B h / γ ≤ ε ↔ gn σ1 B h / ε ≤ γ) ∧ (gn σ1 B h / ε ≤ γ → σ1 ^ 2 / ε ≤ cost B (2 * γ) h) ∧
      cost B (2 * (gn σ1 B h / ε)) h = σ1 ^ 2 / ε := by
  have g0 : 0 < gn σ1 B h := by unfold gn; positivity
  have e : cost B (2 * (gn σ1 B h / ε)) h = σ1 ^ 2 / ε := by
    rw [cost_partial hB.ne' h0.ne' hs, cost_first hB.ne' h0.ne']; field_simp
  refine ⟨by rw [div_le_iff₀ hγ, div_le_iff₀ hε, mul_comm], fun H => ?_, e⟩
  rw [← e]; unfold cost; gcongr

/-- Noisy ULA (SGLD): `σ² h²/4 = ε` means `h² = 4 ε B/σ₁²`, and then `B (4/h² - 1) = σ₁²/ε - B`. -/
theorem sgld (hB : 0 < B) (h0 : 0 < h) (hs : σ1 ≠ 0) (hε : 0 < ε) :
    (σ1 ^ 2 / B * h ^ 2 / 4 = ε ↔ h ^ 2 = 4 * ε * B / σ1 ^ 2) ∧
      (h ^ 2 = 4 * ε * B / σ1 ^ 2 → B * (4 / h ^ 2 - 1) = σ1 ^ 2 / ε - B) := by
  have := hB.ne'
  have := hε.ne'
  constructor
  · constructor
    · rintro rfl; field_simp
    · intro H; rw [H]; field_simp
  · intro H; rw [H]; field_simp

/-- Noisy HMC: with the bias `𝓗 σ² h = ε` a trajectory of angle `ϑ = K h` uses `K B = ϑ 𝓗 σ₁²/ε` datum-gradients. -/
theorem hmc_trajectory (hB : B ≠ 0) (h0 : h ≠ 0) (H ϑ K : ℝ) (hK : K * h = ϑ) (hε : ε ≠ 0) (hb : H * (σ1 ^ 2 / B) * h = ε) :
    K * B = ϑ * H * σ1 ^ 2 / ε := by
  rw [eq_div_iff hε, ← hb, ← hK]; field_simp

/-! ### Regimes of the step rule (`e:tuner`, `pf:tuner`) -/

/-- The friction regime: `h = 2 g B/σ₁²` gives the noise friction `g` and the temperature error `g² B/(3 σ₁²)`, which is at
most `ε` exactly for `B ≤ 3 ε σ₁²/g²`. In that range `h ≤ 6 ε/g`, so `ε² < ε₀ g²/6` keeps the clean error `h²/6` below `ε₀`. -/
theorem friction_regime (hB : 0 < B) (hs : σ1 ≠ 0) (hg : 0 < g) (hε : 0 < ε) :
    gn σ1 B (2 * g * B / σ1 ^ 2) = g ∧ bias σ1 B (2 * g * B / σ1 ^ 2) = g ^ 2 * B / (3 * σ1 ^ 2) ∧
    (bias σ1 B (2 * g * B / σ1 ^ 2) ≤ ε ↔ B ≤ 3 * ε * σ1 ^ 2 / g ^ 2) ∧
    (B ≤ 3 * ε * σ1 ^ 2 / g ^ 2 → 2 * g * B / σ1 ^ 2 ≤ 6 * ε / g ∧
      (ε ^ 2 < ε₀ * g ^ 2 / 6 → (2 * g * B / σ1 ^ 2) ^ 2 / 6 < ε₀)) := by
  have s2 : 0 < σ1 ^ 2 := by positivity
  have hB' := hB.ne'
  have hg' := hg.ne'
  have e : bias σ1 B (2 * g * B / σ1 ^ 2) = g ^ 2 * B / (3 * σ1 ^ 2) := by unfold bias; field_simp; ring
  refine ⟨by unfold gn; field_simp, e, ?_, fun H => ?_⟩
  · rw [e, div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    constructor <;> intro H <;> nlinarith
  · rw [le_div_iff₀ (by positivity)] at H
    have h1 : 2 * g * B / σ1 ^ 2 ≤ 6 * ε / g := by
      rw [div_le_div_iff₀ s2 hg]; nlinarith
    refine ⟨h1, fun h2 => ?_⟩
    have h3 : (2 * g * B / σ1 ^ 2) ^ 2 ≤ (6 * ε / g) ^ 2 := by gcongr
    have h4 : (6 * ε / g) ^ 2 / 6 < ε₀ := by
      rw [div_pow, div_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith

/-- The budget regime: `h² = 12 ε B/σ₁²` puts the temperature error at `ε`, it stays below the clean cap `h² ≤ 6 ε₀` exactly for
`B ≤ ε₀ σ₁²/(2 ε)`, and the noise friction is `(B_*/B)^{1/2}` with `B_* = 3 ε σ₁²`. -/
theorem budget_regime (hB : 0 < B) (hs : σ1 ≠ 0) (hε : 0 < ε) (hh : h ^ 2 = 12 * ε * B / σ1 ^ 2) (h0 : 0 < h) :
    bias σ1 B h = ε ∧ (h ^ 2 ≤ 6 * ε₀ ↔ B ≤ ε₀ * σ1 ^ 2 / (2 * ε)) ∧ gn σ1 B h = √(3 * ε * σ1 ^ 2 / B) := by
  have s2 : 0 < σ1 ^ 2 := by positivity
  have hB' := hB.ne'
  refine ⟨by rw [bias, hh]; field_simp, ?_, ?_⟩
  · rw [hh, div_le_iff₀ s2, le_div_iff₀ (by positivity)]
    constructor <;> intro H <;> nlinarith
  · have g0 : 0 ≤ gn σ1 B h := by unfold gn; positivity
    rw [← sqrt_sq g0]
    congr 1
    have : gn σ1 B h ^ 2 = (σ1 ^ 2 / B) ^ 2 * h ^ 2 / 4 := by unfold gn; ring
    rw [this, hh]; field_simp; ring

/-- The regimes come in the order `B_* < B₀` exactly when `ε² < ε₀ g²/6`, and the cap `(6 ε₀)^{1/2}` exceeds the stability
limit `2` exactly when `ε₀ > 2/3`. -/
theorem regime_order (hs : σ1 ≠ 0) (hg : 0 < g) (hε : 0 < ε) :
    (3 * ε * σ1 ^ 2 / g ^ 2 < ε₀ * σ1 ^ 2 / (2 * ε) ↔ ε ^ 2 < ε₀ * g ^ 2 / 6) ∧ (2 < √(6 * ε₀) ↔ 2 / 3 < ε₀) := by
  have s2 : 0 < σ1 ^ 2 := by positivity
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    constructor
    · intro H
      have : σ1 ^ 2 * (6 * ε ^ 2) < σ1 ^ 2 * (ε₀ * g ^ 2) := by nlinarith
      linarith [lt_of_mul_lt_mul_left this s2.le]
    · intro H
      have : σ1 ^ 2 * (6 * ε ^ 2) < σ1 ^ 2 * (ε₀ * g ^ 2) := mul_lt_mul_of_pos_left (by linarith) s2
      nlinarith
  · rw [lt_sqrt (by norm_num)]
    constructor <;> intro H <;> linarith

/-- In the budget regime at `g = 1` the friction falls below `c` exactly for `B > B_*/c²`, and the cost factor
`σ₁²/γ_n` is `σ₁² (B/B_*)^{1/2}`. -/
theorem budget_cost {b c : ℝ} (hB : 0 < B) (hb : 0 < b) (hc : 0 < c) :
    (√(b / B) < c ↔ b / c ^ 2 < B) ∧ σ1 ^ 2 / √(b / B) = σ1 ^ 2 * √(B / b) := by
  constructor
  · rw [sqrt_lt' hc, div_lt_iff₀ hB, div_lt_iff₀ (by positivity), mul_comm]
  · rw [div_eq_mul_inv, ← sqrt_inv, inv_div]

/-- In the capped regime the noise friction is `σ₁² (6 ε₀)^{1/2}/(2 B)`, so `σ₁²/γ_n` grows linearly with `B`. -/
theorem capped_cost (hB : B ≠ 0) (hs : σ1 ≠ 0) (h0 : 0 < ε₀) :
    gn σ1 B √(6 * ε₀) = σ1 ^ 2 * √(6 * ε₀) / (2 * B) ∧ σ1 ^ 2 / gn σ1 B √(6 * ε₀) = 2 / √(6 * ε₀) * B := by
  have : √(6 * ε₀) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
  constructor
  · unfold gn; ring
  · unfold gn; field_simp

/-- `sec:cost-samplers`: for `B ≤ 3 ε σ₁²` the step `h = 2 B/σ₁²` keeps `γ_n = 1` and the temperature error below `ε`. -/
theorem refresh_free_range (hB : 0 < B) (hs : σ1 ≠ 0) (hε : 0 < ε) (H : B ≤ 3 * ε * σ1 ^ 2) :
    1 ≤ gn σ1 B (2 * B / σ1 ^ 2) ∧ gn σ1 B (2 * B / σ1 ^ 2) * (2 * B / σ1 ^ 2) / 6 ≤ ε := by
  have h := friction_regime (σ1 := σ1) (ε₀ := 1) hB hs one_pos hε
  simp only [mul_one, one_pow, div_one] at h
  exact ⟨h.1.ge, by rw [← bias_eq]; exact h.2.2.1.mpr H⟩

/-! ### Momentum SGD -/

/-- `eq:sghmc` with `Q₀ = 0` and any noisy score `s k`: the displacement `v_k = h p_k` follows momentum SGD at the learning
rate `h²` and the momentum `1 - γ h`, so `x_{k+2} = x_{k+1} + (1 - γ h)(x_{k+1} - x_k) + h² s_{k+1}(x_{k+1})`. -/
theorem momentum_sgd {E : Type*} [AddCommGroup E] [Module ℝ E] (h γ : ℝ) (s : ℕ → E → E) (x p : ℕ → E)
    (hx : ∀ k, x (k + 1) = x k + h • p k) (hp : ∀ k, p (k + 1) = (1 - γ * h) • p k + h • s (k + 1) (x (k + 1))) (k : ℕ) :
    h • p (k + 1) = (1 - γ * h) • (h • p k) + h ^ 2 • s (k + 1) (x (k + 1)) ∧
      x (k + 2) = x (k + 1) + (1 - γ * h) • (x (k + 1) - x k) + h ^ 2 • s (k + 1) (x (k + 1)) := by
  have e : h • p (k + 1) = (1 - γ * h) • (h • p k) + h ^ 2 • s (k + 1) (x (k + 1)) := by rw [hp]; module
  have d : x (k + 1) - x k = h • p k := by rw [hx]; abel
  exact ⟨e, by rw [hx (k + 1), e, d, add_assoc]⟩

end RTS.TextNoiseCost
