import RTS.Langevin.GaussianLangevin.OptimalDamping

/-!
# Noise friction and temperature error (paper: running text of `sec:weak`, `sec:strong`)

`gn σ1 B h = σ₁² h / (2 B)` is the noise friction at the batch size `B` and the per-coordinate step `h`, and `bias σ1 B h = σ₁²
h² / (12 B)` the leading temperature error. The theorems are the algebraic statements that the text makes about them.
-/

open Real Filter Topology

namespace RTS.TextNoiseCost

/-- Noise friction `γ_n = σ² h / 2` with `σ² = σ₁² / B` (`eq:noise-friction`). -/
noncomputable def gn (σ1 B h : ℝ) : ℝ := σ1 ^ 2 / B * h / 2

/-- Leading temperature error `σ² h² / 12` with `σ² = σ₁² / B`. -/
noncomputable def bias (σ1 B h : ℝ) : ℝ := σ1 ^ 2 / B * h ^ 2 / 12

variable {σ1 σ B h γ g ε ε₀ D : ℝ}

/-! ### Temperature error -/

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

end RTS.TextNoiseCost
