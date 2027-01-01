import RTS.Dynamics.LinearLangevin.LangevinFullRefresh

/-!
# The cost of a draw with full refreshes at any time (ray tracer paper, online supplement, `prop:s-full-refreshes`(iv))

The target is `N(0, I)`, the noise friction is `γ > 0`, and a full refresh follows after every trajectory of the duration `ϑ`.
In the limit of many dimensions and small steps the autocorrelations of `x₁` and of `x₁²` at successive refreshes are the powers
of `𝒞(ϑ)` and of `𝒞(ϑ)²`, where `𝒞` solves `𝒞'' + γ 𝒞' + 𝒞 = 0`, `𝒞(0) = 1`, `𝒞'(0) = 0`
(`RTS.Paper.RayTracer.refresh_correlations`). A trajectory costs `ϑ/(2γ)` times `σ₁²` gradients.

* `drawCost`: the cost of a draw, divided by `σ₁²`.
* `one_le_cost`: a draw of `x₁` costs at least `1`, by the Cauchy-Schwarz inequality.
* `quarter_turn`: the limit of weak noise. For `γ = 0` the correlation is `cos ϑ`, and quarter turns cost `π/4` times as much as
  the best partial refresh.

The best refresh time and the bound `π/4` for every refresh time are in `RTS/Paper/RayTracer/FullRefreshes.lean`.
-/

open Real

namespace RTS.CostAtEveryRefreshTime

open Langevin (C S hasDerivAt_C hasDerivAt_S C_zero S_zero C_sq_lt)

/-- **The cost of a draw**, divided by `σ₁²`: a trajectory of the duration `ϑ` costs `ϑ/(2γ)`, and the autocorrelations at the lags `1, 2, …` are `r, r², …`. -/
noncomputable def drawCost (γ ϑ r : ℝ) : ℝ := ϑ / (2 * γ) * (1 + 2 * ∑' j : ℕ, r ^ (j + 1))

theorem drawCost_eq (γ ϑ : ℝ) {r : ℝ} (hr : |r| < 1) : drawCost γ ϑ r = ϑ / (2 * γ) * ((1 + r) / (1 - r)) := by
  have n : 1 - r ≠ 0 := by linarith [(abs_lt.mp hr).2]
  have e : ∑' j : ℕ, r ^ (j + 1) = (1 - r)⁻¹ * r := by
    simp only [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_abs_lt_one hr]
  rw [drawCost, e]
  field_simp
  ring

/-- **The bound for `x₁` at every friction.** With `S = -𝒞'` we have `1 - 𝒞(ϑ) = ∫ S` and `1 - 𝒞(ϑ)² - S(ϑ)² = 2 γ ∫ S²` over `[0, ϑ]`, and the Cauchy-Schwarz inequality gives
`2 γ (1 - 𝒞(ϑ))² ≤ ϑ (1 - 𝒞(ϑ)²)`. -/
theorem one_le_cost {γ ϑ : ℝ} (hγ : 0 < γ) (h0 : 0 < ϑ) : 2 * γ * (1 - C γ ϑ) ≤ ϑ * (1 + C γ ϑ) := by
  have c1 : C γ ϑ < 1 := (abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp (C_sq_lt hγ h0))).2
  -- `m` is the mean of `S`, and the derivative below is `2 γ (S - m)²`
  obtain ⟨m, hm⟩ : ∃ m, m = (1 - C γ ϑ) / ϑ := ⟨_, rfl⟩
  have em : m * ϑ = 1 - C γ ϑ := by rw [hm]; field_simp
  have m0 : 0 < m := by rw [hm]; exact div_pos (by linarith) h0
  have d : ∀ t, HasDerivAt (fun t => 1 - C γ t ^ 2 - S γ t ^ 2 - 4 * γ * m * (1 - C γ t) + 2 * γ * m ^ 2 * t) (2 * γ * (S γ t - m) ^ 2) t := fun t => by
    have dC := hasDerivAt_C γ t
    have dS := hasDerivAt_S γ t
    have dt : HasDerivAt (fun t => 2 * γ * m ^ 2 * t) (2 * γ * m ^ 2) t := by simpa using (hasDerivAt_id t).const_mul (2 * γ * m ^ 2)
    exact (((((dC.fun_pow 2).const_sub 1).fun_sub (dS.fun_pow 2)).fun_sub ((dC.const_sub 1).const_mul (4 * γ * m))).fun_add dt).congr_deriv (by push_cast; ring)
  have mono := monotone_of_deriv_nonneg (fun t => (d t).differentiableAt) fun t => by rw [(d t).deriv]; positivity
  have h := mono h0.le
  simp only [C_zero, S_zero] at h
  have k : m * ϑ * (2 * γ * m) ≤ m * ϑ * (1 + C γ ϑ) := by
    have e : (1 - C γ ϑ) * (1 + C γ ϑ) = 1 - C γ ϑ ^ 2 := by ring
    rw [← em] at h e
    linarith [sq_nonneg (S γ ϑ)]
  have k2 := le_of_mul_le_mul_left k (mul_pos m0 h0)
  calc 2 * γ * (1 - C γ ϑ) = ϑ * (2 * γ * m) := by rw [← em]; ring
    _ ≤ ϑ * (1 + C γ ϑ) := by gcongr

/-- **Quarter turns without noise.** For the correlation `cos ϑ` of the limit `γ → 0` a draw after the time `ϑ = π/2` costs
`π/4` times the cost `1/γ` with the best partial refresh. -/
theorem quarter_turn (γ : ℝ) : drawCost γ (π / 2) (cos (π / 2)) = π / 4 * (1 / γ) ∧ drawCost γ (π / 2) (cos (π / 2) ^ 2) = π / 4 * (1 / γ) := by
  have h : drawCost γ (π / 2) 0 = π / 4 * (1 / γ) := by
    rw [drawCost_eq γ (π / 2) (by simp)]; simp only [add_zero, sub_zero, div_one, mul_one]; ring
  rw [cos_pi_div_two]
  exact ⟨h, by rw [zero_pow two_ne_zero]; exact h⟩

end RTS.CostAtEveryRefreshTime
