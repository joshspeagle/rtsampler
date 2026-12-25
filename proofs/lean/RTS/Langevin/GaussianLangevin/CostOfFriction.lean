import RTS.Langevin.GaussianLangevin.OptimalDamping

/-!
# The larger cost as a function of the total friction (paper on constant-speed samplers, online appendix, `thm:s-refreshes`(i))

At the noise friction `γ_n` and the total friction `γ` a draw of `x₁` costs `(γ/γ_n) σ₁²` gradients, and a draw of `x₁²` costs `(γ + 1/γ) σ₁²/(2γ_n)` gradients.
`DampingChoice.worst` is the larger of the two numbers, with `s = σ₁²`.

* `larger`: the larger cost is the first one for `γ ≥ 1` and the second one for `γ ≤ 1`.
* `decreasing`, `increasing`: it is strictly decreasing on `(0, 1]` and strictly increasing on `[1, ∞)`.
-/

open Set

namespace RTS.CostOfFriction

open DampingChoice

variable {s γn : ℝ}

/-- For `γ ≤ 1` the larger cost is the one of `x₁²`. -/
theorem worst_low (hs : 0 < s) (hn : 0 < γn) {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) : worst s γn γ = s * (γ + γ⁻¹) / (2 * γn) := by
  refine max_eq_right ?_
  rw [le_div_iff₀ (by positivity)]
  have h2 : 1 ≤ γ⁻¹ := (one_le_inv₀ h0).mpr h1
  have e : γ / γn * s * (2 * γn) = s * (2 * γ) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) hs.le

/-- **Which cost is the larger one.** -/
theorem larger (hs : 0 < s) (hn : 0 < γn) {γ : ℝ} (h0 : 0 < γ) :
    (1 ≤ γ → worst s γn γ = γ / γn * s) ∧ (γ ≤ 1 → worst s γn γ = 1 / (2 * γn) * (γ + 1 / γ) * s) :=
  ⟨fun h1 => worst_of_one_le hs hn h1, fun h1 => by rw [worst_low hs hn h0 h1]; ring⟩

/-- **The larger cost decreases strictly on `(0, 1]`.** -/
theorem decreasing (hs : 0 < s) (hn : 0 < γn) : StrictAntiOn (worst s γn) (Ioc 0 1) := by
  intro a ha b hb hab
  have a0 := ha.1
  have b0 := hb.1
  rw [worst_low hs hn a0 ha.2, worst_low hs hn b0 hb.2, div_lt_div_iff_of_pos_right (by positivity)]
  refine mul_lt_mul_of_pos_left ?_ hs
  have ab : a * b < 1 := by nlinarith [hb.2]
  have e : a + a⁻¹ - (b + b⁻¹) = (b - a) * (1 - a * b) / (a * b) := by field_simp; ring
  have p : 0 < (b - a) * (1 - a * b) / (a * b) := div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  linarith

/-- **The larger cost increases strictly on `[1, ∞)`.** -/
theorem increasing (hs : 0 < s) (hn : 0 < γn) : StrictMonoOn (worst s γn) (Ici 1) := by
  intro a ha b hb hab
  rw [worst_of_one_le hs hn ha, worst_of_one_le hs hn hb]
  exact mul_lt_mul_of_pos_right ((div_lt_div_iff_of_pos_right hn).mpr hab) hs

/-- The statements are not empty: at `σ₁² = γ_n = 1` the larger cost is `5/4` for `γ = 1/2`, one for `γ = 1` and two for `γ = 2`. -/
example : worst 1 1 (1 / 2) = 5 / 4 ∧ worst 1 1 1 = 1 ∧ worst 1 1 2 = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [worst_low one_pos one_pos (by norm_num) (by norm_num)]; norm_num
  · rw [worst_of_one_le one_pos one_pos le_rfl]; norm_num
  · rw [worst_of_one_le one_pos one_pos (by norm_num)]; norm_num

end RTS.CostOfFriction
