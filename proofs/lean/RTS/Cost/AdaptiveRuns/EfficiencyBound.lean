import Mathlib

/-!
# Asymptotic efficiency bound (paper: `cor:efficiency`)
-/

open Filter Topology

namespace RTS

/-- `n → ∞` in the Cramér-Rao inequality `Var(x̄ₙ) (σ² I₀ + E Nₙ) ≥ σ²`. -/
theorem avar_mul_cost_ge {v N : ℕ → ℝ} {σ2 I₀ avar crec : ℝ}
    (hCR : ∀ n, 0 < n → σ2 ≤ v n * (σ2 * I₀ + N n))
    (hv : Tendsto (fun n : ℕ => n * v n) atTop (𝓝 avar))
    (hN : Tendsto (fun n : ℕ => N n / n) atTop (𝓝 crec)) : σ2 ≤ avar * crec := by
  have h0 : Tendsto (fun n : ℕ => σ2 * I₀ / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have h1 := hv.mul (h0.add hN)
  rw [zero_add] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  refine (hCR n hn).trans_eq ?_
  field_simp

/-- `cor:efficiency`: the efficiency on `x₁`, and hence the smallest over any set of observables
that contains `x₁`, is at most `(1 + ε) / σ²`. -/
theorem efficiency_le {v N : ℕ → ℝ} {σ2 I₀ avar crec V ε : ℝ} (hσ : 0 < σ2)
    (hCR : ∀ n, 0 < n → σ2 ≤ v n * (σ2 * I₀ + N n))
    (hv : Tendsto (fun n : ℕ => n * v n) atTop (𝓝 avar))
    (hN : Tendsto (fun n : ℕ => N n / n) atTop (𝓝 crec)) (hV0 : 0 ≤ V) (hV : V ≤ 1 + ε)
    (others : ℝ) : min (V / (avar * crec)) others ≤ (1 + ε) / σ2 :=
  (min_le_left _ _).trans
    (div_le_div₀ (hV0.trans hV) hV hσ (avar_mul_cost_ge hCR hv hN))

end RTS
