import RTS.Accuracy.GrowingNoise.GrowthMidpointEnergy

/-!
# The averages over the refresh and the batch (paper: `thm:minibatch`)
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.GrowAverage

open GrowDrift

variable {β : Type*} [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β] {ν : Measure β}
  [IsProbabilityMeasure ν]

theorem mass (ν : Measure β) [IsProbabilityMeasure ν] : ∑ b, ν.real {b} = 1 := by
  rw [sum_measureReal_singleton]; simp

/-- The average of `exp` over a batch, for bounded exponents. -/
theorem avg (x : β → ℝ) (hx : ∀ b, |x b| ≤ 1) (r : ℝ) : ∑ b, ENNReal.ofReal (exp (x b + r)) * ν {b} ≤
    ENNReal.ofReal (exp (r + ∑ b, ν.real {b} * x b + ∑ b, ν.real {b} * x b ^ 2)) := by
  have e : ∀ b, ENNReal.ofReal (exp (x b + r)) * ν {b} = ENNReal.ofReal (exp (x b + r) * ν.real {b}) := fun b => by
    rw [ENNReal.ofReal_mul (exp_pos _).le, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp_rw [e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun b _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have m := mass ν
  calc ∑ b, exp (x b + r) * ν.real {b} ≤ ∑ b, exp r * (ν.real {b} * 1 + ν.real {b} * x b + ν.real {b} * x b ^ 2) := by
        refine sum_le_sum fun b _ => ?_
        have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hx b))).2
        have p : 0 ≤ ν.real {b} := measureReal_nonneg
        rw [exp_add]
        have : exp (x b) * ν.real {b} ≤ (1 + x b + x b ^ 2) * ν.real {b} := by gcongr; linarith
        have q := mul_le_mul_of_nonneg_left this (exp_pos r).le
        linarith
    _ = exp r * (1 + (∑ b, ν.real {b} * x b + ∑ b, ν.real {b} * x b ^ 2)) := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, m]; ring
    _ ≤ exp r * exp (∑ b, ν.real {b} * x b + ∑ b, ν.real {b} * x b ^ 2) := by
        gcongr; rw [add_comm]; exact add_one_le_exp _
    _ = _ := by rw [← exp_add, add_assoc]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **One step on the exponential scale.** `M`, `P`, `S`, `A` are the sizes of the noise, the kinetic energy, the force
and the cross term. -/
theorem step {h l θ t γ₁ γ₂ ε α C₁ P S A Bn kM : ℝ} {q : E} {m : β → E} {M : β → ℝ} {H : β → E → ℝ} {bb : β → E}
    (h0 : 0 < h) (h1 : h ≤ 1) (kM0 : 0 ≤ kM) (l0 : 0 ≤ l) (hl : l ≤ θ) (t0 : 0 ≤ t) (P0 : 0 ≤ P) (S0 : 0 ≤ S) (A0 : 0 ≤ A)
    (g2 : 0 ≤ γ₂) (hM : ∀ b, M b = h ^ 2 * ‖m b‖ ^ 2) (mean : ∑ b, ν.real {b} • m b = 0)
    (hB : ∑ b, ν.real {b} * M b = Bn)
    (hH : ∀ b ξ, H b ξ ≤ 2 * h * ⟪q, m b⟫ + kM * M b - γ₁ / 24 * P - 1 / 2 * S - α / 2 * A + C₁ * h +
      ⟪ξ, bb b⟫ + 2 * γ₂ * h * ‖ξ‖ ^ 2)
    (hb : ∀ b, ‖bb b‖ ^ 2 ≤ 36 * γ₂ * P + 39 * γ₂ * h * S + 36 * γ₂ * h * M b + 12 * γ₂ * ε * A)
    (hq : h * ‖q‖ ^ 2 ≤ 2 * P + 2 * ε * A) (lq : l * (h * ‖q‖ ^ 2) ≤ 1 / 4) (ln : ∀ b, l * (h * ‖m b‖ ^ 2) ≤ t)
    (e1 : θ * (36 * γ₂) ≤ γ₁ / 48) (e2 : θ * (39 * γ₂) ≤ 1 / 4) (e3 : θ * (12 * γ₂ * ε) ≤ α / 4)
    (e4 : 16 * t ≤ γ₁ / 96) (e5 : 16 * t * ε ≤ α / 8) (e6 : 2 * (kM + 1) ^ 2 * t ≤ 1) (e7 : (kM + 2) * t ≤ 3 / 4) :
    ∑ b, (∫⁻ ξ, ENNReal.ofReal (exp (l * H b ξ)) ∂stdGaussian E) * ν {b} ≤
      ENNReal.ofReal (exp (l * ((kM + 2) * Bn - γ₁ / 96 * P - 1 / 4 * S - α / 8 * A +
        (C₁ + 4 * γ₂ * Module.finrank ℝ E) * h))) := by
  have θ0 : 0 ≤ θ := l0.trans hl
  have M0 : ∀ b, 0 ≤ M b := fun b => by rw [hM]; positivity
  obtain ⟨r, hr⟩ : ∃ r, r = l * (-(γ₁ / 48 * P) - 1 / 4 * S - α / 4 * A + (C₁ + 4 * γ₂ * Module.finrank ℝ E) * h) :=
    ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x : β → ℝ, x = fun b => l * (2 * h * ⟪q, m b⟫ + (kM + 1) * M b) := ⟨_, rfl⟩
  -- the refresh
  have a1 : ∀ b, ∫⁻ ξ, ENNReal.ofReal (exp (l * H b ξ)) ∂stdGaussian E ≤ ENNReal.ofReal (exp (x b + r)) := fun b => by
    have hc : l * (2 * γ₂ * h) ≤ 1 / 8 := by
      calc _ ≤ θ * (2 * γ₂ * 1) := by gcongr
        _ ≤ _ := by linarith
    refine (StepLyap.gauss_quad l0 (by positivity) hc (bb b) (hH b)).trans (ENNReal.ofReal_le_ofReal
      (exp_le_exp.mpr ?_))
    have k : l * ‖bb b‖ ^ 2 ≤ γ₁ / 48 * P + 1 / 4 * S + M b + α / 4 * A := by
      have M0 := M0 b
      calc _ ≤ θ * (36 * γ₂ * P + 39 * γ₂ * h * S + 36 * γ₂ * h * M b + 12 * γ₂ * ε * A) := by
            gcongr; exact hb b
        _ = θ * (36 * γ₂) * P + θ * (39 * γ₂) * h * S + θ * (36 * γ₂) * h * M b + θ * (12 * γ₂ * ε) * A := by ring
        _ ≤ γ₁ / 48 * P + 1 / 4 * 1 * S + 1 * 1 * M b + α / 4 * A := by
            have : θ * (36 * γ₂) ≤ 1 := by nlinarith [mul_nonneg θ0 g2]
            gcongr
        _ = _ := by ring
    have := mul_le_mul_of_nonneg_left k l0
    rw [hx, hr]
    beta_reduce
    nlinarith
  -- the batch
  have xb : ∀ b, |x b| ≤ 1 := fun b => by
    have i := abs_real_inner_le_norm q (m b)
    have j : 2 * h * |⟪q, m b⟫| ≤ h * ‖q‖ ^ 2 + h * ‖m b‖ ^ 2 := by
      calc _ ≤ 2 * h * (‖q‖ * ‖m b‖) := by gcongr
        _ ≤ _ := by nlinarith [mul_nonneg h0.le (sq_nonneg (‖q‖ - ‖m b‖))]
    have k : |2 * h * ⟪q, m b⟫ + (kM + 1) * M b| ≤ h * ‖q‖ ^ 2 + (kM + 2) * (h * ‖m b‖ ^ 2) := by
      have M0 := M0 b
      have M1 : M b ≤ h * ‖m b‖ ^ 2 := by rw [hM]; gcongr; nlinarith
      calc _ ≤ |2 * h * ⟪q, m b⟫| + |(kM + 1) * M b| := abs_add_le _ _
        _ = 2 * h * |⟪q, m b⟫| + (kM + 1) * M b := by
            rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * h), abs_of_nonneg (by positivity : 0 ≤ (kM + 1) * M b)]
        _ ≤ 2 * h * |⟪q, m b⟫| + (kM + 1) * (h * ‖m b‖ ^ 2) := by gcongr
        _ ≤ _ := by linarith
    rw [hx]; beta_reduce
    rw [abs_mul, abs_of_nonneg l0]
    have := ln b
    calc _ ≤ l * (h * ‖q‖ ^ 2 + (kM + 2) * (h * ‖m b‖ ^ 2)) := by gcongr
      _ = l * (h * ‖q‖ ^ 2) + (kM + 2) * (l * (h * ‖m b‖ ^ 2)) := by ring
      _ ≤ 1 / 4 + (kM + 2) * t := by gcongr
      _ ≤ _ := by linarith
  have x1 : ∑ b, ν.real {b} * x b = (kM + 1) * l * Bn := by
    have z : ∑ b, ν.real {b} * ⟪q, m b⟫ = 0 := by
      have := congrArg (fun u => ⟪q, u⟫) mean
      simpa [inner_sum, real_inner_smul_right] using this
    have : ∀ b, ν.real {b} * x b = 2 * h * l * (ν.real {b} * ⟪q, m b⟫) + (kM + 1) * l * (ν.real {b} * M b) := fun b => by
      rw [hx]; ring
    simp_rw [this]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, z, hB]; ring
  have x2 : ∑ b, ν.real {b} * x b ^ 2 ≤ l * (8 * t * (h * ‖q‖ ^ 2) + 2 * (kM + 1) ^ 2 * t * Bn) := by
    have m1 := mass ν
    calc _ ≤ ∑ b, (ν.real {b} * (l * (8 * t * (h * ‖q‖ ^ 2))) + l * (2 * (kM + 1) ^ 2 * t) * (ν.real {b} * M b)) := by
          refine sum_le_sum fun b _ => ?_
          have p : 0 ≤ ν.real {b} := measureReal_nonneg
          have M0 := M0 b
          have k : x b ^ 2 ≤ l * (8 * t * (h * ‖q‖ ^ 2)) + l * (2 * (kM + 1) ^ 2 * t) * M b := by
            have i : ⟪q, m b⟫ ^ 2 ≤ ‖q‖ ^ 2 * ‖m b‖ ^ 2 := by
              have := abs_real_inner_le_norm q (m b)
              calc _ = |⟪q, m b⟫| ^ 2 := (sq_abs _).symm
                _ ≤ (‖q‖ * ‖m b‖) ^ 2 := by gcongr
                _ = _ := by ring
            have ln := ln b
            have u : l * M b ≤ t := by
              calc l * M b = h * (l * (h * ‖m b‖ ^ 2)) := by rw [hM]; ring
                _ ≤ 1 * t := by gcongr
                _ = t := one_mul t
            calc x b ^ 2 = l ^ 2 * (2 * h * ⟪q, m b⟫ + (kM + 1) * M b) ^ 2 := by rw [hx]; ring
              _ ≤ l ^ 2 * (2 * (4 * h ^ 2 * ⟪q, m b⟫ ^ 2) + 2 * ((kM + 1) ^ 2 * M b ^ 2)) := by
                  gcongr; nlinarith [sq_nonneg (2 * h * ⟪q, m b⟫ - (kM + 1) * M b)]
              _ ≤ l ^ 2 * (2 * (4 * h ^ 2 * (‖q‖ ^ 2 * ‖m b‖ ^ 2)) + 2 * ((kM + 1) ^ 2 * M b ^ 2)) := by gcongr
              _ = l * (8 * (l * (h * ‖m b‖ ^ 2)) * (h * ‖q‖ ^ 2)) + l * (2 * (kM + 1) ^ 2 * (l * M b)) * M b := by ring
              _ ≤ _ := by gcongr
          calc _ ≤ ν.real {b} * (l * (8 * t * (h * ‖q‖ ^ 2)) + l * (2 * (kM + 1) ^ 2 * t) * M b) := by gcongr
            _ = _ := by ring
      _ = _ := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, m1, hB]; ring
  have B0 : 0 ≤ Bn := by rw [← hB]; exact sum_nonneg fun b _ => mul_nonneg measureReal_nonneg (M0 b)
  calc _ ≤ ∑ b, ENNReal.ofReal (exp (x b + r)) * ν {b} := by gcongr with b; exact a1 b
    _ ≤ _ := avg x xb r
    _ ≤ _ := by
      refine ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
      rw [x1, hr]
      refine (add_le_add_right x2 _).trans ?_
      have k : 8 * t * (h * ‖q‖ ^ 2) + 2 * (kM + 1) ^ 2 * t * Bn ≤ γ₁ / 96 * P + α / 8 * A + Bn := by
        calc _ ≤ 8 * t * (2 * P + 2 * ε * A) + 2 * (kM + 1) ^ 2 * t * Bn := by gcongr
          _ = 16 * t * P + 16 * t * ε * A + 2 * (kM + 1) ^ 2 * t * Bn := by ring
          _ ≤ γ₁ / 96 * P + α / 8 * A + 1 * Bn := by gcongr
          _ = _ := by ring
      have := mul_le_mul_of_nonneg_left k l0
      nlinarith

end RTS.GrowAverage
