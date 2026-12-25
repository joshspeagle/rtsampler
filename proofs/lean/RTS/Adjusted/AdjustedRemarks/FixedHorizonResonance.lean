import RTS.Adjusted.Jitter.JitterAutocorrelation
import RTS.Adjusted.Jitter.TrajectoryJitter

/-!
# Resonances of a fixed horizon and discrete jitter (paper: running text of section 4 before `prop:jitter`)

`JitterLaw.T Λ w` is the transition of one harmonic mode of relative frequency `w` when the trajectory angle has the law `Λ`
and the velocity is refreshed. For a fixed angle `ϑ` with `w ϑ = k π` the square `x²` never changes (`resonance`). For the
uniform law on the angles `φ, 2 φ, …, 2 K φ` with `0 < φ < π`, both autocorrelations are below one in absolute value
(`discrete`).
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace RTS.TextAdjJitter

open JitterLaw

/-- A fixed horizon at a resonance `w ϑ = k π` freezes `x²`, and it freezes `x` as well when `k` is even. -/
theorem resonance {w ϑ : ℝ} {k : ℕ} (h : w * ϑ = k * π) (x v : ℝ) :
    (cos (w * ϑ) * x + sin (w * ϑ) * v) ^ 2 = x ^ 2 ∧ (Even k → cos (w * ϑ) * x + sin (w * ϑ) * v = x) ∧
      ρ₂ (Measure.dirac ϑ) w = 1 := by
  have s : sin (w * ϑ) = 0 := by rw [h]; exact sin_nat_mul_pi k
  have c : cos (w * ϑ) ^ 2 = 1 := by nlinarith [sin_sq_add_cos_sq (w * ϑ)]
  refine ⟨by rw [s, zero_mul, add_zero, mul_pow, c, one_mul], fun hk => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := hk
    have : cos (w * ϑ) = 1 := by
      rw [h, show ((m + m : ℕ) : ℝ) * π = m * (2 * π) by push_cast; ring]; exact cos_nat_mul_two_pi m
    rw [s, this]; ring
  · rw [ρ₂, integral_dirac]; exact c

/-- The uniform law of the angles `φ, 2 φ, …, n φ`. -/
noncomputable def steps (φ : ℝ) (n : ℕ) : Measure ℝ := (n : ENNReal)⁻¹ • ∑ k ∈ range n, Measure.dirac ((k + 1 : ℝ) * φ)

theorem steps_prob {φ : ℝ} {n : ℕ} (hn : 0 < n) : IsProbabilityMeasure (steps φ n) := ⟨by
  simp only [steps, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply, measure_univ, sum_const, card_range,
      nsmul_eq_mul,
    mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)⟩

theorem integral_steps {φ : ℝ} {n : ℕ} (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ ϑ, f ϑ ∂steps φ n = (∑ k ∈ range n, f ((k + 1 : ℝ) * φ)) / n := by
  rw [steps, integral_smul_measure, integral_finsetSum_measure fun k _ => integrable_dirac (by simp)]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]
  ring

/-- Uniform jitter of the step count breaks every resonance: for a step angle `0 < φ < π` the lag-`j` autocorrelations of `x` and
`x²` are the `j`th powers of numbers `ρ₁ ∈ (-1, 1)` and `ρ₂ ∈ [0, 1)`, and `ρ₁` is the value of `eq:jitter-discrete`. -/
theorem discrete {φ : ℝ} (h0 : 0 < φ) (hπ : φ < π) {K : ℕ} (hK : 0 < K) :
    |ρ₁ (steps φ (2 * K)) 1| < 1 ∧ 0 ≤ ρ₂ (steps φ (2 * K)) 1 ∧ ρ₂ (steps φ (2 * K)) 1 < 1 ∧
      ρ₁ (steps φ (2 * K)) 1 = sin (K * φ) * cos ((2 * K + 1) * φ / 2) / (2 * K * sin (φ / 2)) ∧
      ∀ j : ℕ, (∫ x, x * ((T (steps φ (2 * K)) 1)^[j] fun x => x) x ∂gaussianReal 0 1) / ∫ x, x ^ 2 ∂gaussianReal 0 1 =
          ρ₁ (steps φ (2 * K)) 1 ^ j ∧
        (∫ x, (x ^ 2 - 1) * ((T (steps φ (2 * K)) 1)^[j] fun x => x ^ 2 - 1) x ∂gaussianReal 0 1) /
          ∫ x, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = ρ₂ (steps φ (2 * K)) 1 ^ j := by
  have n0 : 0 < 2 * K := by omega
  have N0 : (0 : ℝ) < ((2 * K : ℕ) : ℝ) := by exact_mod_cast n0
  haveI := steps_prob (φ := φ) n0
  have s0 : 0 < sin φ := sin_pos_of_pos_of_lt_pi h0 hπ
  have c1 : cos φ ^ 2 < 1 := by nlinarith [sin_sq_add_cos_sq φ]
  have a1 : |cos φ| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; exact c1
  have e1 : ρ₁ (steps φ (2 * K)) 1 = (∑ k ∈ range (2 * K), cos ((k + 1 : ℝ) * φ)) / ((2 * K : ℕ) : ℝ) := by
    rw [ρ₁]; simp only [one_mul]; exact integral_steps _ continuous_cos
  have e2 : ρ₂ (steps φ (2 * K)) 1 = (∑ k ∈ range (2 * K), cos ((k + 1 : ℝ) * φ) ^ 2) / ((2 * K : ℕ) : ℝ) := by
    rw [ρ₂]; simp only [one_mul]; exact integral_steps (fun x => cos x ^ 2) (by fun_prop)
  have m0 : (0 : ℕ) ∈ range (2 * K) := mem_range.mpr n0
  have S1 : ∑ k ∈ range (2 * K), |cos ((k + 1 : ℝ) * φ)| < ((2 * K : ℕ) : ℝ) := by
    have := sum_lt_sum (s := range (2 * K)) (f := fun k : ℕ => |cos ((k + 1 : ℝ) * φ)|) (g := fun _ => (1 : ℝ))
      (fun k _ => abs_cos_le_one _) ⟨0, m0, by simpa using a1⟩
    simpa using this
  have S2 : ∑ k ∈ range (2 * K), cos ((k + 1 : ℝ) * φ) ^ 2 < ((2 * K : ℕ) : ℝ) := by
    have := sum_lt_sum (s := range (2 * K)) (f := fun k : ℕ => cos ((k + 1 : ℝ) * φ) ^ 2) (g := fun _ => (1 : ℝ))
      (fun k _ => cos_sq_le_one _) ⟨0, m0, by simpa using c1⟩
    simpa using this
  refine ⟨?_, ?_, ?_, ?_, fun j => autocorrelation _ _ j⟩
  · rw [e1, abs_div, abs_of_pos N0, div_lt_one N0]
    exact (abs_sum_le_sum_abs _ _).trans_lt S1
  · rw [e2]; positivity
  · rw [e2, div_lt_one N0]; exact S2
  · have := RTS.jitter_discrete (φ := φ) hK (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
    rw [e1, ← this]; push_cast; ring

end RTS.TextAdjJitter
