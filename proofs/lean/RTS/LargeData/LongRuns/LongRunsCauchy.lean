import RTS.LargeData.LongRuns.LongRunTheorem
import RTS.LargeData.Window.WarmUpWindowExample

/-!
# Long runs for a loss that is not convex (paper: `prop:long-runs`)

`BigDataEx` treats a location parameter with Cauchy errors. Its data sets satisfy all assumptions of `BigLong.window` and of `BigLongEver.always`, with constants that do not depend on
the number `N = 2 n` of data.

* `rule`: the step `1 / N` satisfies the step rule;
* `cauchy_long`: runs of at most `N ^ (q + 1)` steps;
* `cauchy_ever`: the algorithm with the safeguard.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLongEx

open BigDefs BigWin BigDataEx BigDataBall BigWinNoise BigWarmEx BigLongAll
open BatchVar (pr)
open CutSharp (pp)

theorem one {n : ℕ} (n0 : 0 < n) : (Fintype.card (Fin n × Bool) : ℝ) * (1 / (n * 2)) = 1 := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  rw [card_two]; field_simp

/-- The step `1 / N` satisfies the step rule for batches of four data and the friction `0.7`. -/
theorem rule {n : ℕ} (n0 : 0 < n) : HalvesRule.Rule (Fin 2) (unif (Fin n × Bool)) (fun i => err (grad n) i 0) 0.7 (1 / (n * 2)) := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have c0 : 0 < Fintype.card (Fin n × Bool) := by simp; exact n0
  refine rule_of_le (B := 0.8) (by simp) unif_nonneg (unif_sum c0) (by positivity) (by norm_num) (fun i => ?_) (by norm_num)
  rw [err_mode (cauchy_data n), abs_of_pos (by positivity), norm_smul, norm_neg, norm_of_nonneg (Nat.cast_nonneg _), ← mul_assoc, mul_comm (1 / ((n : ℝ) * 2)), one n0, one_mul]
  rcases i with ⟨k, _ | _⟩ <;> simp only [grad, BigDataEx.val, BigDataEx.slope, ite_true, Bool.false_eq_true, ite_false, Real.norm_eq_abs] <;> norm_num [abs_le]

/-- **Long runs for the data sets with Cauchy errors**: batches of four data, the step `1 / N` with `N = 2 n`, the friction `0.7`, and a start at the mode with a standard normal
velocity. The step satisfies the step rule. There is a constant `C`, and for every accuracy `ε ≤ 1/2` and every `q` a number `n₀`, so that for `n ≥ n₀` and
`C log (1 / ε) N ≤ k ≤ N ^ (q + 1)` the state after `k` steps is close to the stationary law of the reference chain. -/
theorem cauchy_long : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ q : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (ν : Measure ((Fin 2 → Fin n × Bool) × (Fin 2 → Fin n × Bool))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (unif (Fin n × Bool))) b) ∧
      Win (grad n) 0 curvC 0 ν (1 / (n * 2)) 0.7 ((dirac 0).prod (stdGaussian ℝ)) 0.841 1.146 ε (C * log (1 / ε)) (((n : ℝ) * 2) ^ q) := by
  obtain ⟨a₁, C, C0, main⟩ := BigLong.window.{0, 0, 0} (E := ℝ) (J := Fin 2) (κ := 2) (l := 24 / 25) (ς := 16 / 25) (r := 1) (β₀ := 1) (β₁ := 1) (γ₀ := 0.7) (γ₁ := 0.7) (C₀ := 6)
    (by simp) one_pos (by norm_num)
  refine ⟨C, C0, fun ε ε0 ε1 q => ?_⟩
  obtain ⟨N₀, main⟩ := main ε ε0 ε1 q
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : N₀ ≤ n := (le_max_left _ _).trans hn
  have n0 : 0 < n := (le_max_right _ _).trans hn
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have n2 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  obtain ⟨ν, hν, law⟩ := batch_exists n n0
  refine ⟨ν, hν, law, ?_⟩
  have e1 := one n0
  have h := main (by have : Fintype.card (Fin n × Bool) = n * 2 := by simp
                     omega) (cauchy_data n) 0 (by simp) ν law (1 / (n * 2)) 0.7 e1.ge e1.le le_rfl le_rfl ((dirac 0).prod (stdGaussian ℝ))
    (start_le (by rw [card_two]; linarith) (by positivity) e1.le)
  rw [card_two] at h
  exact h.2.1 (rule n0)

/-- **The algorithm with the safeguard for the data sets with Cauchy errors**: batches of four data, the step `1 / N` with `N = 2 n`, the friction `0.7`, and a safeguard with a fixed
radius `r₀`. There is a constant `C`, and for every accuracy `ε ≤ 1/2` a number `n₀`, so that for `n ≥ n₀` the state after `k` steps is close to the stationary law of the reference
chain for every `k ≥ C log (1 / ε) N`, if the start has fourth moments of at most `6`. The start at the mode with a standard normal velocity is an example. -/
theorem cauchy_ever : ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (ν : Measure ((Fin 2 → Fin n × Bool) × (Fin 2 → Fin n × Bool))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (unif (Fin n × Bool))) b) ∧
      Ever (grad n) 0 curvC 0 ν (1 / (n * 2)) 0.7 r₀ 6 0.841 1.146 ε (C * log (1 / ε)) := by
  obtain ⟨a₁, r₀, C, r0, C0, main⟩ := BigLongEver.always.{0, 0, 0} (E := ℝ) (J := Fin 2) (κ := 2) (l := 24 / 25) (ς := 16 / 25) (r := 1) (β₀ := 1) (β₁ := 1) (γ₀ := 0.7) (γ₁ := 0.7)
    (C₀ := 6) (by simp) one_pos (by norm_num)
  refine ⟨r₀, C, r0, C0, fun ε ε0 ε1 => ?_⟩
  obtain ⟨A, A0, main⟩ := main ε ε0 ε1
  refine ⟨max ⌈A / r₀ ^ 4⌉₊ 1, fun n hn => ?_⟩
  have hn1 : A / r₀ ^ 4 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have n0 : 0 < n := (le_max_right _ _).trans hn
  obtain ⟨ν, hν, law⟩ := batch_exists n n0
  have e1 := one n0
  refine ⟨ν, hν, law, (main (cauchy_data n) 0 (by simp) ν law (1 / (n * 2)) 0.7 e1.ge e1.le le_rfl le_rfl r₀ r0 le_rfl ?_).2.1 (rule n0)⟩
  rw [div_le_iff₀ (by positivity)] at hn1
  rw [card_two]
  have : 0 ≤ (n : ℝ) * r₀ ^ 4 := by positivity
  linarith

end RTS.BigLongEx
