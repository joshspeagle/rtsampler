import RTS.LargeData.LongRuns.LongRunWarmUp
import RTS.LargeData.Window.WarmUpWindowExample

/-!
# The warm-up and long runs for a loss that is not convex (paper: `prop:long-runs`(iii))

The data sets with Cauchy errors in `BigDataEx` satisfy all assumptions of `BigLongWarm.warm_ever` and of `BigLongWarm.warm`, with constants that do not depend on the number `N = 2 n` of
data. The power iteration uses the curvature `N 24 / 25` at the mode. There is a number `R` of batches for which the warm-up fails with probability at most `0.01`.

* `cauchy_warm_ever`: the algorithm with the safeguard;
* `cauchy_warm_long`: runs of at most `N ^ (q + 1)` steps without it.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLongWarmEx

open BigDefs BigWin BigDataEx BigDataBall BigWinNoise BigWarmEx BigLongAll
open ChainStep (mid)
open BatchVar (pr)
open CutSharp (pp)

/-- The number of batches in the examples makes the failure probability small. -/
theorem small {c : ℝ} (c0 : 0 < c) : exp (-(c * ⌈100 / c⌉₊)) ≤ 0.01 := by
  have a : 100 ≤ c * ⌈100 / c⌉₊ := by
    calc (100 : ℝ) = c * (100 / c) := by field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  calc exp (-(c * ⌈100 / c⌉₊)) ≤ exp (-100) := exp_le_exp.mpr (by linarith)
    _ = (exp 100)⁻¹ := exp_neg _
    _ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (100 : ℝ)])
    _ = 0.01 := by norm_num

theorem form (n : ℕ) (x : ℝ) : ⟪(((n : ℝ) * 2) • curvC) x, x⟫ = n * 2 * (24 / 25 * ‖x‖ ^ 2) := by rw [form_N, curvC_form]

/-- **The warm-up and the safeguard for the data sets with Cauchy errors.** There are a number `R` of batches and a fixed radius `r₀`, and for every accuracy `ε ≤ 1/2` a number `n₀`, so
that for `n ≥ n₀` the following holds except with probability `0.01`. The step of the warm-up is at least `β₀ / N`, and for every step between `β₀ / N` and it the algorithm with the
safeguard of radius `r₀` is close to the stationary law of the reference chain at every time after `C log (1 / ε) N` steps. The start is at the mode with a standard normal velocity. -/
theorem cauchy_warm_ever : ∃ (β₀ C₁ C r₀ : ℝ) (R : ℕ), 0 < β₀ ∧ 0 < C ∧ 0 < r₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (ν : Measure ((Fin 2 → Fin n × Bool) × (Fin 2 → Fin n × Bool))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (unif (Fin n × Bool))) b) ∧
      (WarmUp.draws R ν ℝ).real {ω | ¬ (β₀ ≤ n * 2 * WarmUp.step (fun i => err (grad n) i 0) (((n : ℝ) * 2) • curvC) 0.7 ω ∧
        ∀ h, β₀ ≤ n * 2 * h → h ≤ WarmUp.step (fun i => err (grad n) i 0) (((n : ℝ) * 2) • curvC) 0.7 ω →
          ∫⁻ z, ENNReal.ofReal ((√(n * 2) * ‖mid h z - 0‖) ^ 4 + ‖z.2‖ ^ 4) ∂((dirac (0 : ℝ)).prod (stdGaussian ℝ)) ≤ ENNReal.ofReal C₁ ∧
          Ever (grad n) 0 curvC 0 ν h 0.7 r₀ C₁ 0.841 1.146 ε (C * log (1 / ε)))} ≤ 0.01 := by
  obtain ⟨β₀, C₁, C, c, r₀, β0, C0, c0, r0, main⟩ := BigLongWarm.warm_ever.{0, 0, 0} (E := ℝ) (J := Fin 2) (κ := 2) (l := 24 / 25) (ς := 16 / 25) (r := 1) (γ₀ := 0.7) (γ₁ := 0.7)
    (C₀ := 0) (Λ := 24 / 25) (by simp) (by norm_num)
  refine ⟨β₀, C₁, C, r₀, ⌈100 / c⌉₊, β0, C0, r0, fun ε ε0 ε1 => ?_⟩
  obtain ⟨A, A0, main⟩ := main ε ε0 ε1
  refine ⟨max ⌈A / r₀ ^ 4⌉₊ 1, fun n hn => ?_⟩
  have hn1 : A / r₀ ^ 4 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hn)
  have n0 : 0 < n := (le_max_right _ _).trans hn
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨ν, hν, law⟩ := batch_exists n n0
  refine ⟨ν, hν, law, ?_⟩
  have h := main (cauchy_data n) 0 (by simp) ν law 0.7 le_rfl le_rfl (((n : ℝ) * 2) • curvC) (symm_N (cauchy_data n) _)
    (fun x hx => by rw [form]; have := norm_pos_iff.mpr hx; positivity) (fun x => by rw [form, card_two]; exact le_of_eq (by ring)) r₀ r0 le_rfl
    (by rw [div_le_iff₀ (by positivity)] at hn1
        rw [card_two]
        have : 0 ≤ (n : ℝ) * r₀ ^ 4 := by positivity
        linarith) ⌈100 / c⌉₊
  rw [card_two] at h
  exact h.trans (small c0)

/-- **The warm-up and long runs for the data sets with Cauchy errors**, without a safeguard. The setting is that of `cauchy_warm_ever`, for `C log (1 / ε) N ≤ k ≤ N ^ (q + 1)` steps. -/
theorem cauchy_warm_long : ∃ (β₀ β₁ C : ℝ) (R : ℕ), 0 < β₀ ∧ 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ q : ℕ, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ (ν : Measure ((Fin 2 → Fin n × Bool) × (Fin 2 → Fin n × Bool))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (unif (Fin n × Bool))) b) ∧
      (WarmUp.draws R ν ℝ).real {ω | ¬ (β₀ ≤ n * 2 * WarmUp.step (fun i => err (grad n) i 0) (((n : ℝ) * 2) • curvC) 0.7 ω ∧
        n * 2 * WarmUp.step (fun i => err (grad n) i 0) (((n : ℝ) * 2) • curvC) 0.7 ω ≤ β₁ ∧
        ∀ h, β₀ ≤ n * 2 * h → h ≤ WarmUp.step (fun i => err (grad n) i 0) (((n : ℝ) * 2) • curvC) 0.7 ω →
          Win (grad n) 0 curvC 0 ν h 0.7 ((dirac 0).prod (stdGaussian ℝ)) 0.841 1.146 ε (C * log (1 / ε)) (((n : ℝ) * 2) ^ q))} ≤ 0.01 := by
  obtain ⟨β₀, β₁, C, c, β0, C0, c0, main⟩ := BigLongWarm.warm.{0, 0, 0} (E := ℝ) (J := Fin 2) (κ := 2) (l := 24 / 25) (ς := 16 / 25) (r := 1) (γ₀ := 0.7) (γ₁ := 0.7)
    (C₀ := 0) (Λ := 24 / 25) (by simp) (by norm_num)
  refine ⟨β₀, β₁, C, ⌈100 / c⌉₊, β0, C0, fun ε ε0 ε1 q => ?_⟩
  obtain ⟨N₀, main⟩ := main ε ε0 ε1 q
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : N₀ ≤ n := (le_max_left _ _).trans hn
  have n0 : 0 < n := (le_max_right _ _).trans hn
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  obtain ⟨ν, hν, law⟩ := batch_exists n n0
  refine ⟨ν, hν, law, ?_⟩
  have h := main (by have : Fintype.card (Fin n × Bool) = n * 2 := by simp
                     omega) (cauchy_data n) 0 (by simp) ν law 0.7 le_rfl le_rfl (((n : ℝ) * 2) • curvC) (symm_N (cauchy_data n) _)
    (fun x hx => by rw [form]; have := norm_pos_iff.mpr hx; positivity) (fun x => by rw [form, card_two]; exact le_of_eq (by ring)) ⌈100 / c⌉₊
  rw [card_two] at h
  exact h.trans (small c0)

end RTS.BigLongWarmEx
