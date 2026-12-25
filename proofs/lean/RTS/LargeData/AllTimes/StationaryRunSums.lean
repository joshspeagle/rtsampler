import RTS.LargeData.CostLargeData.SumSecondMoment
/-!
# Sums along a stationary run (paper: `thm:long-langevin`)

A chain with the stationary law `μs` and a function `f` of the state with the stationary mean zero. Two copies of the chain with the same
random numbers come together: the mean square of the difference of the values of `f` after `n` steps is at most `c² (1 - r)^n`
(`BigCostPath.Near`).

* `stat_sum`: the second moment of the sum of `N` values along a stationary run is at most `4 c² N / r`. The autocovariance at the lag `n`
  is at most `c² √(1 - r)^n`, and these bounds have the sum of a geometric series.
-/
open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped ENNReal

namespace RTS.LngSum
open RandomStep RateTransport RateStationary RateEss BigCostSum BigCostPath
open GrowRuns (run)
open CostSequential (draws)

/-- Powers of a number below one, summed from the last one to the first one. -/
theorem geo_back {q : ℝ} (q0 : 0 ≤ q) (k : ℕ) : (∑ i ∈ range k, q ^ (k - i)) * (1 - q) ≤ q := by
  induction k with
  | zero => simpa using q0
  | succ k ih =>
    have e : ∑ i ∈ range (k + 1), q ^ (k + 1 - i) = q * ∑ i ∈ range k, q ^ (k - i) + q := by
      rw [sum_range_succ, mul_sum]
      congr 1
      · refine sum_congr rfl fun i hi => ?_
        have := mem_range.mp hi
        rw [show k + 1 - i = (k - i) + 1 by omega, pow_succ, mul_comm]
      · simp
    rw [e]
    have := mul_le_mul_of_nonneg_left ih q0
    linarith

variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {ρ : Measure W} [IsProbabilityMeasure ρ] {F : Z → W → Z} {f : Z → ℝ}
variable {μs : Measure Z} [IsProbabilityMeasure μs] {c r : ℝ}

/-- **The second moment of a sum along a stationary run** grows at most linearly with the number of steps. -/
theorem stat_sum (mF : Measurable fun q : Z × W => F q.1 q.2) (mf : Measurable f) (inv : Pk ρ F ∘ₘ μs = μs) (f2 : MemLp f 2 μs)
    (f0 : ∫ z, f z ∂μs = 0) (c0 : 0 ≤ c) (r0 : 0 < r) (r1 : r ≤ 1) (hs : Near ρ F f c r (μs.prod μs)) :
    (∀ i : ℕ, MemLp (fun o : Z × (ℕ → W) => f (run F o.1 o.2 i)) 2 (μs.prod (draws ρ))) ∧ ∀ k : ℕ,
      ∫ o : Z × (ℕ → W), (∑ j ∈ range k, f (run F o.1 o.2 (j + 1))) ^ 2 ∂μs.prod (draws ρ) ≤ k * (4 * c ^ 2 / r) := by
  obtain ⟨q0, q1, q2, -⟩ := gap_sq r0 r1
  have hA := (cov_close mF mf inv f2 f0 c0 r0 r1 hs hs).2.1
  obtain ⟨q, hq⟩ : ∃ q, q = √(1 - r) := ⟨_, rfl⟩
  rw [← hq] at q0 q1 q2 hA
  have fi : ∀ i : ℕ, MemLp f 2 ((Pk ρ F ^ i : Kernel Z Z) ∘ₘ μs) := fun i => by rw [inv_pow inv i]; exact f2
  have L : ∀ i : ℕ, MemLp (fun o : Z × (ℕ → W) => f (run F o.1 o.2 i)) 2 (μs.prod (draws ρ)) := fun i => (run_memLp mF mf μs i).mpr (fi i)
  refine ⟨L, fun k => ?_⟩
  -- the autocovariances
  have two : ∀ i n : ℕ, ∫ o : Z × (ℕ → W), f (run F o.1 o.2 i) * f (run F o.1 o.2 (i + n)) ∂μs.prod (draws ρ) ≤ c ^ 2 * q ^ n := fun i n => by
    rw [mean_two mF mf μs i n (fi _) (fi _), inv_pow inv i]
    exact (le_abs_self _).trans (hA n)
  induction k with
  | zero => simp
  | succ k ih =>
    have i1 : ∀ i, Integrable (fun o : Z × (ℕ → W) => f (run F o.1 o.2 (i + 1)) * f (run F o.1 o.2 (k + 1))) (μs.prod (draws ρ)) :=
      fun i => (L _).integrable_mul (L _)
    have M : MemLp (fun o : Z × (ℕ → W) => ∑ j ∈ range k, f (run F o.1 o.2 (j + 1))) 2 (μs.prod (draws ρ)) := memLp_finsetSum _ fun j _ => L (j + 1)
    have e : ∀ o : Z × (ℕ → W), (∑ j ∈ range (k + 1), f (run F o.1 o.2 (j + 1))) ^ 2 = (∑ j ∈ range k, f (run F o.1 o.2 (j + 1))) ^ 2 +
        f (run F o.1 o.2 (k + 1)) ^ 2 + 2 * ∑ j ∈ range k, f (run F o.1 o.2 (j + 1)) * f (run F o.1 o.2 (k + 1)) := fun o => by
      rw [sum_range_succ, ← sum_mul]; ring
    simp only [e]
    rw [int3 M.integrable_sq (L (k + 1)).integrable_sq ((integrable_finsetSum _ fun i _ => i1 i).const_mul 2), integral_const_mul,
      integral_finsetSum _ fun i _ => i1 i]
    have d : ∫ o : Z × (ℕ → W), f (run F o.1 o.2 (k + 1)) ^ 2 ∂μs.prod (draws ρ) ≤ c ^ 2 := by
      have := two (k + 1) 0
      simpa only [add_zero, pow_zero, mul_one, ← pow_two] using this
    have v : ∑ i ∈ range k, ∫ o : Z × (ℕ → W), f (run F o.1 o.2 (i + 1)) * f (run F o.1 o.2 (k + 1)) ∂μs.prod (draws ρ) ≤
        ∑ i ∈ range k, c ^ 2 * q ^ (k - i) := sum_le_sum fun i hi => by
      have := two (i + 1) (k - i)
      rwa [show i + 1 + (k - i) = k + 1 by have := mem_range.mp hi; omega] at this
    have g := geo_back q0 k
    rw [← mul_sum] at v
    obtain ⟨G, hG⟩ : ∃ G, G = ∑ i ∈ range k, q ^ (k - i) := ⟨_, rfl⟩
    rw [← hG] at v g
    have b : 1 + 2 * G ≤ 4 / r := by
      rw [le_div_iff₀ r0]
      have r' : r = (1 - q) * (1 + q) := by linarith [q2, (by ring : (1 - q) * (1 + q) = 1 - q ^ 2)]
      have g' : (1 + 2 * G) * (1 - q) ≤ 1 + q := by linarith
      calc (1 + 2 * G) * r = (1 + 2 * G) * (1 - q) * (1 + q) := by rw [r']; ring
        _ ≤ (1 + q) * (1 + q) := by gcongr
        _ ≤ 4 := by nlinarith
    have w : c ^ 2 * (1 + 2 * G) ≤ 4 * c ^ 2 / r := by
      calc _ ≤ c ^ 2 * (4 / r) := by gcongr
        _ = _ := by ring
    push_cast
    linarith

end RTS.LngSum
