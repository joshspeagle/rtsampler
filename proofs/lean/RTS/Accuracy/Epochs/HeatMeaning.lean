import RTS.Accuracy.Epochs.HeatResponse

/-!
# Heat of shuffled epochs, part 11: the meaning of the autocorrelation `r` (paper: `prop:epoch-heat`)

`drive γ h n` is the chain along one direction when it is driven by the errors `n 0, n 1, …` alone, without the noise of the refreshes, from
the state zero. If the errors are uncorrelated with the common second moment `s`, then `E x_k x_{k+d} = s ∑_{l<k} R(l) R(l+d)` (`corr_errors`).
For a stable step size the ratio of this moment to `E x_k²` converges to `r(d)` for `k → ∞` (`corr_limit`). So `r` is the autocorrelation
function of the position of the chain that is driven by the errors of independent batches alone.
-/

open MeasureTheory Finset Filter Topology Matrix

namespace RTS.EpoHeat

/-- The position and the velocity along one direction after `k` steps with the errors `n 0, n 1, …`, from zero and without other noise. -/
noncomputable def drive (γ h : ℝ) (n : ℕ → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => 0
  | k + 1 => stepM γ h *ᵥ drive γ h n k + n k • errV γ h

variable {γ h : ℝ}

theorem drive_eq (n : ℕ → ℝ) (k : ℕ) : drive γ h n k = ∑ i ∈ range k, n i • (stepM γ h ^ (k - 1 - i) *ᵥ errV γ h) := by
  induction k with
  | zero => simp [drive]
  | succ k ih =>
    rw [drive, ih, sum_range_succ, Matrix.mulVec_sum]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hk := mem_range.mp hi
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', show k - 1 - i + 1 = k + 1 - 1 - i by omega]
    · rw [show k + 1 - 1 - k = 0 by omega, pow_zero, Matrix.one_mulVec]

/-- The position is a sum of the errors with the responses as weights. -/
theorem drive_pos (n : ℕ → ℝ) (k : ℕ) : drive γ h n k 0 = ∑ i ∈ range k, n i * resp γ h (k - 1 - i) := by
  rw [drive_eq, Finset.sum_apply]; rfl

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ → Ω → ℝ} {s : ℝ}

/-- **Second moments of the position under uncorrelated errors.** -/
theorem corr_errors (L : ∀ i, MemLp (n i) 2 P) (v : ∀ i, ∫ ω, n i ω ^ 2 ∂P = s) (c : ∀ i j, i ≠ j → ∫ ω, n i ω * n j ω ∂P = 0) (k d : ℕ) :
    ∫ ω, drive γ h (fun i => n i ω) k 0 * drive γ h (fun i => n i ω) (k + d) 0 ∂P = s * ∑ l ∈ range k, resp γ h l * resp γ h (l + d) := by
  have I : ∀ i j, Integrable (fun ω => n i ω * n j ω) P := fun i j => (L i).integrable_mul (L j)
  have e : ∀ ω, drive γ h (fun i => n i ω) k 0 * drive γ h (fun i => n i ω) (k + d) 0 =
      ∑ i ∈ range k, ∑ j ∈ range (k + d), resp γ h (k - 1 - i) * resp γ h (k + d - 1 - j) * (n i ω * n j ω) := fun ω => by
    rw [drive_pos, drive_pos, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (I i j).const_mul _, ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hk := mem_range.mp hl
  rw [integral_finsetSum _ fun j _ => (I _ j).const_mul _, sum_eq_single (k - 1 - l)]
  · rw [integral_const_mul, show k - 1 - (k - 1 - l) = l by omega, show k + d - 1 - (k - 1 - l) = l + d by omega, ← v (k - 1 - l)]
    simp only [← sq]; ring
  · intro j _ hj
    rw [integral_const_mul, c _ _ (Ne.symm hj), mul_zero]
  · intro hj
    exact absurd (mem_range.mpr (by omega)) hj

/-- **`r` is an autocorrelation function**: for uncorrelated errors with the second moment `s > 0` and a stable step size, the ratio of
`E x_k x_{k+d}` to `E x_k²` converges to `r(d)`. -/
theorem corr_limit (hs : Stable γ h) (h0 : 0 < h) (s0 : 0 < s) (L : ∀ i, MemLp (n i) 2 P) (v : ∀ i, ∫ ω, n i ω ^ 2 ∂P = s)
    (c : ∀ i j, i ≠ j → ∫ ω, n i ω * n j ω ∂P = 0) (d : ℕ) :
    Tendsto (fun k => (∫ ω, drive γ h (fun i => n i ω) k 0 * drive γ h (fun i => n i ω) (k + d) 0 ∂P) /
      ∫ ω, drive γ h (fun i => n i ω) k 0 ^ 2 ∂P) atTop (𝓝 (autoc γ h d)) := by
  have l : ∀ d, Tendsto (fun k => ∑ l ∈ range k, resp γ h l * resp γ h (l + d)) atTop (𝓝 (∑' l, resp γ h l * resp γ h (l + d))) := fun d =>
    (summable_lag hs d).hasSum.tendsto_sum_nat
  have p := lag_pos hs h0
  have e0 : ∑' l, resp γ h l * resp γ h (l + 0) = ∑' l, resp γ h l ^ 2 := tsum_congr fun l => by rw [add_zero, sq]
  have q := (l d).div (l 0) (by rw [e0]; exact p.ne')
  rw [e0] at q
  refine q.congr fun k => ?_
  have e : ∫ ω, drive γ h (fun i => n i ω) k 0 ^ 2 ∂P = s * ∑ l ∈ range k, resp γ h l * resp γ h (l + 0) := by
    rw [← corr_errors L v c k 0]; simp only [add_zero, sq]
  rw [e, corr_errors L v c k d, mul_div_mul_left _ _ s0.ne']; rfl

end RTS.EpoHeat
