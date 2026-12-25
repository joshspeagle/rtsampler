import Mathlib

/-!
# Power iteration (paper: `lem:power`)

`l i` are the eigenvalues of a positive semidefinite matrix and `a i` the squared coefficients of the start in an eigenbasis.
-/

open Finset

namespace RTS.PowerIter

variable {ι : Type*} [Fintype ι] {a l : ι → ℝ}

/-- The moments `⟨u, H^k u⟩` of the start. -/
def mom (a l : ι → ℝ) (k : ℕ) : ℝ := ∑ i, a i * l i ^ k

theorem mom_nonneg (a0 : ∀ i, 0 ≤ a i) (l0 : ∀ i, 0 ≤ l i) (k : ℕ) : 0 ≤ mom a l k :=
  sum_nonneg fun i _ => mul_nonneg (a0 i) (pow_nonneg (l0 i) k)

/-- The moments are log-convex. -/
theorem mom_sq (a0 : ∀ i, 0 ≤ a i) (l0 : ∀ i, 0 ≤ l i) (k : ℕ) : mom a l (k + 1) ^ 2 ≤ mom a l k * mom a l (k + 2) := by
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => mul_nonneg (a0 i) (pow_nonneg (l0 i) _))
    (fun i _ => mul_nonneg (a0 i) (pow_nonneg (l0 i) _)) fun i _ => le_of_eq (by ring)

/-- For a unit start, the moment of order `n + 1` is at most the power `n + 1` of the last ratio of
successive moments. -/
theorem power_sum (a0 : ∀ i, 0 ≤ a i) (a1 : ∑ i, a i = 1) (l0 : ∀ i, 0 ≤ l i) (n : ℕ) (hn : 0 < mom a l n) :
    mom a l (n + 1) ≤ (mom a l (n + 1) / mom a l n) ^ (n + 1) := by
  obtain ⟨r, hr⟩ : ∃ r, r = mom a l (n + 1) / mom a l n := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (mom_nonneg a0 l0 _) hn.le
  have rn : mom a l (n + 1) = r * mom a l n := by rw [hr, div_mul_cancel₀ _ hn.ne']
  rw [← hr]
  -- ratios of successive moments do not decrease
  have down : ∀ j, j ≤ n → mom a l (n - j + 1) ≤ r * mom a l (n - j) := fun j => by
    induction j with
    | zero => intro _; simpa using rn.le
    | succ j ih =>
      intro hj
      obtain ⟨k, hk⟩ : ∃ k, n - (j + 1) = k := ⟨_, rfl⟩
      have e : n - j = k + 1 := by omega
      have i1 := ih (by omega)
      rw [e] at i1
      rw [hk]
      have s := mom_sq a0 l0 k
      have m0 := mom_nonneg a0 l0 k
      rcases (mom_nonneg a0 l0 (k + 1)).eq_or_lt with z | z
      · rw [← z]; exact mul_nonneg r0 m0
      · have : mom a l (k + 1) ^ 2 ≤ mom a l k * (r * mom a l (k + 1)) := s.trans (mul_le_mul_of_nonneg_left i1 m0)
        nlinarith
  have up : ∀ k, k ≤ n + 1 → mom a l k ≤ r ^ k := fun k => by
    induction k with
    | zero => intro _; simp [mom, a1]
    | succ k ih =>
      intro hk
      have d := down (n - k) (by omega)
      rw [show n - (n - k) = k by omega] at d
      calc _ ≤ r * mom a l k := d
        _ ≤ r * r ^ k := mul_le_mul_of_nonneg_left (ih (by omega)) r0
        _ = _ := by ring
  exact up (n + 1) le_rfl

/-- **Power iteration.** For a unit start, the Rayleigh quotient `r` after some steps is at most the largest eigenvalue, and
`r ^ (n+1)` is at least `a i * l i ^ (n+1)` for every `i`. -/
theorem power (a0 : ∀ i, 0 ≤ a i) (a1 : ∑ i, a i = 1) (l0 : ∀ i, 0 ≤ l i) (n : ℕ) (hn : 0 < mom a l n) {M : ℝ} (hM : ∀ i, l i ≤ M) :
    mom a l (n + 1) / mom a l n ≤ M ∧ ∀ i, a i * l i ^ (n + 1) ≤ (mom a l (n + 1) / mom a l n) ^ (n + 1) := by
  refine ⟨?_, fun i => (single_le_sum (f := fun i => a i * l i ^ (n + 1)) (fun i _ =>
    mul_nonneg (a0 i) (pow_nonneg (l0 i) _)) (mem_univ i)).trans (power_sum a0 a1 l0 n hn)⟩
  rw [div_le_iff₀ hn, mom, mom, mul_sum]
  refine sum_le_sum fun i _ => ?_
  calc _ = l i * (a i * l i ^ n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hM i) (mul_nonneg (a0 i) (pow_nonneg (l0 i) _))

end RTS.PowerIter
