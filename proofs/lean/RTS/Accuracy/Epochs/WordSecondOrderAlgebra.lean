import RTS.Directional.MiniBatchStep.PalindromicStepExpansion

/-!
# The second-order coefficient of a word of batches (paper: `thm:epochs`)

The expansions of the letters are triples in an algebra, and `wt` multiplies them in the order of the word. The first-order
coefficients are `L + N b`, where the errors `N b` commute with each other. `wt_two` gives the second-order coefficient of a
word: half the square of the first one, the terms `C b` of the letters, and the commutator of `L` with `lag N u`, the only term
that depends on the order. `mean_two` is the mean over a random word for which the sum of the errors has mean zero.
-/

open Finset

namespace RTS.EpoAlg

open StepSplitting

variable {R : Type*} [Ring R] [Algebra ℝ R] {β Ω : Type*}

/-- The coefficients of a word. -/
def wt (T : β → R × R × R) : List β → R × R × R
  | [] => (0, 0, 0)
  | b :: u => tr (T b) (wt T u)

/-- The sum of `N_j - N_i` over the pairs `i < j` of positions in the word. -/
noncomputable def lag (N : β → R) : List β → R
  | [] => 0
  | b :: u => lag N u + ((u.map N).sum - (u.length : ℝ) • N b)

variable {T : β → R × R × R} {L : R} {N C : β → R}

theorem wt_one (h1 : ∀ b, (T b).1 = L + N b) (u : List β) : (wt T u).1 = (u.length : ℝ) • L + (u.map N).sum := by
  induction u with
  | nil => simp [wt]
  | cons b u ih =>
    change (T b).1 + (wt T u).1 = _
    rw [ih, h1, List.map_cons, List.sum_cons, List.length_cons]; push_cast; module

omit [Algebra ℝ R] in
theorem comm_sum (comm : ∀ b c, N b * N c = N c * N b) (b : β) (u : List β) :
    (u.map N).sum * N b = N b * (u.map N).sum := by
  induction u with
  | nil => simp
  | cons c u ih => rw [List.map_cons, List.sum_cons, add_mul, mul_add, ih, comm]

/-- **The second-order coefficient of a word.** -/
theorem wt_two (h1 : ∀ b, (T b).1 = L + N b) (h2 : ∀ b, (T b).2.1 = (1 / 2 : ℝ) • ((T b).1 * (T b).1) + C b)
    (comm : ∀ b c, N b * N c = N c * N b) (u : List β) :
    (wt T u).2.1 = (1 / 2 : ℝ) • ((wt T u).1 * (wt T u).1) + (u.map C).sum + (1 / 2 : ℝ) • (L * lag N u - lag N u * L) := by
  induction u with
  | nil => simp [wt, lag]
  | cons b u ih =>
    change (T b).2.1 + (T b).1 * (wt T u).1 + (wt T u).2.1 = (1 / 2 : ℝ) • (((T b).1 + (wt T u).1) * ((T b).1 + (wt T u).1)) + _ +
      (1 / 2 : ℝ) • (L * (lag N u + ((u.map N).sum - (u.length : ℝ) • N b)) -
        (lag N u + ((u.map N).sum - (u.length : ℝ) • N b)) * L)
    rw [ih, h2, wt_one h1, h1, List.map_cons, List.sum_cons]
    simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, comm_sum comm b u]
    module

/-- **The mean second-order coefficient** of a random word of length `m` for which the sum of the errors has mean zero. -/
theorem mean_two [Fintype Ω] {p : Ω → ℝ} (p1 : ∑ ω, p ω = 1) {w : Ω → List β} {m : ℕ} (hm : ∀ ω, (w ω).length = m)
    (h1 : ∀ b, (T b).1 = L + N b) (h2 : ∀ b, (T b).2.1 = (1 / 2 : ℝ) • ((T b).1 * (T b).1) + C b)
    (comm : ∀ b c, N b * N c = N c * N b) (zero : ∑ ω, p ω • ((w ω).map N).sum = 0) :
    ∑ ω, p ω • (wt T (w ω)).2.1 = ((m : ℝ) ^ 2 / 2) • (L * L) +
      ∑ ω, p ω • ((1 / 2 : ℝ) • (((w ω).map N).sum * ((w ω).map N).sum) + ((w ω).map C).sum) +
      (1 / 2 : ℝ) • (L * (∑ ω, p ω • lag N (w ω)) - (∑ ω, p ω • lag N (w ω)) * L) := by
  have ex : ∀ ω, p ω • (wt T (w ω)).2.1 = p ω • (((m : ℝ) ^ 2 / 2) • (L * L)) +
      ((m / 2 : ℝ) • (L * (p ω • ((w ω).map N).sum)) + (m / 2 : ℝ) • ((p ω • ((w ω).map N).sum) * L)) +
      p ω • ((1 / 2 : ℝ) • (((w ω).map N).sum * ((w ω).map N).sum) + ((w ω).map C).sum) +
      ((1 / 2 : ℝ) • (L * (p ω • lag N (w ω))) - (1 / 2 : ℝ) • ((p ω • lag N (w ω)) * L)) := fun ω => by
    rw [wt_two h1 h2 comm, wt_one h1, hm]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]; module
  have s1 : ∑ ω, p ω • (((m : ℝ) ^ 2 / 2) • (L * L)) = ((m : ℝ) ^ 2 / 2) • (L * L) := by rw [← sum_smul, p1, one_smul]
  have s2 : ∑ ω, ((m / 2 : ℝ) • (L * (p ω • ((w ω).map N).sum)) + (m / 2 : ℝ) • ((p ω • ((w ω).map N).sum) * L)) = 0 := by
    rw [sum_add_distrib, ← smul_sum, ← smul_sum, ← mul_sum, ← sum_mul, zero]; simp
  have s3 : ∑ ω, ((1 / 2 : ℝ) • (L * (p ω • lag N (w ω))) - (1 / 2 : ℝ) • ((p ω • lag N (w ω)) * L)) =
      (1 / 2 : ℝ) • (L * (∑ ω, p ω • lag N (w ω)) - (∑ ω, p ω • lag N (w ω)) * L) := by
    rw [sum_sub_distrib, ← smul_sum, ← smul_sum, ← mul_sum, ← sum_mul, smul_sub]
  simp only [ex]
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, s1, s2, s3, add_zero]

/-- Reversing the word changes the sign of `lag`. -/
theorem lag_rev (u : List β) : lag N u.reverse = -lag N u := by
  have app : ∀ (u : List β) (b : β), lag N (u ++ [b]) = lag N u + ((u.length : ℝ) • N b - (u.map N).sum) := fun u b => by
    induction u with
    | nil => simp [lag]
    | cons c u ih =>
      rw [List.cons_append, lag, ih, lag, List.map_append, List.sum_append, List.length_append, List.map_cons, List.sum_cons,
        List.length_cons]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil]
      push_cast; module
  induction u with
  | nil => simp [lag]
  | cons b u ih =>
    rw [List.reverse_cons, app, ih, lag, List.length_reverse, ((List.reverse_perm u).map N).sum_eq]; abel

end RTS.EpoAlg
