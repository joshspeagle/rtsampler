import RTS.Accuracy.Epochs.WordSecondOrderAlgebra

/-!
# The third-order coefficient of a word of batches (paper: `thm:epochs`)

The first-order coefficient of a letter is `L + N b`. All statements are modulo a subspace `K` that contains `L X` and `X N_b L`
for every `X`. For the mean under the reference law of an operator applied to a solution of the Poisson equation for a function
of the position these products vanish. `wt_three` is the third-order coefficient of a word. `mean_three` is its mean over a
random word for which the errors add up to zero and every letter has error zero in the mean. The only trace of the errors is
the mean of `-∑ S_j L S_j`, where `S_j` is the sum of the errors of the first `j` letters.
-/

open Finset

namespace RTS.EpoThird

open StepSplitting EpoAlg

variable {R : Type*} [Ring R] [Algebra ℝ R] {β Ω : Type*}

section step

/-- The part of the third-order coefficient of a step that is linear in the error. -/
noncomputable def lin3 (O A B : R) : R →ₗ[ℝ] R where
  toFun N := ((1 / 2 : ℝ) • (O * O) + O * A + (1 / 2 : ℝ) • (A * A)) * N + N * ((1 / 2 : ℝ) • (A * A) + A * O + (1 / 2 : ℝ) • (O * O)) +
    (O + A) * N * (A + O) + (1 / 2 : ℝ) • ((O + A) * (B * N + N * B) + (B * N + N * B) * (A + O)) +
    (1 / 6 : ℝ) • (B * B * N + B * N * B + N * B * B)
  map_add' x y := by simp only [mul_add, add_mul, smul_add]; abel
  map_smul' c x := by simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, smul_add]; module

theorem lin3_apply (O A B N : R) : lin3 O A B N =
    ((1 / 2 : ℝ) • (O * O) + O * A + (1 / 2 : ℝ) • (A * A)) * N + N * ((1 / 2 : ℝ) • (A * A) + A * O + (1 / 2 : ℝ) • (O * O)) +
    (O + A) * N * (A + O) + (1 / 2 : ℝ) • ((O + A) * (B * N + N * B) + (B * N + N * B) * (A + O)) +
    (1 / 6 : ℝ) • (B * B * N + B * N * B + N * B * B) := rfl

/-- **The third-order coefficient of a step with the error `N`**, relative to the step without error. -/
theorem step_three (O A B N : R) (c : B * N = N * B) : (pal (ex O) (ex A) (ex (B + N))).2.2 =
    (pal (ex O) (ex A) (ex B)).2.2 + lin3 O A B N +
      (1 / 4 : ℝ) • (((2 : ℝ) • O + (2 : ℝ) • A + B) * (N * N) + N * N * ((2 : ℝ) • O + (2 : ℝ) • A + B)) +
      (1 / 6 : ℝ) • (N * N * N) := by
  have c' : ∀ x, N * (B * x) = B * (N * x) := fun x => by rw [← mul_assoc, ← c, mul_assoc]
  rw [lin3_apply]
  simp only [pal, tr, ex, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add, c', ← c]
  module

end step

variable {T : β → R × R × R} {L : R} {N : β → R}

/-- The sum of `j N_j` over the positions `j = 1, 2, …` of the word. -/
noncomputable def mom (N : β → R) (u : List β) : R := (1 / 2 : ℝ) • ((u.length : ℝ) • (u.map N).sum + lag N u + (u.map N).sum)

theorem mom_cons (b : β) (u : List β) : mom N (b :: u) = mom N u + (N b + (u.map N).sum) := by
  simp only [mom, lag, List.map_cons, List.sum_cons, List.length_cons]; push_cast; module

/-- A weighted sum of the errors. -/
noncomputable def lw (N : β → R) : List β → R
  | [] => 0
  | b :: u => lw N u + ((u.length : ℝ) ^ 2 / 2 + u.length / 2) • N b

/-- The sum of `(j - i) N_i L N_j` over the pairs `i < j` of positions in the word. -/
noncomputable def cr (L : R) (N : β → R) : List β → R
  | [] => 0
  | b :: u => cr L N u + N b * L * mom N u

omit [Algebra ℝ R] in
theorem take_cons (b : β) (u : List β) (j : ℕ) : (((b :: u).take (j + 1)).map N).sum = N b + ((u.take j).map N).sum := by
  rw [List.take_succ_cons, List.map_cons, List.sum_cons]

theorem mom_take (u : List β) : mom N u = ∑ j ∈ range u.length, ((u.map N).sum - ((u.take j).map N).sum) := by
  induction u with
  | nil => simp [mom, lag]
  | cons b u ih =>
    rw [mom_cons, ih, List.length_cons, sum_range_succ']
    simp only [take_cons, List.take_zero, List.map_nil, List.sum_nil, sub_zero, List.map_cons, List.sum_cons, add_sub_add_left_eq_sub]

/-- Summation by parts over the word. -/
theorem cr_take (u : List β) : cr L N u =
    ∑ j ∈ range u.length, ((u.take j).map N).sum * L * ((u.map N).sum - ((u.take j).map N).sum) := by
  induction u with
  | nil => simp [cr]
  | cons b u ih =>
    rw [cr, ih, mom_take, List.length_cons, sum_range_succ']
    simp only [take_cons, List.take_zero, List.map_nil, List.sum_nil, zero_mul, add_zero, List.map_cons, List.sum_cons,
      add_sub_add_left_eq_sub, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [add_mul, add_mul, add_comm]

/-- The sum of `S_j L S_j`, where `S_j` is the sum of the errors of the first `j` letters. -/
noncomputable def acc (L : R) (N : β → R) (u : List β) : R :=
  ∑ j ∈ range u.length, ((u.take j).map N).sum * L * ((u.take j).map N).sum

theorem cr_acc {u : List β} (z : (u.map N).sum = 0) : cr L N u = -acc L N u := by
  rw [cr_take, z, acc, ← sum_neg_distrib]
  exact sum_congr rfl fun j _ => by rw [zero_sub, mul_neg]

section word
variable {K : Submodule ℝ R}

omit [Algebra ℝ R] in
theorem mem_sum [Module ℝ R] {K : Submodule ℝ R} (k2 : ∀ X b, X * N b * L ∈ K) (X : R) (u : List β) :
    X * (u.map N).sum * L ∈ K := by
  induction u with
  | nil => simp
  | cons b u ih => rw [List.map_cons, List.sum_cons, mul_add, add_mul]; exact K.add_mem (k2 X b) ih

theorem mem_lag (k2 : ∀ X b, X * N b * L ∈ K) (X : R) (u : List β) : X * lag N u * L ∈ K := by
  induction u with
  | nil => simp [lag]
  | cons b u ih =>
    rw [lag, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
    exact K.add_mem ih (K.sub_mem (mem_sum k2 X u) (K.smul_mem _ (k2 X b)))

/-- **The third-order coefficient of a word** modulo `K`. -/
theorem wt_three (k1 : ∀ X, L * X ∈ K) (k2 : ∀ X b, X * N b * L ∈ K) (h1 : ∀ b, (T b).1 = L + N b)
    (h2 : ∀ b, (T b).2.1 = (1 / 2 : ℝ) • ((T b).1 * (T b).1)) (comm : ∀ b c, N b * N c = N c * N b) (u : List β) :
    (wt T u).2.2 - (lw N u * L * L + cr L N u + (1 / 6 : ℝ) • ((u.map N).sum * (u.map N).sum * (u.map N).sum) +
      (u.map fun b => (T b).2.2 - (1 / 6 : ℝ) • (N b * N b * N b)).sum) ∈ K := by
  induction u with
  | nil => simp [wt, lw, cr]
  | cons b u ih =>
    have s2 := wt_two h1 (C := fun _ => 0) (fun b => by rw [h2, add_zero]) comm u
    have z : (u.map fun _ : β => (0 : R)).sum = 0 := by simp
    rw [z, add_zero] at s2
    have c := comm_sum comm b u
    have c' : ∀ x, (u.map N).sum * (N b * x) = N b * ((u.map N).sum * x) := fun x => by rw [← mul_assoc, c, mul_assoc]
    have key : (wt T (b :: u)).2.2 - (lw N (b :: u) * L * L + cr L N (b :: u) +
        (1 / 6 : ℝ) • (((b :: u).map N).sum * ((b :: u).map N).sum * ((b :: u).map N).sum) +
        ((b :: u).map fun b => (T b).2.2 - (1 / 6 : ℝ) • (N b * N b * N b)).sum) =
        ((wt T u).2.2 - (lw N u * L * L + cr L N u + (1 / 6 : ℝ) • ((u.map N).sum * (u.map N).sum * (u.map N).sum) +
          (u.map fun b => (T b).2.2 - (1 / 6 : ℝ) • (N b * N b * N b)).sum)) +
        L * ((wt T u).2.1 + (1 / 2 : ℝ) • ((T b).1 * (wt T u).1)) + ((u.length : ℝ) / 2) • (N b * (u.map N).sum * L) -
        (1 / 2 : ℝ) • (N b * lag N u * L) + ((u.length : ℝ) / 2) • (N b * N b * L) := by
      change (T b).2.2 + (T b).2.1 * (wt T u).1 + (T b).1 * (wt T u).2.1 + (wt T u).2.2 - _ = _
      rw [s2, h2, wt_one h1, h1, lw, cr, mom]
      simp only [List.map_cons, List.sum_cons, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc,
        smul_add, smul_sub, c', c]
      module
    rw [key]
    exact K.add_mem (K.sub_mem (K.add_mem (K.add_mem ih (k1 _)) (K.smul_mem _ (mem_sum k2 _ u))) (K.smul_mem _ (mem_lag k2 _ u)))
      (K.smul_mem _ (k2 _ b))

end word

section mean
variable [Fintype Ω] {p : Ω → ℝ}

theorem mean_lw : ∀ {m : ℕ} {v : Ω → Fin m → β}, (∀ i, ∑ ω, p ω • N (v ω i) = 0) → ∑ ω, p ω • lw N (List.ofFn (v ω)) = 0
  | 0, v, _ => by simp [lw]
  | m + 1, v, h => by
    have ih := mean_lw (v := fun ω i => v ω i.succ) fun i => h i.succ
    simp only [List.ofFn_succ, lw, List.length_ofFn, smul_add, sum_add_distrib, smul_comm (p _) ((m : ℝ) ^ 2 / 2 + m / 2)]
    rw [ih, ← smul_sum, h 0, smul_zero, add_zero]

theorem mean_sum {X : Ω → R} {P : R} : ∀ {m : ℕ} {v : Ω → Fin m → β}, (∀ i, ∑ ω, p ω • (X ω * N (v ω i)) = P) →
    ∑ ω, p ω • (X ω * ((List.ofFn (v ω)).map N).sum) = (m : ℝ) • P
  | 0, v, _ => by simp
  | m + 1, v, h => by
    have ih := mean_sum (v := fun ω i => v ω i.succ) fun i => h i.succ
    simp only [List.ofFn_succ, List.map_cons, List.sum_cons, mul_add, smul_add, sum_add_distrib]
    rw [ih, h 0]; push_cast; module

/-- **The mean third-order coefficient of an epoch** modulo `K`. `F` is the part linear in the error and `D` the coefficient of
the step without error. -/
theorem mean_three {K : Submodule ℝ R} (p1 : ∑ ω, p ω = 1) {m : ℕ} {v : Ω → Fin m → β} {D : R} {F : R →ₗ[ℝ] R}
    (k1 : ∀ X, L * X ∈ K) (k2 : ∀ X b, X * N b * L ∈ K) (h1 : ∀ b, (T b).1 = L + N b)
    (h2 : ∀ b, (T b).2.1 = (1 / 2 : ℝ) • ((T b).1 * (T b).1))
    (h3 : ∀ b, (T b).2.2 = D + F (N b) + (1 / 4 : ℝ) • (L * (N b * N b) + N b * N b * L) + (1 / 6 : ℝ) • (N b * N b * N b))
    (comm : ∀ b c, N b * N c = N c * N b) (zero : ∀ ω, ∑ i, N (v ω i) = 0) (one : ∀ i, ∑ ω, p ω • N (v ω i) = 0) :
    ∑ ω, p ω • (wt T (List.ofFn (v ω))).2.2 - ((m : ℝ) • D - ∑ ω, p ω • acc L N (List.ofFn (v ω))) ∈ K := by
  have sz : ∀ ω, ((List.ofFn (v ω)).map N).sum = 0 := fun ω => by rw [List.map_ofFn, List.sum_ofFn]; exact zero ω
  -- the letters
  have ls : ∀ ω, ((List.ofFn (v ω)).map fun b => (T b).2.2 - (1 / 6 : ℝ) • (N b * N b * N b)).sum -
      ((m : ℝ) • D + ∑ i, F (N (v ω i))) ∈ K := fun ω => by
    rw [List.map_ofFn, List.sum_ofFn]
    have : ∑ i, ((fun b => (T b).2.2 - (1 / 6 : ℝ) • (N b * N b * N b)) ∘ v ω) i - ((m : ℝ) • D + ∑ i, F (N (v ω i))) =
        ∑ i, (1 / 4 : ℝ) • (L * (N (v ω i) * N (v ω i)) + N (v ω i) * N (v ω i) * L) := by
      have d : (m : ℝ) • D = ∑ _i : Fin m, D := by
        rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ]
      rw [d, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      change (T (v ω i)).2.2 - _ - _ = _
      rw [h3]; abel
    rw [this]
    exact K.sum_mem fun i _ => K.smul_mem _ (K.add_mem (k1 _) (k2 _ _))
  have fz : ∑ ω, p ω • ∑ i, F (N (v ω i)) = 0 := by
    simp only [smul_sum]
    rw [Finset.sum_comm]
    exact sum_eq_zero fun i _ => by simp only [← map_smul]; rw [← _root_.map_sum, one, map_zero]
  have a := K.sum_mem (t := univ) (f := fun ω => p ω • ((wt T (List.ofFn (v ω))).2.2 - (lw N (List.ofFn (v ω)) * L * L +
    -acc L N (List.ofFn (v ω)) + ((m : ℝ) • D + ∑ i, F (N (v ω i)))))) fun ω _ => K.smul_mem _ (by
      have := K.add_mem (wt_three k1 k2 h1 h2 comm (List.ofFn (v ω))) (ls ω)
      rw [sz, cr_acc (sz ω)] at this
      convert this using 1
      simp only [mul_zero, smul_zero]; abel)
  convert a using 1
  have l0 : ∑ ω, p ω • (lw N (List.ofFn (v ω)) * L * L) = 0 := by
    have := congrArg (fun x => x * L * L) (mean_lw one)
    simpa only [sum_mul, smul_mul_assoc, zero_mul] using this
  have d1 : ∑ ω, p ω • ((m : ℝ) • D) = (m : ℝ) • D := by rw [← sum_smul, p1, one_smul]
  simp only [smul_sub, smul_add, smul_neg, sum_sub_distrib, sum_add_distrib, sum_neg_distrib]
  rw [l0, fz, d1]
  module

end mean

end RTS.EpoThird
