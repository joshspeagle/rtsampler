import RTS.LargeData.WarmUp.WarmUpTheorem
import RTS.Cost.CostLaw.CostUnderStepRule

/-!
# The number `κ` of `thm:warm-up` for errors along one direction

The errors of the scores are `a i • e` for a unit vector `e`, with mean zero and fourth moment `k` times the square of the
second moment. The largest eigenvalue of the mean estimate from one batch of `2 card J` draws then has the second moment
`1 + (k - 1) / (2 card J) + 1 / (card J (card J - 1))` times the square of its mean (`line`). For `k = 3`, the value of a normal
law, this is `1 + 2 / (2 card J - 2)` (`normal`), and `Spread` holds for exactly the numbers `κ` from there on (`spread_normal`).
`three` is a law on three points whose first four moments are those of the standard normal law. `num_thousand`, `num_total` and
`num_sixteen` are the numbers in the text after the theorem. `mono` says for every law of the noise that a number `κ` for the
excess over the cut at one step is also one at every larger step.
-/

open Finset Real
open RTS.CutSharp RTS.BatchVar RTS.WarmRule RTS.WarmUp
open scoped RealInnerProductSpace

namespace RTS.RevTSpread

/-! ### The probability for 1000 batches -/

/-- The first term of the probability in `thm:warm-up`(i) for 1000 batches and `κ ≤ 9`. -/
theorem num_thousand {κ : ℝ} (κ1 : 1 < κ) (κ9 : κ ≤ 9) : exp (-(1000 / (32 * κ - 29))) ≤ 0.03 := by
  have a : (3.6 : ℝ) ≤ 1000 / (32 * κ - 29) := by rw [le_div_iff₀ (by linarith)]; linarith
  have b : (5.86 : ℝ) ≤ exp 1.8 := by
    have := sum_le_exp_of_nonneg (x := 1.8) (by norm_num) 6
    refine le_trans ?_ this
    norm_num [Finset.sum_range_succ, Nat.factorial]
  calc exp (-(1000 / (32 * κ - 29))) ≤ exp (-3.6) := exp_le_exp.mpr (by linarith)
    _ = (exp 1.8 * exp 1.8)⁻¹ := by rw [← exp_add, ← exp_neg]; norm_num
    _ ≤ (5.86 * 5.86)⁻¹ := by gcongr
    _ ≤ 0.03 := by norm_num

/-- The probability in `thm:warm-up`(i) for 1000 batches, `κ ≤ 9` and at most `7 · 10⁶` dimensions. -/
theorem num_total {κ D : ℝ} (κ1 : 1 < κ) (κ9 : κ ≤ 9) (hD : D ≤ 7e6) :
    exp (-(1000 / (32 * κ - 29))) + 3.7e-6 * √D ≤ 0.04 := by
  have a := num_thousand κ1 κ9
  have b : √D ≤ 2650 := by rw [sqrt_le_left (by norm_num)]; exact hD.trans (by norm_num)
  linarith

/-! ### Errors along one direction -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] {ι : Type*} [Fintype ι] {w a : ι → ℝ} {e : E}

/-- The eigenvalue of the estimate from the half `β` along `e`, for the step one. -/
noncomputable def val {ι : Type*} (a : ι → ℝ) (β : J → ι) : ℝ :=
  1 / 2 * (1 / (Fintype.card J * (Fintype.card J - 1)) * ∑ j, (a (β j) - av a β) ^ 2)

theorem val_nonneg (hN : 2 ≤ Fintype.card J) (β : J → ι) : 0 ≤ val a β := by
  have n : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have d : (0:ℝ) < Fintype.card J * (Fintype.card J - 1) := mul_pos (by linarith) (by linarith)
  unfold val
  have := sum_nonneg fun j (_ : j ∈ univ) => sq_nonneg (a (β j) - av a β)
  positivity

theorem dev (β : J → ι) (j : J) : a (β j) • e - av (fun i => a i • e) β = (a (β j) - av a β) • e := by
  unfold av
  rw [← sum_smul, smul_smul, smul_eq_mul, sub_smul]

variable [DecidableEq J]

theorem half_form (β : J → ι) (x : E) : ⟪Rb (fun i => a i • e) 1 β x, x⟫ = val a β * ⟪e, x⟫ ^ 2 := by
  change ⟪(1 / 2 : ℝ) • Zh (fun i => a i • e) 1 β x, x⟫ = _
  rw [real_inner_smul_left, Zh_form]
  simp only [dev, real_inner_smul_left, mul_pow, ← sum_mul]
  unfold val
  ring

theorem inner_le (e1 : ‖e‖ = 1) (x : E) : ⟪e, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
  have k := abs_real_inner_le_norm e x
  rw [e1, one_mul] at k
  exact sq_le_sq' (abs_le.mp k).1 (abs_le.mp k).2

variable [FiniteDimensional ℝ E]

/-- The largest eigenvalue of the estimate from one half. -/
theorem top_eq (hN : 2 ≤ Fintype.card J) (e1 : ‖e‖ = 1) (β : J → ι) : HalvesRule.top (fun i => a i • e) β = val a β := by
  refine le_antisymm (CostRule.lmax_le_of (HalvesRule.Rb_sym 1 β) (val_nonneg hN β) fun x => ?_) ?_
  · rw [half_form]
    exact mul_le_mul_of_nonneg_left (inner_le e1 x) (val_nonneg hN β)
  · have k := lmax_le (HalvesRule.Rb_sym (ξ := fun i => a i • e) 1 β) e
    rw [half_form, real_inner_self_eq_norm_sq, e1] at k
    unfold HalvesRule.top
    simpa using k

/-- The largest eigenvalue of the mean of the two estimates. -/
theorem both_eq (hN : 2 ≤ Fintype.card J) (e1 : ‖e‖ = 1) (c : (J → ι) × (J → ι)) :
    HalvesRule.both (fun i => a i • e) c = (val a c.1 + val a c.2) / 2 := by
  have s : ∀ x y : E, ⟪pool (fun β : J → ι => Rb (fun i => a i • e) 1 β) c x, y⟫ =
      ⟪x, pool (fun β : J → ι => Rb (fun i => a i • e) 1 β) c y⟫ := fun x y => by
    rw [← real_inner_comm x, pool_form, pool_form, HalvesRule.Rb_sym, HalvesRule.Rb_sym, real_inner_comm x, real_inner_comm x]
  have f : ∀ x : E, ⟪pool (fun β : J → ι => Rb (fun i => a i • e) 1 β) c x, x⟫ = (val a c.1 + val a c.2) / 2 * ⟪e, x⟫ ^ 2 :=
    fun x => by rw [pool_form, half_form, half_form]; ring
  have p : 0 ≤ (val a c.1 + val a c.2) / 2 := by linarith [val_nonneg (a := a) hN c.1, val_nonneg (a := a) hN c.2]
  refine le_antisymm (CostRule.lmax_le_of s p fun x => ?_) ?_
  · rw [f]
    exact mul_le_mul_of_nonneg_left (inner_le e1 x) p
  · have k := lmax_le s e
    rw [f, real_inner_self_eq_norm_sq, e1] at k
    unfold HalvesRule.both
    simpa using k

/-! ### The moments of the eigenvalue -/

theorem ip (x y : ℝ) : ⟪x, y⟫ = x * y := by rw [RCLike.inner_apply, conj_trivial, mul_comm]

theorem Zh_line (β : J → ι) : Zh a 1 β 1 = 2 * val a β := by
  rw [Zh_apply]
  simp only [ip, smul_eq_mul, one_mul, mul_one, one_pow]
  unfold val
  have : ∀ j, (a (β j) - av a β) * (a (β j) - av a β) = (a (β j) - av a β) ^ 2 := fun j => by ring
  simp only [this]
  ring

theorem Cv_line : Cv w a 1 = ∑ x, w x * a x ^ 2 := by
  rw [Cv_apply]
  simp only [ip, smul_eq_mul, one_mul, mul_one]
  exact sum_congr rfl fun x _ => by ring

theorem tr_line : tr w a = ∑ x, w x * a x ^ 2 := by simp [tr]

section moments

variable (w1 : ∑ i, w i = 1) (ha : ∑ x, w x * a x = 0) (hN : 2 ≤ Fintype.card J)
include w1 ha hN

/-- The mean of the eigenvalue. -/
theorem val_mean : ∑ β : J → ι, pr w β * val a β = (∑ x, w x * a x ^ 2) / (2 * Fintype.card J) := by
  have k := BatchVar.mean (J := J) (ξ := a) w1 (by simpa using ha) hN 1 1
  simp only [Zh_line, smul_eq_mul, Cv_line, one_pow] at k
  have e : ∑ β : J → ι, pr w β * (2 * val a β) = 2 * ∑ β : J → ι, pr w β * val a β := by
    rw [mul_sum]; exact sum_congr rfl fun β _ => by ring
  rw [e] at k
  have n : (Fintype.card J : ℝ) ≠ 0 := by
    have : 0 < Fintype.card J := by omega
    positivity
  field_simp at k ⊢
  linarith

/-- The second moment of the eigenvalue. -/
theorem val_sq {k : ℝ} (hk : ∑ x, w x * a x ^ 4 = k * (∑ x, w x * a x ^ 2) ^ 2) : ∑ β : J → ι, pr w β * val a β ^ 2 =
    (1 + (k - 1) / Fintype.card J + 2 / (Fintype.card J * (Fintype.card J - 1))) * (∑ β : J → ι, pr w β * val a β) ^ 2 := by
  have n2 : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by
    intro h; linarith
  have q := BatchVar.spread (J := J) (ξ := a) w1 (by simpa using ha) hN 1 1
  have m := val_mean w1 ha hN
  obtain ⟨s, hs⟩ : ∃ s, s = ∑ x, w x * a x ^ 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = ∑ β : J → ι, pr w β * val a β := ⟨_, rfl⟩
  have f4 : ∑ x, w x * (‖a x‖ ^ 2 * ⟪a x, 1⟫ ^ 2) = ∑ x, w x * a x ^ 4 := sum_congr rfl fun x _ => by
    rw [ip, Real.norm_eq_abs, sq_abs]; ring
  rw [f4, hk] at q
  simp only [Zh_line, smul_eq_mul, Cv_line, tr_line, one_pow, ip, Real.norm_eq_abs, sq_abs, mul_one] at q
  rw [← hs] at q m
  rw [← hM] at m ⊢
  have e : Ex w (fun β : J → ι => (2 * val a β - 1 / Fintype.card J * s) ^ 2) =
      4 * (∑ β : J → ι, pr w β * val a β ^ 2) - 4 * (1 / Fintype.card J * s) * M + (1 / Fintype.card J * s) ^ 2 := by
    have p := pr_sum (J := J) w1
    calc _ = ∑ β : J → ι, (4 * (pr w β * val a β ^ 2) - 4 * (1 / Fintype.card J * s) * (pr w β * val a β) +
          pr w β * (1 / Fintype.card J * s) ^ 2) := sum_congr rfl fun β _ => by ring
      _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_mul, p, hM]; ring
  rw [e, m] at q
  rw [m]
  field_simp at q ⊢
  linarith

variable (e1 : ‖e‖ = 1)
include e1

theorem both_mean : ∑ c, pp (pr w) c * HalvesRule.both (J := J) (fun i => a i • e) c = ∑ β : J → ι, pr w β * val a β := by
  have p := pr_sum (J := J) w1
  have k : ∀ c : (J → ι) × (J → ι), pp (pr w) c * HalvesRule.both (fun i => a i • e) c =
      1 / 2 * (pr w c.2 * (pr w c.1 * val a c.1)) + 1 / 2 * (pr w c.1 * (pr w c.2 * val a c.2)) := fun c => by
    rw [both_eq hN e1]; unfold pp; ring
  simp only [k, sum_add_distrib, ← mul_sum, Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [← mul_sum, ← sum_mul, p, one_mul]
  ring

theorem both_sq : ∑ c, pp (pr w) c * HalvesRule.both (J := J) (fun i => a i • e) c ^ 2 =
    1 / 2 * ∑ β : J → ι, pr w β * val a β ^ 2 + 1 / 2 * (∑ β : J → ι, pr w β * val a β) ^ 2 := by
  have p := pr_sum (J := J) w1
  have k : ∀ c : (J → ι) × (J → ι), pp (pr w) c * HalvesRule.both (fun i => a i • e) c ^ 2 =
      1 / 4 * (pr w c.2 * (pr w c.1 * val a c.1 ^ 2)) + 1 / 4 * (pr w c.1 * (pr w c.2 * val a c.2 ^ 2)) +
        1 / 2 * ((pr w c.1 * val a c.1) * (pr w c.2 * val a c.2)) := fun c => by
    rw [both_eq hN e1]; unfold pp; ring
  simp only [k, sum_add_distrib, ← mul_sum, Fintype.sum_prod_type]
  rw [sum_comm]
  simp only [← mul_sum, ← sum_mul, p, one_mul]
  ring

/-- **The spread of the largest eigenvalue for errors along one direction** whose fourth moment is `k` times the square of the
second one. -/
theorem line {k : ℝ} (hk : ∑ x, w x * a x ^ 4 = k * (∑ x, w x * a x ^ 2) ^ 2) :
    ∑ c, pp (pr w) c * HalvesRule.both (J := J) (fun i => a i • e) c ^ 2 =
      (1 + (k - 1) / (2 * Fintype.card J) + 1 / (Fintype.card J * (Fintype.card J - 1))) *
        (∑ c, pp (pr w) c * HalvesRule.both (J := J) (fun i => a i • e) c) ^ 2 := by
  rw [both_sq w1 ha hN e1, both_mean w1 ha hN e1, val_sq w1 ha hN hk]
  ring

/-- **The variance for one half** and the fourth moment of a normal law, where `B = 2 card J`. -/
theorem half_normal (hk : ∑ x, w x * a x ^ 4 = 3 * (∑ x, w x * a x ^ 2) ^ 2) :
    ∑ β : J → ι, pr w β * val a β ^ 2 - (∑ β : J → ι, pr w β * val a β) ^ 2 =
      4 / (2 * Fintype.card J - 2) * (∑ β : J → ι, pr w β * val a β) ^ 2 := by
  have n2 : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by
    intro h; linarith
  have n3 : 2 * (Fintype.card J : ℝ) - 2 ≠ 0 := by
    intro h; linarith
  rw [val_sq w1 ha hN hk]
  field_simp
  ring

/-- **The spread for the fourth moment of a normal law.** -/
theorem normal (hk : ∑ x, w x * a x ^ 4 = 3 * (∑ x, w x * a x ^ 2) ^ 2) :
    ∑ c, pp (pr w) c * HalvesRule.both (J := J) (fun i => a i • e) c ^ 2 =
      (1 + 2 / (2 * Fintype.card J - 2)) * (∑ c, pp (pr w) c * HalvesRule.both (J := J) (fun i => a i • e) c) ^ 2 := by
  have n2 : (2:ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by
    intro h; linarith
  have n3 : 2 * (Fintype.card J : ℝ) - 2 ≠ 0 := by
    intro h; linarith
  rw [line w1 ha hN e1 hk]
  congr 1
  field_simp
  ring

/-- The errors have a mean covariance that is not zero, so the mean of the largest eigenvalue is positive. -/
theorem mean_pos (h2 : 0 < ∑ x, w x * a x ^ 2) :
    0 < ∑ c, pp (pr w) c * HalvesRule.both (J := J) (fun i => a i • e) c := by
  rw [both_mean w1 ha hN e1, val_mean w1 ha hN]
  have : 0 < Fintype.card J := by omega
  positivity

/-- **The number `κ` when the first condition limits the step.** For errors along one direction with the fourth moment of a
normal law, `κ = 1 + 2 / (B - 2)` is a valid number for batches of `B = 2 card J` draws, and no smaller one is. -/
theorem spread_normal (hk : ∑ x, w x * a x ^ 4 = 3 * (∑ x, w x * a x ^ 2) ^ 2) (h2 : 0 < ∑ x, w x * a x ^ 2) (κ : ℝ) :
    Spread (pp (pr w)) (HalvesRule.both (J := J) fun i => a i • e) κ ↔ 1 + 2 / (2 * Fintype.card J - 2) ≤ κ := by
  have p := mean_pos (J := J) w1 ha hN e1 h2
  unfold Spread
  rw [normal w1 ha hN e1 hk]
  exact mul_le_mul_iff_left₀ (by positivity)

end moments

/-- `κ ≤ 8/7` for batches of at least sixteen draws. -/
theorem num_sixteen {n : ℕ} (h16 : 16 ≤ n) : 1 + 2 / ((n : ℝ) - 2) ≤ 8 / 7 := by
  have k : (16:ℝ) ≤ n := by exact_mod_cast h16
  have : 2 / ((n : ℝ) - 2) ≤ 1 / 7 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

/-! ### The number `κ` of the excess does not increase with the step -/

section mono

variable {α : Type*} [Fintype α] {q x y : α → ℝ}

/-- Chebyshev's sum inequality with weights. -/
theorem cheb (q0 : ∀ i, 0 ≤ q i) (m : ∀ i j, 0 ≤ (x i - x j) * (y i - y j)) :
    (∑ i, q i * x i) * ∑ i, q i * y i ≤ (∑ i, q i) * ∑ i, q i * (x i * y i) := by
  have s : 0 ≤ ∑ i, ∑ j, q i * q j * ((x i - x j) * (y i - y j)) :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (q0 i) (q0 j)) (m i j)
  have e : ∑ i, ∑ j, q i * q j * ((x i - x j) * (y i - y j)) =
      2 * ((∑ i, q i) * ∑ i, q i * (x i * y i)) - 2 * ((∑ i, q i * x i) * ∑ i, q i * y i) := by
    have k : ∀ i j, q i * q j * ((x i - x j) * (y i - y j)) = q i * (x i * y i) * q j + q i * (q j * (x j * y j)) -
        q i * x i * (q j * y j) - q i * y i * (q j * x j) := fun i j => by ring
    simp only [k, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    ring
  rw [e] at s
  linarith

/-- Lowering a nonnegative variable by `δ`, with the values below zero replaced by zero, does not lower the ratio of the second
moment and the square of the mean. -/
theorem lower (q0 : ∀ i, 0 ≤ q i) (x0 : ∀ i, 0 ≤ x i) {δ : ℝ} (δ0 : 0 ≤ δ) :
    (∑ i, q i * x i ^ 2) * (∑ i, q i * max (x i - δ) 0) ^ 2 ≤ (∑ i, q i * max (x i - δ) 0 ^ 2) * (∑ i, q i * x i) ^ 2 := by
  obtain ⟨φ, hφ⟩ : ∃ φ : α → ℝ, φ = fun i => max (x i - δ) 0 / x i := ⟨_, rfl⟩
  have φ0 : ∀ i, 0 ≤ φ i := fun i => by rw [hφ]; exact div_nonneg (le_max_right _ _) (x0 i)
  have e : ∀ i, max (x i - δ) 0 = x i * φ i := fun i => by
    rw [hφ]
    rcases (x0 i).eq_or_lt with h | h
    · rw [← h]; simp [δ0]
    · dsimp only; field_simp
  have mo : ∀ i j, x i ≤ x j → φ i ≤ φ j := fun i j h => by
    rcases (x0 i).eq_or_lt with h' | h'
    · have : φ i = 0 := by rw [hφ]; dsimp only; rw [← h', div_zero]
      rw [this]; exact φ0 j
    · have h2 : 0 < x j := h'.trans_le h
      rw [hφ]
      dsimp only
      rw [div_le_div_iff₀ h' h2]
      rcases le_total (x i - δ) 0 with k | k
      · rw [max_eq_right k, zero_mul]; exact mul_nonneg (le_max_right _ _) h'.le
      · rw [max_eq_left k]
        calc (x i - δ) * x j ≤ (x j - δ) * x i := by nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) h'.le
  have w0 : ∀ i, 0 ≤ q i * x i := fun i => mul_nonneg (q0 i) (x0 i)
  have A := cheb (q := fun i => q i * x i) (x := x) (y := fun i => φ i ^ 2) w0 fun i j => by
    rcases le_total (x i) (x j) with h | h
    · have := pow_le_pow_left₀ (φ0 i) (mo i j h) 2
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have := pow_le_pow_left₀ (φ0 j) (mo j i h) 2
      exact mul_nonneg (by linarith) (by linarith)
  have B : (∑ i, q i * x i * φ i) ^ 2 ≤ (∑ i, q i * x i) * ∑ i, q i * x i * φ i ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun i _ => w0 i) (fun i _ => mul_nonneg (w0 i) (sq_nonneg _))
      fun i _ => le_of_eq (by ring)
  have s0 : 0 ≤ ∑ i, q i * x i := sum_nonneg fun i _ => w0 i
  have t0 : 0 ≤ ∑ i, q i * x i * x i := sum_nonneg fun i _ => mul_nonneg (w0 i) (x0 i)
  have e1 : ∑ i, q i * x i ^ 2 = ∑ i, q i * x i * x i := sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, q i * max (x i - δ) 0 = ∑ i, q i * x i * φ i := sum_congr rfl fun i _ => by rw [e]; ring
  have e3 : ∑ i, q i * max (x i - δ) 0 ^ 2 = ∑ i, q i * x i * (x i * φ i ^ 2) := sum_congr rfl fun i _ => by rw [e]; ring
  rw [e1, e2, e3]
  calc _ ≤ (∑ i, q i * x i * x i) * ((∑ i, q i * x i) * ∑ i, q i * x i * φ i ^ 2) := mul_le_mul_of_nonneg_left B t0
    _ = (∑ i, q i * x i) * ((∑ i, q i * x i * x i) * ∑ i, q i * x i * φ i ^ 2) := by ring
    _ ≤ (∑ i, q i * x i) * ((∑ i, q i * x i) * ∑ i, q i * x i * (x i * φ i ^ 2)) := mul_le_mul_of_nonneg_left A s0
    _ = _ := by ring

variable {μ l : α → ℝ} {g h κ : ℝ}

/-- The excess at the step `g` from the one at a larger step `h`. -/
theorem ex_lower (g0 : 0 < g) (gh : g ≤ h) (v : ℝ) : ex g v = g ^ 2 * max (ex h v / h ^ 2 - (3 / (2 * g ^ 2) - 3 / (2 * h ^ 2))) 0 := by
  have h0 : 0 < h := g0.trans_le gh
  have le : 3 / (2 * h ^ 2) ≤ 3 / (2 * g ^ 2) := by gcongr
  have a : ex h v / h ^ 2 = max (v - 3 / (2 * h ^ 2)) 0 := by
    unfold ex
    rw [← max_div_div_right (by positivity : 0 ≤ h ^ 2), zero_div]
    congr 1; field_simp
  have b : ex g v = g ^ 2 * max (v - 3 / (2 * g ^ 2)) 0 := by
    unfold ex
    rw [mul_max_of_nonneg _ _ (by positivity), mul_zero]
    congr 1; field_simp
  rw [a, b]
  congr 1
  rcases le_total (v - 3 / (2 * h ^ 2)) 0 with k | k
  · rw [max_eq_right k, max_eq_right (by linarith), max_eq_right (by linarith)]
  · rw [max_eq_left k]; congr 1; ring

/-- One half: `κ` for the excess at the step `g` is also a number for the excess at every larger step. -/
theorem mono_half (p0 : ∀ i, 0 ≤ μ i) (g0 : 0 < g) (gh : g ≤ h) (pos : 0 < ∑ i, μ i * ex g (l i))
    (s : Spread μ (fun i => ex g (l i)) κ) : Spread μ (fun i => ex h (l i)) κ := by
  have h0 : 0 < h := g0.trans_le gh
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 3 / (2 * g ^ 2) - 3 / (2 * h ^ 2) := ⟨_, rfl⟩
  have δ0 : 0 ≤ δ := by
    have : 3 / (2 * h ^ 2) ≤ 3 / (2 * g ^ 2) := by gcongr
    rw [hδ]; linarith
  have k := lower (x := fun i => ex h (l i) / h ^ 2) p0 (fun i => div_nonneg (ex_nonneg _ _) (sq_nonneg _)) δ0
  have e : ∀ i, ex g (l i) = g ^ 2 * max (ex h (l i) / h ^ 2 - δ) 0 := fun i => by rw [hδ]; exact ex_lower g0 gh _
  unfold Spread at s ⊢
  simp only [e] at s pos
  obtain ⟨a1, ha1⟩ : ∃ a1, a1 = ∑ i, μ i * max (ex h (l i) / h ^ 2 - δ) 0 := ⟨_, rfl⟩
  obtain ⟨a2, ha2⟩ : ∃ a2, a2 = ∑ i, μ i * max (ex h (l i) / h ^ 2 - δ) 0 ^ 2 := ⟨_, rfl⟩
  obtain ⟨b1, hb1⟩ : ∃ b1, b1 = ∑ i, μ i * ex h (l i) := ⟨_, rfl⟩
  obtain ⟨b2, hb2⟩ : ∃ b2, b2 = ∑ i, μ i * ex h (l i) ^ 2 := ⟨_, rfl⟩
  have s1 : ∑ i, μ i * (g ^ 2 * max (ex h (l i) / h ^ 2 - δ) 0) = g ^ 2 * a1 := by
    rw [ha1, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have s2 : ∑ i, μ i * (g ^ 2 * max (ex h (l i) / h ^ 2 - δ) 0) ^ 2 = g ^ 4 * a2 := by
    rw [ha2, mul_sum]; exact sum_congr rfl fun i _ => by ring
  have s3 : ∑ i, μ i * (ex h (l i) / h ^ 2) = b1 / h ^ 2 := by
    rw [hb1, sum_div]; exact sum_congr rfl fun i _ => by ring
  have s4 : ∑ i, μ i * (ex h (l i) / h ^ 2) ^ 2 = b2 / h ^ 4 := by
    rw [hb2, sum_div]; exact sum_congr rfl fun i _ => by ring
  rw [s1] at pos
  rw [s1, s2] at s
  rw [s3, s4, ← ha1, ← ha2] at k
  rw [← hb1, ← hb2]
  have a10 : 0 < a1 := (pos_iff_pos_of_mul_pos pos).mp (by positivity)
  have s' : a2 ≤ κ * a1 ^ 2 := by
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < g ^ 4)
    linarith
  have k' : b2 * a1 ^ 2 ≤ a2 * b1 ^ 2 := by
    have := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ h ^ 4)
    have e1 : b2 / h ^ 4 * a1 ^ 2 * h ^ 4 = b2 * a1 ^ 2 := by field_simp
    have e2 : a2 * (b1 / h ^ 2) ^ 2 * h ^ 4 = a2 * b1 ^ 2 := by field_simp
    rwa [e1, e2] at this
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < a1 ^ 2)
  calc b2 * a1 ^ 2 ≤ a2 * b1 ^ 2 := k'
    _ ≤ κ * a1 ^ 2 * b1 ^ 2 := mul_le_mul_of_nonneg_right s' (sq_nonneg _)
    _ = _ := by ring

/-- For the mean over two independent halves the ratio is the mean of one and the ratio for one half. -/
theorem pair (p1 : ∑ i, μ i = 1) (h : ℝ) :
    Spread (pp μ) (ex2 l h) κ ↔ Spread μ (fun i => ex h (l i)) (2 * κ - 1) := by
  have m := mean_half (l := l) p1 h
  have e : ∑ c, pp μ c * ex2 l h c ^ 2 = 1 / 2 * ∑ i, μ i * ex h (l i) ^ 2 + 1 / 2 * (∑ i, μ i * ex h (l i)) ^ 2 := by
    have k : ∀ c : α × α, pp μ c * ex2 l h c ^ 2 = 1 / 4 * (μ c.2 * (μ c.1 * ex h (l c.1) ^ 2)) +
        1 / 4 * (μ c.1 * (μ c.2 * ex h (l c.2) ^ 2)) + 1 / 2 * ((μ c.1 * ex h (l c.1)) * (μ c.2 * ex h (l c.2))) := fun c => by
      unfold pp ex2; ring
    simp only [k, sum_add_distrib, ← mul_sum, Fintype.sum_prod_type]
    rw [sum_comm]
    simp only [← mul_sum, ← sum_mul, p1, one_mul]
    ring
  unfold Spread
  rw [e, m]
  constructor <;> intro k <;> linarith

/-- **A number `κ` for the mean excess at one step is also one at every larger step**, for every law of the noise. -/
theorem mono (p0 : ∀ i, 0 ≤ μ i) (p1 : ∑ i, μ i = 1) (g0 : 0 < g) (gh : g ≤ h) (pos : 0 < ∑ c, pp μ c * ex2 l g c)
    (s : Spread (pp μ) (ex2 l g) κ) : Spread (pp μ) (ex2 l h) κ := by
  rw [mean_half p1] at pos
  exact (pair p1 h).mpr (mono_half p0 g0 gh pos ((pair p1 g).mp s))

end mono

/-! ### A law on three points -/

/-- The probabilities `2/3`, `1/6` and `1/6`. -/
noncomputable def w3 : Fin 3 → ℝ := ![2 / 3, 1 / 6, 1 / 6]

/-- The values `0`, `√3` and `-√3`. -/
noncomputable def a3 : Fin 3 → ℝ := ![0, √3, -√3]

theorem w3_nonneg (i : Fin 3) : 0 ≤ w3 i := by fin_cases i <;> norm_num [w3]

theorem w3_sum : ∑ i, w3 i = 1 := by norm_num [w3, Fin.sum_univ_three]

/-- The first four moments of the law are the ones of the standard normal law. -/
theorem moments : ∑ i, w3 i * a3 i = 0 ∧ ∑ i, w3 i * a3 i ^ 2 = 1 ∧ ∑ i, w3 i * a3 i ^ 3 = 0 ∧ ∑ i, w3 i * a3 i ^ 4 = 3 := by
  have s : √(3:ℝ) ^ 2 = 3 := sq_sqrt (by norm_num)
  have q : √(3:ℝ) ^ 4 = 9 := by
    calc √(3:ℝ) ^ 4 = (√3 ^ 2) ^ 2 := by ring
      _ = 9 := by rw [s]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [w3, a3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · ring
  · rw [neg_sq, s]; norm_num
  · ring
  · rw [show (-√(3:ℝ)) ^ 4 = √3 ^ 4 by ring, q]; norm_num

/-- **An example for `spread_normal`** with errors `0` and `±√3 e` and batches of any even size `B ≥ 4`. -/
theorem three (hN : 2 ≤ Fintype.card J) (e1 : ‖e‖ = 1) (κ : ℝ) :
    Spread (pp (pr w3)) (HalvesRule.both (J := J) fun i => a3 i • e) κ ↔ 1 + 2 / (2 * Fintype.card J - 2) ≤ κ :=
  spread_normal w3_sum moments.1 hN e1 (by rw [moments.2.2.2, moments.2.1]; norm_num) (by rw [moments.2.1]; norm_num) κ

end RTS.RevTSpread
