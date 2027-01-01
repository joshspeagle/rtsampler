import RTS.LargeData.WarmUp.WarmUpTheorem
import RTS.Cost.CostLaw.CostUnderStepRule

/-!
# The moments of the largest eigenvalue for errors along one direction (paper: `thm:warm-up`)

The errors of the scores are `a i • e` for a unit vector `e`, with mean zero and fourth moment `k` times the square of the
second moment. The largest eigenvalue of the mean estimate from one batch of `2 card J` draws then has the second moment
`1 + (k - 1) / (2 card J) + 1 / (card J (card J - 1))` times the square of its mean (`line`).
-/

open Finset Real
open RTS.CutSharp RTS.BatchVar RTS.WarmRule RTS.WarmUp
open scoped RealInnerProductSpace

namespace RTS.RevTSpread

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

end moments

end RTS.RevTSpread
