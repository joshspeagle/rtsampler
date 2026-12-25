import RTS.Accuracy.GrowingNoise.CutEstimatesDamping
import RTS.Accuracy.GrowingNoise.GrowthTheorem

/-!
# The estimate of the noise covariance from one half of a batch (paper: `thm:minibatch`)

`Rb ξ 1 a` is the estimate from the draws `a` with replacement, up to the factor `h²`. It is symmetric and nonnegative, and
`Rb_top` bounds it by half of the largest squared error, whatever the size of the batch. `nv_sq` is the second moment of the
mean error of the whole batch.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.GrowBatch

open AlgoTwo BatchVar CutSharp GrowCut GrowEnergy GrowKernel GrowMinor GrowLaw GrowExpand GrowTerm StepExpansion StepSplitting
    ChainBounds
  MinibatchTheorem

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] [DecidableEq J] {ι : Type*} [Fintype ι] {ξ : ι → E} {a : J → ι} {M : ℝ}

theorem Rb_sy : Sy (Rb ξ 1 a) := fun x y => by
  change ⟪(1 / 2 : ℝ) • Zh ξ 1 a x, y⟫ = ⟪x, (1 / 2 : ℝ) • Zh ξ 1 a y⟫
  rw [real_inner_smul_left, real_inner_smul_right, Zh_sym]

theorem Rb_form (x : E) : ⟪Rb ξ 1 a x, x⟫ =
    1 / 2 * (1 ^ 2 / (Fintype.card J * (Fintype.card J - 1)) * ∑ j, ⟪ξ (a j) - av ξ a, x⟫ ^ 2) := by
  change ⟪(1 / 2 : ℝ) • Zh ξ 1 a x, x⟫ = _
  rw [real_inner_smul_left, Zh_form]

theorem Rb_nn (hN : 2 ≤ Fintype.card J) (x : E) : 0 ≤ ⟪Rb ξ 1 a x, x⟫ := by
  have : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  rw [Rb_form]
  have : (0 : ℝ) ≤ Fintype.card J - 1 := by linarith
  positivity

theorem av_le (hN : 2 ≤ Fintype.card J) (hM : ∀ i, ‖ξ i‖ ≤ M) : ‖av ξ a‖ ≤ M := by
  have N0 : (0 : ℝ) < Fintype.card J := by exact_mod_cast (by omega : 0 < Fintype.card J)
  rw [av, norm_smul, norm_inv, norm_natCast, inv_mul_le_iff₀ N0]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hM (a j)).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]

/-- The estimate is at most half of the largest squared error, whatever the size of the batch. -/
theorem Rb_top (hN : 2 ≤ Fintype.card J) (hM : ∀ i, ‖ξ i‖ ≤ M) (x : E) : ⟪Rb ξ 1 a x, x⟫ ≤ M ^ 2 / 2 * ‖x‖ ^ 2 := by
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have N0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have N1 : (0 : ℝ) < Fintype.card J - 1 := by linarith
  have e : ∑ j, ‖ξ (a j) - av ξ a‖ ^ 2 = ∑ j, ‖ξ (a j)‖ ^ 2 - Fintype.card J * ‖av ξ a‖ ^ 2 := by
    have k : ∀ j, ‖ξ (a j) - av ξ a‖ ^ 2 = ‖ξ (a j)‖ ^ 2 - 2 * ⟪ξ (a j), av ξ a⟫ + ‖av ξ a‖ ^ 2 := fun j => norm_sub_sq_real _ _
    have s : ∑ j, ⟪ξ (a j), av ξ a⟫ = Fintype.card J * ‖av ξ a‖ ^ 2 := by
      rw [← sum_inner, ← real_inner_self_eq_norm_sq, ← real_inner_smul_left]
      congr 1
      rw [av, smul_smul, mul_inv_cancel₀ N0, one_smul]
    simp only [k, sum_add_distrib, sum_sub_distrib, ← mul_sum, s, sum_const, card_univ, nsmul_eq_mul]
    ring
  have b : ∑ j, ‖ξ (a j) - av ξ a‖ ^ 2 ≤ Fintype.card J * M ^ 2 := by
    have : ∑ j, ‖ξ (a j)‖ ^ 2 ≤ ∑ _j : J, M ^ 2 := sum_le_sum fun j _ => by gcongr; exact hM _
    rw [sum_const, card_univ, nsmul_eq_mul] at this
    rw [e]; have : 0 ≤ (Fintype.card J : ℝ) * ‖av ξ a‖ ^ 2 := by positivity
    linarith
  have c : ∑ j, ⟪ξ (a j) - av ξ a, x⟫ ^ 2 ≤ Fintype.card J * M ^ 2 * ‖x‖ ^ 2 := by
    calc _ ≤ ∑ j, ‖ξ (a j) - av ξ a‖ ^ 2 * ‖x‖ ^ 2 := sum_le_sum fun j _ => by
          rw [← mul_pow, ← sq_abs]; gcongr; exact abs_real_inner_le_norm _ _
      _ = (∑ j, ‖ξ (a j) - av ξ a‖ ^ 2) * ‖x‖ ^ 2 := by rw [sum_mul]
      _ ≤ _ := by gcongr
  rw [Rb_form]
  calc _ ≤ 1 / 2 * (1 ^ 2 / (Fintype.card J * (Fintype.card J - 1)) * (Fintype.card J * M ^ 2 * ‖x‖ ^ 2)) := by gcongr
    _ = M ^ 2 / 2 * ‖x‖ ^ 2 * (1 / ((Fintype.card J : ℝ) - 1)) := by field_simp
    _ ≤ M ^ 2 / 2 * ‖x‖ ^ 2 * 1 := by
        gcongr
        rw [div_le_one N1]; linarith
    _ = _ := mul_one _

theorem nv_le (hN : 2 ≤ Fintype.card J) (hM : ∀ i, ‖ξ i‖ ≤ M) (b : (J → ι) × (J → ι)) : ‖CutSharp.nv (av ξ) b‖ ≤ M := by
  have a1 := av_le (a := b.1) hN hM
  have a2 := av_le (a := b.2) hN hM
  rw [CutSharp.nv, norm_smul, norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have := norm_add_le (av ξ b.1) (av ξ b.2)
  linarith

/-- The mean square of the batch error. -/
theorem nv_sq [FiniteDimensional ℝ E] {w : ι → ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1)
    (hξ : ∑ i, w i • ξ i = 0) (hN : 2 ≤ Fintype.card J) :
    ∑ b : (J → ι) × (J → ι), pp (pr w) b * ‖CutSharp.nv (av ξ) b‖ ^ 2 = 1 / (2 * Fintype.card J) * ∑ i, w i * ‖ξ i‖ ^ 2 := by
  have T := half_batch (J := J) (h := 1) w0 w1 hξ hN
  let u := stdOrthonormalBasis ℝ E
  have k : ∀ e : E, ∑ b : (J → ι) × (J → ι), pp (pr w) b * ⟪e, CutSharp.nv (av ξ) b⟫ ^ 2 =
      1 / (2 * Fintype.card J) * ∑ i, w i * ⟪e, ξ i⟫ ^ 2 := fun e => by
    have a1 := T.noise_cov e
    have a2 := BatchVar.mean (J := J) w1 hξ hN 1 e
    have a3 : ∑ a : J → ι, pr w a * ⟪Rb ξ 1 a e, e⟫ = 1 / 2 * ⟪∑ a : J → ι, pr w a • Zh ξ 1 a e, e⟫ := by
      rw [sum_inner, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      change _ * ⟪(1 / 2 : ℝ) • Zh ξ 1 a e, e⟫ = _
      rw [real_inner_smul_left, real_inner_smul_left]; ring
    simp only [one_mul] at a1
    rw [a1, a3, a2, real_inner_smul_left, Cv_form]
    simp only [real_inner_comm e]
    ring
  have n : ∀ x : E, ‖x‖ ^ 2 = ∑ i, ⟪u i, x⟫ ^ 2 := fun x => (u.sum_sq_inner_right x).symm
  calc _ = ∑ b : (J → ι) × (J → ι), ∑ i, pp (pr w) b * ⟪u i, CutSharp.nv (av ξ) b⟫ ^ 2 :=
        sum_congr rfl fun b _ => by rw [n, mul_sum]
    _ = ∑ i, 1 / (2 * Fintype.card J) * ∑ l, w l * ⟪u i, ξ l⟫ ^ 2 := by
        rw [Finset.sum_comm]; exact sum_congr rfl fun i _ => k _
    _ = _ := by
        rw [← mul_sum, Finset.sum_comm]
        congr 1
        exact sum_congr rfl fun l _ => by rw [n, mul_sum]

end one

end RTS.GrowBatch
