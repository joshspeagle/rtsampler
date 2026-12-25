import RTS.LargeData.CostLargeData.CostLawRate

/-!
# An example for the rate `C / k` at a step outside `h² H ≤ 0.16`

The setting is the one of `WarmEx.plane`: the curvature has the eigenvalues `1` and `4`, and the scores are four unit vectors with
the mean zero. For the step `0.3` the largest eigenvalue of `h² H` is `0.36`.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.WarmRule RTS.WarmUp RTS.WarmEx
open scoped RealInnerProductSpace

namespace RTS.BigCostAnyEx

/-- **The cost at the step `0.3`.** From every start with finite second moments the bias and the cost of the average of `k` points
converge with an error of at most `C / k`, for the recorded positions and for the midpoints, and the limit of the cost along `e 0`
lies between `1/2 + 0.513 λ` and `0.734 + λ`, where `λ` is the part of the refresh. The largest eigenvalue of `h² H` is `0.36`. -/
theorem plane (m : Pl) {γ : ℝ} (hγ : 0 < γ) :
    (∀ x, (0.3 : ℝ) ^ 2 * ⟪Hd x, x⟫ ≤ 0.36 * ‖x‖ ^ 2) ∧ (0.3 : ℝ) ^ 2 * ⟪Hd (e 1), e 1⟫ = 0.36 * ‖e 1‖ ^ 2 ∧
    ∃ I : Pl →L[ℝ] Pl, (∀ x, Hd (I x) = x) ∧ ∃ κ : Bool → Pl → ℝ, BigCostAnyLaw.Rate (Fin 2) wt err Hd I m 0.3 γ κ ∧
      ∀ mid, 1 / 2 + 0.513 * CostHalves.lam (Fin 2) 0.3 γ ≤ κ mid (e 0) ∧ κ mid (e 0) ≤ 0.734 + CostHalves.lam (Fin 2) 0.3 γ := by
  have T := WarmUp.halves (J := Fin 2) wt_nonneg wt_sum err_mean (by simp)
  have cur : ∀ x, (0.3 : ℝ) ^ 2 * ⟪Hd x, x⟫ ≤ 0.36 * ‖x‖ ^ 2 := fun x => by linarith [Hd_le x]
  have th : 0 ≤ tanh (γ * 0.3 / 2) := by
    rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr (by positivity)) (cosh_pos _).le
  have rel : Relax (pr wt) (HalvesRule.both (J := Fin 2) err) (HalvesRule.top err) (1 / 4) γ 0.3 := by
    constructor
    · have a : ∑ c, pp (pr wt) c * HalvesRule.both (J := Fin 2) err c ≤ 1 / 2 := by
        have P := (T 1).pair (by norm_num : (0:ℝ) < 3 / 2)
        calc _ ≤ ∑ c : (Fin 2 → Fin 4) × (Fin 2 → Fin 4), pp (pr wt) c * (1 / 2) :=
              sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (both_le c) (P.p0 c)
          _ = _ := by rw [← sum_mul, P.p1, one_mul]
      norm_num at a ⊢; linarith
    · have a : ∀ β : Fin 2 → Fin 4, ex 0.3 (HalvesRule.top err β) ≤ 0 := fun β =>
        (ex_mono 0.3 (top_le β)).trans (by unfold ex; norm_num)
      refine (sum_nonpos fun β _ => mul_nonpos_of_nonneg_of_nonpos (pr_nonneg wt_nonneg β) (a β)).trans ?_
      positivity
  obtain ⟨I, HI, κ, L, W⟩ := BigCostAnyLaw.good (m := m) (g := 1 / 2) T Hd_sym Hd_pos hγ (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) rel (fun x => (cur x).trans (by nlinarith [sq_nonneg ‖x‖])) RevTCost.num_half.2 RevTCost.num_half.1
    (by simp : (0:ℝ) < 2 * Fintype.card (Fin 2)) (RevTCost.cov_draws wt_nonneg wt_sum err_mean (by simp))
  refine ⟨cur, by rw [Hd_form, real_inner_self_eq_norm_sq, e_norm]; norm_num, I, HI, κ, (BigCostAnyLaw.rate_iff (by simp) κ).mp L,
    fun mid => ?_⟩
  have ne : e 0 ≠ 0 := by rw [← norm_ne_zero_iff, e_norm]; exact one_ne_zero
  obtain ⟨c1, c2⟩ := RevTCost.cost_e0 HI
  have b := (W mid).1 (e 0) ne
  rw [c1, c2, mul_one, mul_one] at b
  exact ⟨b.1, b.2.trans (le_of_eq (by unfold CostHalves.lam; norm_num))⟩

end RTS.BigCostAnyEx
