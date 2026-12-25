import RTS.LargeData.DataSets.WarmUpHessianAtStart
import RTS.LargeData.DataSets.CauchyLocationModel

/-!
# The algorithm with its warm-up on data sets with a loss that is not convex (paper: `thm:large-data`)

The location model with Cauchy errors of `BigDataEx`, `L_i(x) = log (1 + (x - a_i) ^ 2)` with `a_i = 1 / 2` for one half of the data and `a_i = -1 / 2` for the other half. The losses have bounded derivatives of the
orders one to three (`cauchy_smooth`), so `BigDataHess.main` applies (`cauchy_warm`). This shows that the assumptions on smooth losses can hold with the same constants for every
number of data, and for a loss that is not convex.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigDataHessEx

open BigDefs BigData BigDataEx BigDataHess BigWin
open BatchVar (pr)
open CutSharp (pp)

/-- The second derivative of the loss of one datum. -/
noncomputable def curv (a x : ℝ) : ℝ := 2 * (1 - (x - a) ^ 2) / (1 + (x - a) ^ 2) ^ 2

/-- The third derivative of the loss of one datum. -/
noncomputable def jerk (a x : ℝ) : ℝ := 4 * (x - a) * ((x - a) ^ 2 - 3) / (1 + (x - a) ^ 2) ^ 3

theorem slope_deriv (a x : ℝ) : HasDerivAt (slope a) (curv a x) x := by
  have h1 : HasDerivAt (fun x => 2 * (x - a)) 2 x := by simpa using ((hasDerivAt_id x).sub_const a).const_mul 2
  have h2 : HasDerivAt (fun x => 1 + (x - a) ^ 2) (2 * (x - a)) x := by simpa using (((hasDerivAt_id x).sub_const a).pow 2).const_add 1
  refine (h1.div h2 (by positivity)).congr_deriv ?_
  rw [curv]; congr 1; ring

theorem curv_deriv (a x : ℝ) : HasDerivAt (curv a) (jerk a x) x := by
  have h2 : HasDerivAt (fun x => 1 + (x - a) ^ 2) (2 * (x - a)) x := by simpa using (((hasDerivAt_id x).sub_const a).pow 2).const_add 1
  have h1 : HasDerivAt (fun x => 2 * (1 - (x - a) ^ 2)) (2 * -(2 * (x - a))) x := by
    simpa using ((((hasDerivAt_id x).sub_const a).pow 2).const_sub 1).const_mul 2
  have h3 := h2.pow 2
  refine (h1.div h3 (by simp only [Pi.pow_apply]; positivity)).congr_deriv ?_
  have p : (1 + (x - a) ^ 2) ≠ 0 := by positivity
  rw [jerk]; simp only [Pi.pow_apply]; field_simp; ring

theorem loss_smooth (a : ℝ) : ContDiff ℝ 3 (loss a) := by
  unfold loss
  exact ContDiff.log (by fun_prop) fun x => by positivity

theorem iter1 (a : ℝ) : iteratedDeriv 1 (loss a) = slope a := by rw [iteratedDeriv_one]; exact funext fun x => (loss_deriv a x).deriv

theorem iter2 (a : ℝ) : iteratedDeriv 2 (loss a) = curv a := by rw [iteratedDeriv_succ, iter1]; exact funext fun x => (slope_deriv a x).deriv

theorem iter3 (a : ℝ) : iteratedDeriv 3 (loss a) = jerk a := by rw [iteratedDeriv_succ, iter2]; exact funext fun x => (curv_deriv a x).deriv

/-- The first three derivatives of the loss of one datum are bounded by `6`. -/
theorem iter_le (a x : ℝ) : ∀ k ∈ Icc 1 3, ‖iteratedFDeriv ℝ k (loss a) x‖ ≤ 6 := by
  obtain ⟨u, hu⟩ : ∃ u, u = x - a := ⟨_, rfl⟩
  have p : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
  have p0 : 0 < 1 + u ^ 2 := by positivity
  have hu1 : |u| ≤ 1 + u ^ 2 := by rw [← sq_abs u]; nlinarith [sq_nonneg (|u| - 1), abs_nonneg u]
  intro k hk
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by have := mem_Icc.mp hk; omega
  · rw [iter1, BigDataEx.slope, ← hu, Real.norm_eq_abs, abs_div, abs_of_pos p0, div_le_iff₀ p0, abs_mul, abs_two]; linarith
  · rw [iter2, curv, ← hu, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos p0 2), div_le_iff₀ (by positivity), abs_mul, abs_two]
    have : |1 - u ^ 2| ≤ 1 + u ^ 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
    nlinarith
  · rw [iter3, jerk, ← hu, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos p0 3), div_le_iff₀ (by positivity), abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have h1 : |u ^ 2 - 3| ≤ 3 * (1 + u ^ 2) := abs_le.mpr ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg u]⟩
    have h2 : 2 * |u| ≤ 1 + u ^ 2 := by rw [← sq_abs u]; nlinarith [sq_nonneg (|u| - 1)]
    calc 4 * |u| * |u ^ 2 - 3| = 2 * (2 * |u|) * |u ^ 2 - 3| := by ring
      _ ≤ 2 * (1 + u ^ 2) * (3 * (1 + u ^ 2)) := by gcongr
      _ = 6 * (1 + u ^ 2) ^ 2 := by ring
      _ ≤ 6 * (1 + u ^ 2) ^ 3 := by have := pow_le_pow_right₀ p (show 2 ≤ 3 by norm_num); linarith

theorem loss_grad (a : ℝ) : gradient (loss a) = slope a := funext fun x => by
  rw [gradient_eq_deriv']; exact (loss_deriv a x).deriv

/-- **The Cauchy location model satisfies the assumptions on smooth losses**, with constants that do not depend on the number of data. -/
theorem cauchy_smooth {n : ℕ} (n0 : 0 < n) : Smooth (fun i : Fin n × Bool => loss (val i.2)) 0 6 (24 / 25) (16 / 25) 1 where
  κ1 := by norm_num
  l0 := by norm_num
  ς0 := by norm_num
  r0 := one_pos
  c1 i := (loss_smooth _).of_le (by norm_num)
  c3 i x _ := (loss_smooth _).contDiffAt
  bd i x _ := iter_le _ x
  mode := by simp only [loss_grad]; exact (cauchy_data n).mode
  low x := by
    have N0 : (0 : ℝ) < n := by exact_mod_cast n0
    have k : ∀ b, fderiv ℝ (gradient (loss (val b))) 0 x = 24 / 25 * x := fun b => by
      rw [loss_grad, (slope_deriv _ 0).hasFDerivAt.fderiv]
      rcases b with _ | _ <;> simp only [curv, BigDataEx.val, if_true, Bool.false_eq_true, if_false, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] <;> ring
    rw [hess_apply]
    simp only [k]
    rw [sum_const, card_univ, nsmul_eq_mul, card_two, smul_eq_mul, Real.norm_eq_abs, sq_abs, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
    refine le_of_eq ?_
    field_simp
  fisher x := by simp only [loss_grad]; exact (cauchy_data n).fisher x

/-- **The algorithm with its warm-up for this model**: batches of four data, the friction `0.7`, a start at the mode, `R` batches for the choice of the step and the Hessian of the loss at the start. -/
theorem cauchy_warm : ∃ β₀ c : ℝ, 0 < β₀ ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 0 < T₀ ∧ ∀ T : ℝ, ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ (ν : Measure ((Fin 2 → Fin n × Bool) × (Fin 2 → Fin n × Bool))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (unif (Fin n × Bool))) b) ∧ ∀ R : ℕ,
      (WarmUp.draws R ν ℝ).real {ω | ¬ (β₀ ≤ n * 2 * WarmUp.step (fun i => err (fun i => gradient (loss (val i.2))) i 0) (total (fun i : Fin n × Bool => loss (val i.2)) 0) 0.7 ω ∧
        ∀ h, β₀ ≤ n * 2 * h → h ≤ WarmUp.step (fun i => err (fun i => gradient (loss (val i.2))) i 0) (total (fun i : Fin n × Bool => loss (val i.2)) 0) 0.7 ω →
          Win (fun i : Fin n × Bool => gradient (loss (val i.2))) 0 (hess (fun i : Fin n × Bool => loss (val i.2)) 0) 0 ν h 0.7 ((dirac 0).prod (stdGaussian ℝ)) 0.841 1.146 ε T₀ T)} ≤
        exp (-(c * R)) := by
  obtain ⟨β₀, c, β0, c0, k⟩ := BigDataHess.main.{0, 0, 0} (E := ℝ) (J := Fin 2) (κ := 6) (l := 24 / 25) (ς := 16 / 25) (r := 1) (γ₀ := 0.7) (γ₁ := 0.7) (C₀ := 0) (by simp) (by norm_num)
  refine ⟨β₀, c, β0, c0, fun ε ε0 => ?_⟩
  obtain ⟨T₀, T0, k⟩ := k ε ε0
  refine ⟨T₀, T0, fun T => ?_⟩
  obtain ⟨N₀, k⟩ := k T
  refine ⟨N₀ + 1, fun n hn => ?_⟩
  have n0 : 0 < n := by omega
  have cN : 0 < Fintype.card (Fin n × Bool) := by simp; omega
  have w0 : ∀ i, 0 ≤ unif (Fin n × Bool) i := BigDataBall.unif_nonneg
  obtain ⟨ν, hν, h⟩ := CutSharp.law_batch (μ := pp (pr (J := Fin 2) (unif (Fin n × Bool))))
    (fun b => mul_nonneg (BatchVar.pr_nonneg w0 _) (BatchVar.pr_nonneg w0 _)) (by
      have : ∑ β : Fin 2 → Fin n × Bool, pr (unif (Fin n × Bool)) β = 1 := BatchVar.pr_sum (BigDataBall.unif_sum cN)
      simp only [pp, Fintype.sum_prod_type, ← mul_sum, this, mul_one])
  refine ⟨ν, hν, h, fun R => ?_⟩
  have res := k (by simp; omega) (cauchy_smooth n0) 0 (by simp) ν h 0.7 le_rfl le_rfl R
  simp only [card_two] at res
  exact res

end RTS.BigDataHessEx
