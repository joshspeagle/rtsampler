import RTS.LargeData.GaussianRates.GaussianRate
import RTS.LargeData.WarmUp.WarmUpExample

/-!
# An example for `prop:gauss-rate`

The example of `WarmEx`: in the plane `H = diag(1, 4)`, and the error of a score is one of `± e₀`, `± e₁` with equal probabilities. With batches of four
draws, the step `h = 0.2` and the friction `γ = 1`, the step rule holds and the rate `r` is at least `1/20`. Two copies with the same randomness
approach each other at this rate, and the autocorrelation time of every linear function of the position is at most `131`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.NoiseLimit RTS.HalvesRule RTS.WarmEx RTS.RateEss RTS.GsrMain
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrEx

theorem cov_le (e : Pl) : ⟪Cv wt err e, e⟫ ≤ 1 / 2 * ‖e‖ ^ 2 := by
  have k : ‖e‖ ^ 2 = ⟪WarmEx.e 0, e⟫ ^ 2 + ⟪WarmEx.e 1, e⟫ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [WarmEx.e, EuclideanSpace.inner_single_left, Fin.sum_univ_two]
  rw [Cv_form, k]
  simp only [wt, err, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_neg_left]
  linarith

theorem Hd_ge (x : Pl) : 1 * ‖x‖ ^ 2 ≤ ⟪Hd x, x⟫ := by rw [Hd_form]; nlinarith [sq_nonneg ⟪WarmEx.e 1, x⟫]

theorem rule_holds : Rule (Fin 2) wt err 1 0.2 := by
  have p0 : ∀ β : Fin 2 → Fin 4, 0 ≤ pr wt β := pr_nonneg wt_nonneg
  have p1 : ∑ β : Fin 2 → Fin 4, pr wt β = 1 := pr_sum wt_sum
  constructor
  · have a : ∑ b : (Fin 2 → Fin 4) × (Fin 2 → Fin 4), pp (pr wt) b * both err b ≤ 1 / 2 := by
      calc _ ≤ ∑ b : (Fin 2 → Fin 4) × (Fin 2 → Fin 4), pp (pr wt) b * (1 / 2) :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (both_le b) (mul_nonneg (p0 _) (p0 _))
        _ = 1 / 2 := by rw [← sum_mul]; simp only [pp, Fintype.sum_prod_type, ← mul_sum, p1, mul_one, one_mul]
    norm_num at a ⊢; linarith
  · have z : exc (Fin 2) wt err 0.2 = 0 := sum_eq_zero fun β _ => by
      rw [max_eq_right (by have := top_le β; norm_num at this ⊢; linarith), mul_zero]
    rw [z]
    have : 0 ≤ tanh (1 * 0.2 / 2 : ℝ) := by
      rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr (by norm_num)) (cosh_pos _).le
    positivity

theorem c_bounds : 0.818 ≤ exp (-1 * 0.2) ∧ exp (-1 * 0.2) ≤ 0.819 := by
  have h5 : exp (-1 * 0.2) ^ 5 = (exp 1)⁻¹ := by rw [← exp_nat_mul, ← exp_neg]; norm_num
  have g := exp_one_gt_d9
  have l := exp_one_lt_d9
  have p := exp_pos (-1 * 0.2)
  constructor
  · by_contra k
    have a := pow_lt_pow_left₀ (not_le.mp k) p.le (n := 5) (by norm_num)
    rw [h5, inv_lt_comm₀ (by positivity) (by positivity)] at a
    norm_num at a; linarith
  · by_contra k
    have a := pow_lt_pow_left₀ (not_le.mp k) (by norm_num) (n := 5) (by norm_num)
    rw [h5, lt_inv_comm₀ (by positivity) (by positivity)] at a
    norm_num at a; linarith

theorem log_bound : log 3.28 ≤ 1.2 := by
  rw [log_le_iff_le_exp (by norm_num)]
  have a : exp 1.2 = exp 1 * exp 0.2 := by rw [← exp_add]; norm_num
  have b := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 0.2 by norm_num)
  have g := exp_one_gt_d9
  rw [a]
  calc (3.28 : ℝ) ≤ 2.7182818283 * (1 + 0.2 + 0.2 ^ 2 / 2) := by norm_num
    _ ≤ _ := by gcongr

/-- **An example for `prop:gauss-rate`.** Fixed starts of the two copies, `h = 0.2`, `γ = 1`, batches of four draws. -/
theorem plane (m : Pl) : ∃ (ν : Measure ((Fin 2 → Fin 4) × (Fin 2 → Fin 4))) (_ : IsProbabilityMeasure ν) (I : Pl →L[ℝ] Pl) (μs : Measure (Pl × Pl)),
    (∀ b, ν.real {b} = pp (pr wt) b) ∧ (∀ x, Hd (I x) = x) ∧ Rule (Fin 2) wt err 1 0.2 ∧
    (∀ (x v x' v' : Pl) (k : ℕ) (u : Pl), ∫⁻ o, ENNReal.ofReal (⟪u, o.1.1 - o.2.1⟫ ^ 2) ∂(Pg2 ν err Hd m 0.2 1 ^ k : Kernel _ _) ((x, v), (x', v')) ≤
      ENNReal.ofReal (1.44 * 0.95 ^ k * ⟪u, I u⟫ * (⟪Hd (x - x'), x - x'⟫ + 5 / 3 * ‖v - v'‖ ^ 2))) ∧
    Fin2 m μs ∧ Pg ν err Hd m 0.2 1 ∘ₘ μs = μs ∧
    ∀ u : Pl, u ≠ 0 → ∀ v : ℝ, v = ∫ o, (⟪u, o.1⟫ - ∫ q, ⟪u, q.1⟫ ∂μs) ^ 2 ∂μs → ∀ k : ℕ,
      1 + 2 * ∑ j ∈ range k, |acov (Pg ν err Hd m 0.2 1) μs (fun o => ⟪u, o.1⟫) (j + 1)| / v ≤ 131 := by
  have p0 : ∀ β : Fin 2 → Fin 4, 0 ≤ pr wt β := pr_nonneg wt_nonneg
  have p1 : ∑ β : Fin 2 → Fin 4, pr wt β = 1 := pr_sum wt_sum
  obtain ⟨ν, hν, hb⟩ := law_batch (μ := pp (pr (J := Fin 2) wt)) (fun b => mul_nonneg (p0 _) (p0 _))
    (by simp only [pp, Fintype.sum_prod_type, ← mul_sum, p1, mul_one])
  obtain ⟨c, hc⟩ : ∃ c, c = exp (-1 * 0.2) := ⟨_, rfl⟩
  obtain ⟨c1, c2⟩ := c_bounds
  rw [← hc] at c1 c2
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = min ((0.2 : ℝ) ^ 2 * (1 / 2) / (2 * (Fintype.card (Fin 2) : ℝ))) (3 / 2) := ⟨_, rfl⟩
  have z1 : z = 0.005 := by rw [hz]; norm_num
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (1 - c) * (1 - c + 19 / 32 * z) / (0.2 ^ 2 * 1) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (1 - c ^ 2) / (4.375 + 2.5 * Q) := ⟨_, rfl⟩
  obtain ⟨r0, r1, I, HI, two, μs, f2, inv, -, -, -, -, ac, -⟩ := gauss_rate (m := m) (J := Fin 2) (ν := ν) (ξ := err) (H := Hd) (h := 0.2) (γ := 1) (l := 1)
    wt_nonneg wt_sum err_mean (by simp) hb Hd_sym one_pos Hd_ge (by norm_num) one_pos (fun x => by have := Hd_le x; norm_num; linarith) cov_le (by norm_num)
    hz hc hQ hr (.inr ⟨rfl, rfl, rule_holds⟩)
  have Q0 : 0 ≤ Q := by rw [hQ, z1]; exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  have Q1 : Q ≤ 0.842 := by rw [hQ, z1, div_le_iff₀ (by norm_num)]; nlinarith
  have rl : 0.05 ≤ r := by rw [hr, le_div_iff₀ (by linarith)]; nlinarith
  have inv0 : ∀ u, 0 ≤ ⟪u, I u⟫ := fun u => by
    have := (Hd_ge (I u)); rw [HI] at this; exact le_trans (by positivity) this
  refine ⟨ν, hν, I, μs, hb, HI, rule_holds, fun x v x' v' k u => ?_, f2, inv, fun u hu v hv k => (ac u hu v hv k).trans ?_⟩
  · obtain ⟨N, hN⟩ : ∃ N, N = ⟪Hd (x - x'), x - x'⟫ + 5 / 3 * ‖v - v'‖ ^ 2 := ⟨_, rfl⟩
    have N0 : 0 ≤ N := by rw [hN]; exact add_nonneg (le_trans (by positivity) (Hd_ge (x - x'))) (by positivity)
    have t := two (Measure.dirac ((x, v), (x', v'))) N N0 (by
      rw [lintegral_dirac' _ (by fun_prop : Continuous fun o : (Pl × Pl) × (Pl × Pl) =>
        ⟪Hd (o.1.1 - o.2.1), o.1.1 - o.2.1⟫ + 5 / 3 * ‖o.1.2 - o.2.2‖ ^ 2).measurable.ennreal_ofReal, hN]) k u
    rw [Measure.dirac_bind (Kernel.measurable _)] at t
    rw [← hN]
    refine t.trans (ENNReal.ofReal_le_ofReal ?_)
    have := inv0 u
    have q0 : 0 ≤ 1 - r := by linarith
    gcongr
    · linarith
    · linarith
  · have a : log (5 / 3 * (1.146 / 0.841) * (1.1 + 0.4 * Q)) ≤ 1.2 :=
      (log_le_log (by positivity) (by norm_num; linarith)).trans log_bound
    have b : 4 / r ≤ 80 := by rw [div_le_iff₀ r0]; linarith
    have d : 2 / r ≤ 40 := by rw [div_le_iff₀ r0]; linarith
    have e : 2 / r * log (5 / 3 * (1.146 / 0.841) * (1.1 + 0.4 * Q)) ≤ 40 * 1.2 := by
      calc _ ≤ 2 / r * 1.2 := mul_le_mul_of_nonneg_left a (by positivity)
        _ ≤ _ := by gcongr
    linarith

end RTS.GsrEx
