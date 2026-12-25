import RTS.LargeData.Window.LargeDataWarmUp
import RTS.LargeData.DataSets.CauchyLocationModel

/-!
# The window and the warm-up for a loss that is not convex (paper: `thm:large-data`)

`BigDataEx` treats a location parameter with Cauchy errors. Its data sets satisfy the assumptions of the theorem with the same constants for every number `N = 2 n` of data. Here `BigWin.rate` and `BigWarm.rate` are applied to them.

* `rule_of_le`: small kicks from single data satisfy the step rule.
* `cauchy_window`: batches of four data, the step `1 / N` and the friction `0.7`. The covariance of the stationary law is between `0.841` and `1.146` times `(N H)⁻¹`.
* `cauchy_warm`: a fixed number of batches is enough for a warm-up that fails with probability at most `0.01`, for all large data sets.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigWarmEx

open BigDefs BigWin BigDataEx BigDataBall BigWinNoise HalvesRule
open BatchVar (pr pr_nonneg pr_sum)
open CutSharp (pp)

/-- **Small kicks satisfy the step rule**: if every datum gives a kick of size at most `B` with `B² ≤ 0.8`, no estimate exceeds the cut. -/
theorem rule_of_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {J : Type*} [Fintype J] [DecidableEq J]
    {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E} {h γ B : ℝ} (hN : 2 ≤ Fintype.card J) (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) (h0 : 0 < h) (hγ : 0 < γ)
    (hB : ∀ i, |h| * ‖ξ i‖ ≤ B) (B2 : B ^ 2 ≤ 0.8) : Rule J w ξ γ h := by
  have p0 : ∀ a : J → ι, 0 ≤ pr w a := pr_nonneg w0
  have p1 : ∑ a : J → ι, pr w a = 1 := pr_sum w1
  have t0 : 0 ≤ tanh (γ * h / 2) := (KickStep.tanh_le (by positivity)).1
  have h2 : 0 < h ^ 2 := by positivity
  constructor
  · have one : ∀ b : (J → ι) × (J → ι), both ξ b ≤ 0.4 / h ^ 2 := fun b => by
      refine CostRule.lmax_le_of (fun x y => ?_) (by positivity) fun x => ?_
      · change ⟪(1 / 2 : ℝ) • (CutSharp.Rb ξ 1 b.1 x + CutSharp.Rb ξ 1 b.2 x), y⟫ = ⟪x, (1 / 2 : ℝ) • (CutSharp.Rb ξ 1 b.1 y + CutSharp.Rb ξ 1 b.2 y)⟫
        rw [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, Rb_sym, Rb_sym]
      · rw [CutSharp.pool_form]
        have k : ∀ β : J → ι, ⟪CutSharp.Rb ξ 1 β x, x⟫ ≤ 0.4 / h ^ 2 * ‖x‖ ^ 2 := fun β => by
          have a := BigDataGap.half_le hN hB β x
          rw [← CutSharp.Rb_scale ξ h β] at a
          change ⟪h ^ 2 • CutSharp.Rb ξ 1 β x, x⟫ ≤ _ at a
          rw [real_inner_smul_left] at a
          rw [div_mul_eq_mul_div, le_div_iff₀ h2]
          nlinarith [sq_nonneg ‖x‖]
        linarith [k b.1, k b.2]
    calc h ^ 2 * ∑ b : (J → ι) × (J → ι), pp (pr w) b * both ξ b ≤ h ^ 2 * ∑ b : (J → ι) × (J → ι), pp (pr w) b * (0.4 / h ^ 2) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (one b) (mul_nonneg (p0 _) (p0 _))) h2.le
      _ = 0.4 := by rw [← sum_mul, WarmRule.pp_sum p1]; field_simp
  · have e : exc J w ξ h = 0 := sum_eq_zero fun β _ => by
      rw [max_eq_right (by linarith [top_le (ξ := ξ) hN hB β]), mul_zero]
    rw [e]; positivity

/-- The law of a batch exists. -/
theorem batch_exists (n : ℕ) (n0 : 0 < n) : ∃ (ν : Measure ((Fin 2 → Fin n × Bool) × (Fin 2 → Fin n × Bool))) (_ : IsProbabilityMeasure ν),
    ∀ b, ν.real {b} = pp (pr (unif (Fin n × Bool))) b := by
  have c0 : 0 < Fintype.card (Fin n × Bool) := by simp; exact n0
  have s : ∑ β : Fin 2 → Fin n × Bool, pr (unif (Fin n × Bool)) β = 1 := pr_sum (unif_sum c0)
  have p1 : ∑ b : (Fin 2 → Fin n × Bool) × (Fin 2 → Fin n × Bool), pp (pr (unif (Fin n × Bool))) b = 1 := by
    simp only [pp, Fintype.sum_prod_type, ← mul_sum, s, mul_one]
  obtain ⟨ν, hν, h⟩ := CutSharp.law_batch (μ := pp (pr (J := Fin 2) (unif (Fin n × Bool)))) (fun b => mul_nonneg (pr_nonneg unif_nonneg _) (pr_nonneg unif_nonneg _)) p1
  exact ⟨ν, hν, h⟩

/-- The curvature of the loss at the mode. -/
noncomputable def curvC : ℝ →L[ℝ] ℝ := (24 / 25 : ℝ) • ContinuousLinearMap.id ℝ ℝ

theorem curvC_form (x : ℝ) : ⟪curvC x, x⟫ = 24 / 25 * ‖x‖ ^ 2 := by
  change ⟪(24 / 25 : ℝ) • x, x⟫ = _
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- **The window theorem for the data sets with Cauchy errors**: batches of four data, the step `1 / N` with `N = 2 n`, the friction `0.7`, and a start at the mode with a standard normal velocity. The step satisfies the step rule. -/
theorem cauchy_window : ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ n : ℕ, M / ε ^ 5 ≤ n →
    ∃ (ν : Measure ((Fin 2 → Fin n × Bool) × (Fin 2 → Fin n × Bool))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (unif (Fin n × Bool))) b) ∧
      Win (grad n) 0 curvC 0 ν (1 / (n * 2)) 0.7 ((dirac 0).prod (stdGaussian ℝ)) 0.841 1.146 ε (C * log (1 / ε)) T := by
  obtain ⟨a₁, C, C0, main⟩ := BigWin.rate.{0, 0, 0} (E := ℝ) (J := Fin 2) (κ := 2) (l := 24 / 25) (ς := 16 / 25) (r := 1) (β₀ := 1) (β₁ := 1) (γ₀ := 0.7) (γ₁ := 0.7) (C₀ := 6)
    (by simp) one_pos (by norm_num)
  refine ⟨C, C0, fun T => ?_⟩
  obtain ⟨M, M0, main⟩ := main T
  refine ⟨M, M0, fun ε ε0 ε1 n hn => ?_⟩
  have n1 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have n0 : 0 < n := by exact_mod_cast n1
  have n2 : (1 : ℝ) ≤ n := by exact_mod_cast n0
  obtain ⟨ν, hν, law⟩ := batch_exists n n0
  refine ⟨ν, hν, law, ?_⟩
  have c0 : 0 < Fintype.card (Fin n × Bool) := by simp; exact n0
  have e1 : (Fintype.card (Fin n × Bool) : ℝ) * (1 / (n * 2)) = 1 := by rw [card_two]; field_simp
  have h := main ε ε0 ε1 (by rw [card_two]; linarith) (cauchy_data n) 0 (by simp) ν law (1 / (n * 2)) 0.7 e1.ge e1.le le_rfl le_rfl ((dirac 0).prod (stdGaussian ℝ))
    (start_le (by rw [card_two]; linarith) (by positivity) e1.le)
  refine h.2.1 (rule_of_le (B := 0.8) (by simp) unif_nonneg (unif_sum c0) (by positivity) (by norm_num) (fun i => ?_) (by norm_num))
  rw [err_mode (cauchy_data n), abs_of_pos (by positivity), norm_smul, norm_neg, norm_of_nonneg (Nat.cast_nonneg _), ← mul_assoc, mul_comm (1 / ((n : ℝ) * 2)), e1, one_mul]
  rcases i with ⟨k, _ | _⟩ <;> simp only [grad, BigDataEx.val, BigDataEx.slope, if_true, Bool.false_eq_true, if_false, Real.norm_eq_abs] <;> norm_num [abs_le]

/-- **The warm-up for the data sets with Cauchy errors.** The power iteration uses the curvature `N 24 / 25` at the mode. There is a number `R` of batches for which the warm-up fails with probability at most `0.01`, for all large
data sets, together for every accuracy `ε` with `N ≥ M / ε ^ 5`. -/
theorem cauchy_warm : ∃ (β₀ C : ℝ) (R : ℕ), 0 < β₀ ∧ 0 < C ∧ ∀ T : ℝ, ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, M ≤ n →
    ∃ (ν : Measure ((Fin 2 → Fin n × Bool) × (Fin 2 → Fin n × Bool))) (_ : IsProbabilityMeasure ν), (∀ b, ν.real {b} = pp (pr (unif (Fin n × Bool))) b) ∧
      (WarmUp.draws R ν ℝ).real {ω | ¬ (β₀ ≤ n * 2 * WarmUp.step (fun i => err (grad n) i 0) (((n : ℝ) * 2) • curvC) 0.7 ω ∧
        ∀ h, β₀ ≤ n * 2 * h → h ≤ WarmUp.step (fun i => err (grad n) i 0) (((n : ℝ) * 2) • curvC) 0.7 ω → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → M / ε ^ 5 ≤ n * 2 →
          Win (grad n) 0 curvC 0 ν h 0.7 ((dirac 0).prod (stdGaussian ℝ)) 0.841 1.146 ε (C * log (1 / ε)) T)} ≤ 0.01 := by
  obtain ⟨β₀, c, C, β0, c0, C0, main⟩ := BigWarm.rate.{0, 0, 0} (E := ℝ) (J := Fin 2) (κ := 2) (l := 24 / 25) (ς := 16 / 25) (r := 1) (γ₀ := 0.7) (γ₁ := 0.7) (C₀ := 0) (Λ := 24 / 25)
    (by simp) (by norm_num)
  refine ⟨β₀, C, ⌈100 / c⌉₊, β0, C0, fun T => ?_⟩
  obtain ⟨M, M0, main⟩ := main T
  refine ⟨M, M0, fun n hn => ?_⟩
  have n1 : (0 : ℝ) < n := M0.trans_le hn
  have n0 : 0 < n := by exact_mod_cast n1
  obtain ⟨ν, hν, law⟩ := batch_exists n n0
  refine ⟨ν, hν, law, ?_⟩
  have form : ∀ x, ⟪(((n : ℝ) * 2) • curvC) x, x⟫ = n * 2 * (24 / 25 * ‖x‖ ^ 2) := fun x => by rw [form_N, curvC_form]
  have h := main (by rw [card_two]; linarith) (cauchy_data n) 0 (by simp) ν law 0.7 le_rfl le_rfl (((n : ℝ) * 2) • curvC) (symm_N (cauchy_data n) _)
    (fun x hx => by rw [form]; have := norm_pos_iff.mpr hx; positivity) (fun x => by rw [form, card_two]; exact le_of_eq (by ring)) ⌈100 / c⌉₊
  rw [card_two] at h
  refine h.trans ?_
  have a : 100 ≤ c * ⌈100 / c⌉₊ := by
    calc (100 : ℝ) = c * (100 / c) := by field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  calc exp (-(c * ⌈100 / c⌉₊)) ≤ exp (-100) := exp_le_exp.mpr (by linarith)
    _ = (exp 100)⁻¹ := exp_neg _
    _ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (100 : ℝ)])
    _ = 0.01 := by norm_num

end RTS.BigWarmEx
