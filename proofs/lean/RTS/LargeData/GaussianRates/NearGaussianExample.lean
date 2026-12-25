import RTS.LargeData.GaussianRates.NearGaussianAlgorithmLaw
import RTS.LargeData.GaussianRates.MeanDampingLowerBound

/-!
# An example for `prop:near-gauss`

On the line, the target has the density proportional to `exp(-y²/2) (1 + y²)^(-κ/2)`, which is not Gaussian, and the error of a score is one of
`± (2 - κ y² / (1 + y²))` with equal probabilities, so that it depends on the position. With batches of four draws, the step `h = 0.4` and `exp(-γ h) = 1/2`, the
step rule holds at the mode. For `κ ≤ 10⁻⁴` the algorithm has a stationary law with finite second moments, and every such law has a second moment of the
position between `0.841 - 2700 κ` and `1.146 + 2700 κ`. All hypotheses of `GsrRule.near_gauss` and `GsrExist.exists_alg` hold.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrWit

open BatchVar CutSharp DampCov NoiseLimit HalvesRule RateAlgo RateEnergy GsrStep GsrWork GsrRule GsrExist GsrMargin

/-- Equal probabilities. -/
noncomputable def wt (_ : Fin 2) : ℝ := 1 / 2

/-- The sign of the error. -/
def sg : Fin 2 → ℝ := ![1, -1]

/-- The errors of the scores. -/
noncomputable def err (κ : ℝ) (i : Fin 2) (y : ℝ) : ℝ := sg i * (2 - κ * (y ^ 2 / (1 + y ^ 2)))

/-- The score of the target. -/
noncomputable def scr (κ : ℝ) (y : ℝ) : ℝ := -y - κ * (y / (1 + y ^ 2))

/-- The potential of the target. -/
noncomputable def pot (κ : ℝ) (y : ℝ) : ℝ := y ^ 2 / 2 + κ / 2 * log (1 + y ^ 2)

theorem inn (x y : ℝ) : ⟪x, y⟫ = x * y := by simp [mul_comm]

theorem nsq (x : ℝ) : ‖x‖ ^ 2 = x ^ 2 := by rw [norm_eq_abs, sq_abs]

theorem wt0 (i : Fin 2) : 0 ≤ wt i := by unfold wt; norm_num

theorem wt1 : ∑ i, wt i = 1 := by simp [wt]

theorem sg_sq (i : Fin 2) : sg i ^ 2 = 1 := by fin_cases i <;> simp [sg]

theorem mean0 (κ y : ℝ) : ∑ i, wt i • err κ i y = 0 := by
  rw [Fin.sum_univ_two]; simp only [wt, err, sg, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The dependence of the errors on the position is bounded. -/
theorem g_bd (y : ℝ) : 0 ≤ y ^ 2 / (1 + y ^ 2) ∧ y ^ 2 / (1 + y ^ 2) ≤ 1 :=
  ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

/-- It has the Lipschitz constant one. -/
theorem g_lip (x y : ℝ) : (x ^ 2 / (1 + x ^ 2) - y ^ 2 / (1 + y ^ 2)) ^ 2 ≤ (x - y) ^ 2 := by
  have e : x ^ 2 / (1 + x ^ 2) - y ^ 2 / (1 + y ^ 2) = (x - y) * ((x + y) / ((1 + x ^ 2) * (1 + y ^ 2))) := by field_simp; ring
  have b : ((x + y) / ((1 + x ^ 2) * (1 + y ^ 2))) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    nlinarith [sq_nonneg (x - y), sq_nonneg (x * y), sq_nonneg x, sq_nonneg y, mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  rw [e, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) b

section target
variable {κ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1)
include κ0 κ1

theorem log_le (y : ℝ) : 0 ≤ log (1 + y ^ 2) ∧ log (1 + y ^ 2) ≤ y ^ 2 := by
  have := κ0
  have := κ1
  exact ⟨log_nonneg (by nlinarith [sq_nonneg y]), by have := log_le_sub_one_of_pos (show 0 < 1 + y ^ 2 by positivity); linarith⟩

/-- The potential satisfies the conditions. -/
theorem pot_ok : Pot (pot κ) (scr κ) (ContinuousLinearMap.id ℝ ℝ) 0 2 0.4 (1 / 2) where
  cU := by
    unfold pot
    exact ((continuous_id.pow 2).div_const 2).add (continuous_const.mul (Continuous.log (by fun_prop) fun y => by positivity))
  sm := fun y e => by
    have p : 0 < 1 + y ^ 2 := by positivity
    have l : log (1 + (y + e) ^ 2) ≤ log (1 + y ^ 2) + (2 * y * e + e ^ 2) / (1 + y ^ 2) := by
      have a := log_le_sub_one_of_pos (show 0 < (1 + (y + e) ^ 2) / (1 + y ^ 2) by positivity)
      rw [log_div (by positivity) p.ne'] at a
      have k : (1 + (y + e) ^ 2) / (1 + y ^ 2) - 1 = (2 * y * e + e ^ 2) / (1 + y ^ 2) := by field_simp; ring
      linarith
    have l2 := mul_le_mul_of_nonneg_left l (show 0 ≤ κ / 2 by linarith)
    have q : κ / 2 * (e ^ 2 / (1 + y ^ 2)) ≤ 1 / 2 * e ^ 2 := by
      have : e ^ 2 / (1 + y ^ 2) ≤ e ^ 2 := div_le_self (sq_nonneg e) (by nlinarith [sq_nonneg y])
      have h0 : 0 ≤ e ^ 2 / (1 + y ^ 2) := by positivity
      nlinarith
    rw [inn, nsq]
    unfold pot scr
    have k : κ / 2 * ((2 * y * e + e ^ 2) / (1 + y ^ 2)) = κ * (y / (1 + y ^ 2)) * e + κ / 2 * (e ^ 2 / (1 + y ^ 2)) := by field_simp
    rw [mul_add, k] at l2
    linarith
  U0 := fun y => by have := (log_le κ0 κ1 y).1; unfold pot; positivity
  U1 := fun y => by
    have := mul_le_mul_of_nonneg_left (log_le κ0 κ1 y).2 (show 0 ≤ κ / 2 by linarith)
    rw [ContinuousLinearMap.id_apply, inn, sub_zero]
    unfold pot
    nlinarith [sq_nonneg y]
  M0 := two_pos
  hM := by norm_num

theorem score (y : ℝ) : ‖scr κ y + (ContinuousLinearMap.id ℝ ℝ) (y - 0)‖ ≤ κ * ‖(ContinuousLinearMap.id ℝ ℝ) (y - 0)‖ := by
  have := κ1
  have e : scr κ y + (ContinuousLinearMap.id ℝ ℝ) (y - 0) = -κ * (y / (1 + y ^ 2)) := by rw [ContinuousLinearMap.id_apply]; unfold scr; ring
  rw [e, norm_mul, norm_neg, norm_eq_abs, abs_of_nonneg κ0, ContinuousLinearMap.id_apply, sub_zero, norm_div]
  refine mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg y) ?_) κ0
  rw [norm_eq_abs, abs_of_pos (by positivity)]
  nlinarith [sq_nonneg y]

/-- The condition that holds for a convex potential. -/
theorem star (y : ℝ) : pot κ y ≤ -⟪scr κ y, y - 0⟫ := by
  have a := mul_le_mul_of_nonneg_left (log_le κ0 κ1 y).2 (show 0 ≤ κ / 2 by linarith)
  have b : 0 ≤ κ * (y ^ 2 / (1 + y ^ 2)) := by positivity
  have e : -((-y - κ * (y / (1 + y ^ 2))) * y) = y ^ 2 + κ * (y ^ 2 / (1 + y ^ 2)) := by field_simp; ring
  rw [inn, sub_zero]
  unfold pot scr
  rw [e]
  nlinarith [sq_nonneg y]

theorem err_le (i : Fin 2) (y : ℝ) : ‖err κ i y‖ ≤ 2 := by
  obtain ⟨g0, g1⟩ := g_bd y
  have a : |sg i| = 1 := by fin_cases i <;> simp [sg]
  have b : κ * (y ^ 2 / (1 + y ^ 2)) ≤ 1 := by nlinarith
  have c : 0 ≤ κ * (y ^ 2 / (1 + y ^ 2)) := by positivity
  rw [err, norm_mul, norm_eq_abs, a, one_mul, norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

end target

/-! ### The errors at the mode -/

theorem err0 (κ : ℝ) (i : Fin 2) : err κ i 0 = sg i * 2 := by simp [err]

theorem cov0 (κ e : ℝ) : ⟪Cv wt (fun i => err κ i 0) e, e⟫ = 4 * e ^ 2 := by
  rw [Cv_form, Fin.sum_univ_two, inn, inn, err0, err0]
  simp only [wt, sg, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- The estimate from a half with two draws. -/
theorem half_form (κ : ℝ) (β : Fin 2 → Fin 2) (x : ℝ) :
    ⟪Rb (fun i => err κ i 0) 1 β x, x⟫ = ((err κ (β 0) 0 - err κ (β 1) 0) * x) ^ 2 / 8 := by
  change ⟪(1 / 2 : ℝ) • Zh (fun i => err κ i 0) 1 β x, x⟫ = _
  rw [real_inner_smul_left, Zh_form]
  simp only [av, Fin.sum_univ_two, Fintype.card_fin, inner_sub_left, inner_add_left, real_inner_smul_left, inn]
  norm_num
  ring

theorem half_le (κ : ℝ) (β : Fin 2 → Fin 2) (x : ℝ) : ⟪Rb (fun i => err κ i 0) 1 β x, x⟫ ≤ 2 * ‖x‖ ^ 2 := by
  rw [half_form, nsq, err0, err0, mul_pow]
  have a := sg_sq (β 0)
  have b := sg_sq (β 1)
  have c : (sg (β 0) * 2 - sg (β 1) * 2) ^ 2 ≤ 16 := by nlinarith [sq_nonneg (sg (β 0) + sg (β 1))]
  have := mul_le_mul_of_nonneg_right c (sq_nonneg x)
  linarith

theorem Rb_symm (κ : ℝ) (β : Fin 2 → Fin 2) (x y : ℝ) : ⟪Rb (fun i => err κ i 0) 1 β x, y⟫ = ⟪x, Rb (fun i => err κ i 0) 1 β y⟫ :=
  (half_batch (J := Fin 2) (h := 1) wt0 wt1 (mean0 κ 0) (by simp)).sym β x y

theorem top_le (κ : ℝ) (β : Fin 2 → Fin 2) : top (fun i => err κ i 0) β ≤ 2 := CostRule.lmax_le_of (Rb_symm κ β) (by norm_num) (half_le κ β)

theorem both_le (κ : ℝ) (b : (Fin 2 → Fin 2) × (Fin 2 → Fin 2)) : both (fun i => err κ i 0) b ≤ 2 := by
  refine CostRule.lmax_le_of (fun x y => ?_) (by norm_num) fun x => ?_
  · rw [← real_inner_comm x, pool_form, pool_form, Rb_symm, Rb_symm, real_inner_comm x, real_inner_comm x]
  · rw [pool_form]
    have := half_le κ b.1 x
    have := half_le κ b.2 x
    linarith

theorem exc0 (κ : ℝ) : exc (Fin 2) wt (fun i => err κ i 0) 0.4 = 0 := sum_eq_zero fun β _ => by
  rw [max_eq_right (by have := top_le κ β; norm_num at this ⊢; linarith), mul_zero]

/-- The step rule holds at the mode. -/
theorem rule_ok (κ : ℝ) {γ : ℝ} (γ0 : 0 < γ) : Rule (Fin 2) wt (fun i => err κ i 0) γ 0.4 := by
  have p0 : ∀ β : Fin 2 → Fin 2, 0 ≤ pr wt β := pr_nonneg wt0
  have p1 : ∑ β : Fin 2 → Fin 2, pr wt β = 1 := pr_sum wt1
  constructor
  · have a : ∑ b : (Fin 2 → Fin 2) × (Fin 2 → Fin 2), pp (pr wt) b * both (fun i => err κ i 0) b ≤ 2 := by
      calc _ ≤ ∑ b : (Fin 2 → Fin 2) × (Fin 2 → Fin 2), pp (pr wt) b * 2 :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (both_le κ b) (mul_nonneg (p0 _) (p0 _))
        _ = 2 := by rw [← sum_mul]; simp only [pp, Fintype.sum_prod_type, ← mul_sum, p1, mul_one, one_mul]
    norm_num at a ⊢; linarith
  · rw [exc0]
    have : 0 ≤ tanh (γ * 0.4 / 2 : ℝ) := by
      rw [tanh_eq_sinh_div_cosh]; exact div_nonneg (sinh_nonneg_iff.mpr (by positivity)) (cosh_pos _).le
    positivity

/-- The size of the correction. -/
theorem num {κ δ L θ Q r F P η Z Υ M₄ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 10000) (hδ : δ = 0.22 * κ) (hL : L = 0.22 * κ) (hθ : θ = 0.2 * κ)
    (hQ : Q = 1.859375) (hr : r = 0.2625 / (1 + Q)) (hZ : Z = 0.16) (hΥ : Υ = 16.39)
    (hM₄ : M₄ = √(29 / 0.83 * (2.1 * Υ + 0.96 * Z + Υ ^ 2 / 45))) (hF : F = 2.5 * δ + 0.76 * κ + 1.8 * θ)
    (hP : P = 0.84 * κ + 25 * (1.5 * δ ^ 2 + 2.2 * δ + 0.68 * L * M₄)) (hη : η = P / (2 * √(r * 0.08)) + F * (3.6 + F) / 0.08) :
    0 ≤ η ∧ η ≤ 1000 * κ := by
  have m0 : 0 ≤ M₄ := by rw [hM₄]; positivity
  have m1 : M₄ ≤ 38 := by rw [hM₄, Real.sqrt_le_left (by norm_num), hΥ, hZ]; norm_num
  have r1 : 0.0917 ≤ r := by rw [hr, hQ]; norm_num
  have s1 : 0.085 ≤ √(r * 0.08) := Real.le_sqrt_of_sq_le (by norm_num at r1 ⊢; linarith)
  have F1 : F = 1.67 * κ := by rw [hF, hδ, hθ]; ring
  have P1 : P ≤ 155.1 * κ := by
    have a : κ ^ 2 ≤ 1 / 10000 * κ := by nlinarith
    have b : κ * M₄ ≤ κ * 38 := mul_le_mul_of_nonneg_left m1 κ0
    rw [hP, hδ, hL]; nlinarith
  have P0 : 0 ≤ P := by rw [hP, hδ, hL]; positivity
  have F0 : 0 ≤ F := by rw [F1]; positivity
  refine ⟨by rw [hη]; positivity, ?_⟩
  have t1 : P / (2 * √(r * 0.08)) ≤ 913 * κ := by
    rw [div_le_iff₀ (by linarith)]
    have : 913 * κ * (2 * 0.085) ≤ 913 * κ * (2 * √(r * 0.08)) := by gcongr
    linarith
  have t2 : F * (3.6 + F) / 0.08 ≤ 76 * κ := by
    rw [div_le_iff₀ (by norm_num), F1]; nlinarith
  rw [hη]; linarith

/-- **An example for `prop:near-gauss`.** The target is not Gaussian and the errors depend on the position. -/
theorem line {κ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 10000) : ∃ (ν : Measure ((Fin 2 → Fin 2) × (Fin 2 → Fin 2))) (_ : IsProbabilityMeasure ν) (γ : ℝ),
    0 < γ ∧ (∀ b, ν.real {b} = pp (pr wt) b) ∧ Rule (Fin 2) wt (fun i => err κ i 0) γ 0.4 ∧
    (∃ μ : Measure (ℝ × ℝ), Fin2 0 μ ∧ Pa ν (scr κ) (err κ) 0.4 γ ∘ₘ μ = μ) ∧
    ∀ μ : Measure (ℝ × ℝ), Fin2 0 μ → Pa ν (scr κ) (err κ) 0.4 γ ∘ₘ μ = μ →
      0.841 - 2700 * κ ≤ ∫ o, o.1 ^ 2 ∂μ ∧ ∫ o, o.1 ^ 2 ∂μ ≤ 1.146 + 2700 * κ := by
  have κ2 : κ ≤ 1 := by linarith
  have p0 : ∀ β : Fin 2 → Fin 2, 0 ≤ pr wt β := pr_nonneg wt0
  have p1 : ∑ β : Fin 2 → Fin 2, pr wt β = 1 := pr_sum wt1
  obtain ⟨ν, hν, hb⟩ := law_batch (μ := pp (pr (J := Fin 2) wt)) (fun b => mul_nonneg (p0 _) (p0 _))
    (by simp only [pp, Fintype.sum_prod_type, ← mul_sum, p1, mul_one])
  have γ0 : 0 < log 2 / 0.4 := div_pos (log_pos (by norm_num)) (by norm_num)
  have hc : (1 / 2 : ℝ) = exp (-(log 2 / 0.4) * 0.4) := by
    rw [neg_mul, div_mul_cancel₀ _ (by norm_num), exp_neg, exp_log two_pos, one_div]
  have dc : Continuous fun y : ℝ => 1 + y ^ 2 := by fun_prop
  have d0 : ∀ y : ℝ, 1 + y ^ 2 ≠ 0 := fun y => by positivity
  have q1 : Continuous fun y : ℝ => y / (1 + y ^ 2) := Continuous.div continuous_id dc d0
  have q2 : Continuous fun y : ℝ => y ^ 2 / (1 + y ^ 2) := Continuous.div (continuous_id.pow 2 : Continuous fun y : ℝ => y ^ 2) dc d0
  have cs : Continuous (scr κ) := by unfold scr; fun_prop
  have cξ : ∀ i, Continuous (err κ i) := fun i => by unfold err; fun_prop
  have hl : ∀ x : ℝ, 1 * ‖x‖ ^ 2 ≤ ⟪(ContinuousLinearMap.id ℝ ℝ) x, x⟫ := fun x => by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
  have P := pot_ok κ0 κ2
  have diff : ∀ (x y : ℝ), ∑ i, wt i * ‖err κ i x - err κ i y‖ ^ 2 = κ ^ 2 * (x ^ 2 / (1 + x ^ 2) - y ^ 2 / (1 + y ^ 2)) ^ 2 := fun x y => by
    rw [Fin.sum_univ_two, nsq, nsq]; simp only [wt, err, sg, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine ⟨ν, hν, log 2 / 0.4, γ0, hb, rule_ok κ γ0, exists_alg wt0 wt1 (mean0 κ) (by simp) one_pos hl (by norm_num) γ0 hc le_rfl P cs cξ (err_le κ0 κ2)
    (by linarith) (score κ0 κ2) (star κ0 κ2), fun μ f2 inv => ?_⟩
  have := f2.1
  have s1 : √(1 : ℝ) = 1 := Real.sqrt_one
  have s4 : √(2 * (Fintype.card (Fin 2) : ℝ)) = 2 := by
    rw [Fintype.card_fin, show (2 * ((2 : ℕ) : ℝ)) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have sz : √(0.16 : ℝ) = 0.4 := by rw [show (0.16 : ℝ) = 0.4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  obtain ⟨M₄, hM₄⟩ : ∃ x, x = √(29 / 0.83 * (2.1 * (16.39 : ℝ) + 0.96 * 0.16 + 16.39 ^ 2 / 45)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ x, x = 2.5 * (0.22 * κ) + 0.76 * κ + 1.8 * (0.2 * κ) := ⟨_, rfl⟩
  obtain ⟨P', hP⟩ : ∃ x, x = 0.84 * κ + 25 * (1.5 * (0.22 * κ) ^ 2 + 2.2 * (0.22 * κ) + 0.68 * (0.22 * κ) * M₄) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ x, x = 0.2625 / (1 + (1.859375 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ x, x = P' / (2 * √(r * 0.08)) + F * (3.6 + F) / 0.08 := ⟨_, rfl⟩
  obtain ⟨η0, η1⟩ := num κ0 κ1 rfl rfl rfl rfl hr rfl rfl hM₄ hF hP hη
  obtain ⟨I, hI, b⟩ := near_gauss (J := Fin 2) (ν := ν) (w := wt) (ξ := err κ) (s := scr κ) (H := ContinuousLinearMap.id ℝ ℝ) (m := 0) (h := 0.4)
    (l := 1) (Λ := 1) (c := 1 / 2) (γ := log 2 / 0.4) (n₀ := 2) (ℓ := κ) (ρ := κ) (ε := κ) (S2 := 4) (z := 0.16) (a := 0.08) (d := 1) (δ := 0.22 * κ)
    (L := 0.22 * κ) (θ := 0.2 * κ) (Q := 1.859375) (r := r) (F := F) (P := P') (η := η) (Z := 0.16) (Υ := 16.39) (M₄ := M₄) (M := 2) (μ := μ)
    wt0 wt1 (mean0 κ) (by simp) hb (fun x y => rfl) one_pos hl (fun x => by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul])
    (by norm_num) γ0 (by norm_num) hc le_rfl P.cU P.sm P.U0 P.U1 two_pos P.hM cs cξ (by norm_num) (err_le κ0 κ2) κ0
    (fun x y => by rw [diff, nsq]; exact mul_le_mul_of_nonneg_left (g_lip x y) (sq_nonneg κ)) κ0
    (fun y => by
      rw [diff]
      have g := g_bd y
      have : (y ^ 2 / (1 + y ^ 2) - 0 ^ 2 / (1 + 0 ^ 2)) ^ 2 ≤ 1 := by rw [zero_pow two_ne_zero, zero_div, sub_zero]; exact pow_le_one₀ g.1 g.2
      nlinarith [sq_nonneg κ])
    κ0 κ2 (score κ0 κ2) (fun e => by rw [cov0, nsq]) (by norm_num) (by norm_num) (by norm_num)
    (fun e => by
      have := loss_low (J := Fin 2) wt0 wt1 (mean0 κ 0) (by simp) 0.4 e
      rw [cov0, exc0, nsq] at this
      rw [nsq]
      norm_num at this ⊢; linarith)
    (.inr ⟨rfl, rfl, rule_ok κ γ0⟩) f2 inv (by simp) (by norm_num; ring) (by norm_num; ring) (by rw [s4]; ring)
    (by norm_num) (by rw [hr]; norm_num) (by norm_num) (by norm_num) (by rw [hM₄]; norm_num) (by rw [hF, s1]; ring) (by rw [hP, s1]; ring) (by rw [hη, sz]; ring) (by linarith)
  have I1 : I 1 = 1 := hI 1
  have e := b 1
  rw [I1] at e
  simp only [inn, sub_zero, one_mul, mul_one] at e
  exact ⟨by linarith [e.1], by linarith [e.2.1]⟩

end RTS.GsrWit
