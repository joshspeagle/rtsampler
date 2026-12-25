import RTS.LargeData.GaussianRates.NearGaussianExample
import RTS.LargeData.NearMode.ChainNearMode

/-!
# An example for conditions that hold only near the mode

This file belongs to the second online appendix of the paper on the thermostat, to the part after the
proposition on targets that are close to a normal target (`prop:f-near`).

On the line, the target has the density proportional to `exp (-y ^ 2 / 2 - k * y ^ 4 / 4)`. For `0 < k` its scores satisfy the conditions of
`prop:f-near` on the whole space with no constants at all (`not_close`), because the quartic term is not small far from the mode. In the ball of radius `2 * R` they
hold with constants of the order `k * R ^ 2` (`quartic_close`). The theorem `quartic` applies `chain_near_mode` with the batches, the step and the errors of
`NearGaussianExample.lean`. All its hypotheses hold if `8 * k * R ^ 2 ≤ κ` and `κ ≤ 1 / 10000`.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory Metric
open scoped RealInnerProductSpace ENNReal

namespace RTS.NearMode

open BatchVar CutSharp DampCov NoiseLimit HalvesRule RateAlgo RateEnergy GsrStep GsrWork GsrRule GsrExist GsrMargin GsrWit

/-- The negative log density, up to a constant. -/
noncomputable def pot4 (k y : ℝ) : ℝ := y ^ 2 / 2 + k / 4 * y ^ 4

/-- The score of the target. -/
noncomputable def scr4 (k y : ℝ) : ℝ := -y - k * y ^ 3

/-- **Near the mode the conditions hold.** The constants are `1 + 12 * k * R ^ 2` and `4 * k * R ^ 2` if `κ = 8 * k * R ^ 2`. -/
theorem quartic_close {k κ R : ℝ} (k0 : 0 ≤ k) (hk : 8 * k * R ^ 2 ≤ κ) (κ1 : κ ≤ 1) :
    CloseOn (ball 0 (2 * R)) (pot4 k) (scr4 k) (ContinuousLinearMap.id ℝ ℝ) 0 (1 + 3 / 2 * κ) (κ / 2) := by
  have sq_lt : ∀ y ∈ ball (0 : ℝ) (2 * R), y ^ 2 ≤ 4 * R ^ 2 := fun y hy => by
    have a : ‖y‖ < 2 * R := by simpa using mem_ball_iff_norm.1 hy
    have b := pow_le_pow_left₀ (norm_nonneg y) a.le 2
    rw [nsq] at b
    linarith
  have small : ∀ y ∈ ball (0 : ℝ) (2 * R), k * y ^ 2 ≤ κ / 2 := fun y hy => by
    linarith [mul_le_mul_of_nonneg_left (sq_lt y hy) k0]
  refine ⟨fun y _ => by unfold pot4; positivity, fun y hy => ?_, fun y hy => ?_, fun y hy w hw => ?_⟩
  · rw [ContinuousLinearMap.id_apply, inn, sub_zero, pot4]
    have a := mul_le_mul_of_nonneg_right (small y hy) (sq_nonneg y)
    nlinarith [sq_nonneg y]
  · have e : scr4 k y + (ContinuousLinearMap.id ℝ ℝ) (y - 0) = -(k * y ^ 2) * y := by rw [ContinuousLinearMap.id_apply, scr4]; ring
    rw [e, norm_mul, norm_neg, norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ k * y ^ 2), ContinuousLinearMap.id_apply, sub_zero]
    exact mul_le_mul_of_nonneg_right (small y hy) (norm_nonneg y)
  · have a := small y hy
    have b := small (y + w) hw
    have c : k * (3 * y ^ 2 + 2 * y * (y + w) + (y + w) ^ 2) ≤ 3 * κ := by nlinarith [mul_nonneg k0 (sq_nonneg (y - (y + w)))]
    have d := mul_le_mul_of_nonneg_right c (sq_nonneg w)
    rw [inn, nsq, pot4, pot4, scr4]
    nlinarith

/-- **On the whole space the conditions fail for all constants.** -/
theorem not_close {k M ϑ : ℝ} (k0 : 0 < k) : ¬ CloseOn Set.univ (pot4 k) (scr4 k) (ContinuousLinearMap.id ℝ ℝ) 0 M ϑ := fun C => by
  have a := C.high (√(4 / k)) (Set.mem_univ _)
  have s : √(4 / k) ^ 2 = 4 / k := Real.sq_sqrt (by positivity)
  rw [ContinuousLinearMap.id_apply, inn, sub_zero, pot4, ← sq, show √(4 / k) ^ 4 = (√(4 / k) ^ 2) ^ 2 by ring, s] at a
  have e : k / 4 * (4 / k) ^ 2 = 4 / k := by field_simp
  have p : 0 < 4 / k := by positivity
  rw [e] at a
  linarith

/-- The errors of `NearGaussianExample.lean` satisfy their conditions. -/
theorem err_close {κ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1) (B : Set ℝ) : ErrorsOn B wt (err κ) 0 2 κ κ := by
  have diff : ∀ (x y : ℝ), ∑ i, wt i * ‖err κ i x - err κ i y‖ ^ 2 = κ ^ 2 * (x ^ 2 / (1 + x ^ 2) - y ^ 2 / (1 + y ^ 2)) ^ 2 := fun x y => by
    rw [Fin.sum_univ_two, nsq, nsq]; simp only [wt, err, sg, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  refine ⟨fun i y _ => err_le κ0 κ1 i y, fun x _ y _ => ?_, fun y _ => ?_⟩
  · rw [diff, nsq]; exact mul_le_mul_of_nonneg_left (g_lip x y) (sq_nonneg κ)
  · rw [diff]
    have g := g_bd y
    have : (y ^ 2 / (1 + y ^ 2) - 0 ^ 2 / (1 + 0 ^ 2)) ^ 2 ≤ 1 := by rw [zero_pow two_ne_zero, zero_div, sub_zero]; exact pow_le_one₀ g.1 g.2
    nlinarith [sq_nonneg κ]

/-- **An example for `chain_near_mode`.** The target has the density proportional to `exp (-y ^ 2 / 2 - k * y ^ 4 / 4)`, and the errors depend on the position.
There is a law with a second moment of the position between `0.841 - 2700 * κ` and `1.146 + 2700 * κ`, such that the algorithm that starts from it
has after `n` steps a law with a total variation distance of at most `1.53 * n / R ^ 2` to the start. -/
theorem quartic {k κ R : ℝ} (k0 : 0 ≤ k) (R0 : 0 < R) (hk : 8 * k * R ^ 2 ≤ κ) (κ1 : κ ≤ 1 / 10000) :
    ∃ (ν : Measure ((Fin 2 → Fin 2) × (Fin 2 → Fin 2))) (_ : IsProbabilityMeasure ν) (γ : ℝ), 0 < γ ∧ (∀ b, ν.real {b} = pp (pr wt) b) ∧
      ∃ μ : Measure (ℝ × ℝ), Fin2 0 μ ∧ 0.841 - 2700 * κ ≤ ∫ o, o.1 ^ 2 ∂μ ∧ ∫ o, o.1 ^ 2 ∂μ ≤ 1.146 + 2700 * κ ∧
        ∀ (n : ℕ) (S : Set (ℝ × ℝ)), MeasurableSet S →
          |((Pa ν (scr4 k) (err κ) 0.4 γ ^ n : Kernel (ℝ × ℝ) (ℝ × ℝ)) ∘ₘ μ).real S - μ.real S| ≤ 1.53 * n / R ^ 2 := by
  have κ0 : 0 ≤ κ := le_trans (by positivity) hk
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
  have q2 : Continuous fun y : ℝ => y ^ 2 / (1 + y ^ 2) := Continuous.div (continuous_id.pow 2 : Continuous fun y : ℝ => y ^ 2) dc d0
  have cs : Continuous (scr4 k) := by unfold scr4; fun_prop
  have cξ : ∀ i, Continuous (err κ i) := fun i => by unfold err; fun_prop
  have hl : ∀ x : ℝ, 1 * ‖x‖ ^ 2 ≤ ⟪(ContinuousLinearMap.id ℝ ℝ) x, x⟫ := fun x => by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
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
  obtain ⟨I, hI, s', ξ', μ, -, f2, -, b, tv⟩ := chain_near_mode (J := Fin 2) (ν := ν) (w := wt) (ξ := err κ) (s := scr4 k) (H := ContinuousLinearMap.id ℝ ℝ)
    (m := 0) (h := 0.4) (l := 1) (Λ := 1) (c := 1 / 2) (γ := log 2 / 0.4) (U := pot4 k) (R := R) (M := 1 + 3 / 2 * κ) (ϑ := κ / 2) (n₀ := 2) (ℓ := κ) (ρ := κ)
    (S2 := 4) (z := 0.16) (a := 0.08) (d := 1) (δ := 0.22 * κ) (L := 0.22 * κ) (θ := 0.2 * κ) (Q := 1.859375) (r := r) (F := F) (P := P') (η := η) (Z := 0.16)
    (Υ := 16.39) (M₄ := M₄) wt0 wt1 (mean0 κ) (by simp) hb (fun x y => rfl) one_pos hl
    (fun x => by rw [ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul])
    (by norm_num) γ0 (by norm_num) hc le_rfl cs cξ R0 (by positivity) κ0 κ0 (quartic_close k0 hk κ2) (err_close κ0 κ2 _)
    (by rw [max_eq_left (by linarith)]; norm_num; linarith) (fun e => by rw [cov0, nsq]) (by norm_num) (by norm_num) (by norm_num)
    (fun e => by
      have := loss_low (J := Fin 2) wt0 wt1 (mean0 κ 0) (by simp) 0.4 e
      rw [cov0, exc0, nsq] at this
      rw [nsq]
      norm_num at this ⊢; linarith)
    (.inr ⟨rfl, rfl, rule_ok κ γ0⟩) (by simp) (by norm_num; ring) (by norm_num; ring) (by rw [s4]; ring)
    (by norm_num) (by rw [hr]; norm_num) (by norm_num) (by norm_num) (by rw [hM₄]; norm_num) (by rw [hF, s1]; ring) (by rw [hP, s1]; ring) (by rw [hη, sz]; ring) (by linarith)
  have I1 : ∀ x : ℝ, I x = x := hI
  have e := b 1
  rw [I1] at e
  simp only [inn, sub_zero, one_mul, mul_one] at e
  refine ⟨ν, hν, log 2 / 0.4, γ0, hb, μ, f2, by linarith [e.1], by linarith [e.2], fun n S mS => ?_⟩
  have a := tv (stdOrthonormalBasis ℝ ℝ) n mS
  have tr : ∑ i, ⟪stdOrthonormalBasis ℝ ℝ i, I (stdOrthonormalBasis ℝ ℝ i)⟫ = 1 := by
    simp only [I1, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one]
    simp
  rw [tr, mul_one] at a
  have R2 : 0 < R ^ 2 := by positivity
  have x : 1.08 * (1.146 + 2.3 * 1.146 * η) / R ^ 2 ≤ 1.53 / R ^ 2 := by gcongr; linarith
  calc _ ≤ (n : ℝ) * (1.08 * (1.146 + 2.3 * 1.146 * η) / R ^ 2) := a
    _ ≤ (n : ℝ) * (1.53 / R ^ 2) := mul_le_mul_of_nonneg_left x (Nat.cast_nonneg n)
    _ = _ := by ring

end RTS.NearMode
