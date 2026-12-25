import RTS.LargeData.GaussianRates.NearGaussianExample
import RTS.LargeData.GaussianRates.ConditionsNearMode
import RTS.Models.Posteriors.LossFunctions

/-!
# Convex potentials, and an example for scores that satisfy the conditions only near the mode (paper: `prop:near-gauss`(ii) and (iii))

`star_of_convex`: a convex potential with the minimum zero at `m` satisfies the condition `L(y) ≤ -s(y)·(y - m)` of part (ii). `near_line`: the
chain of `GsrWit.line` and a second chain, whose scores agree with it only for `|y| < R`. Started from a stationary law of the first chain, the
probabilities of the second chain change by at most `1.53 k/R²` in `k` steps.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RvDNear

open ChainStep (mid)
open BatchVar CutSharp DampCov NoiseLimit HalvesRule RateAlgo RateEnergy GsrStep GsrWork GsrRule GsrExist GsrMargin GsrWit

/-- **Convex potentials satisfy the condition of part (ii).** The score is `s = -∇U`, and `U` vanishes at `m`. -/
theorem star_of_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {U : E → ℝ} {s : E → E} {m : E}
    (cv : ConvexOn ℝ Set.univ U) (hs : ∀ y, HasGradientAt U (-s y) y) (h0 : U m = 0) (y : E) : U y ≤ -⟪s y, y - m⟫ := by
  have d : Differentiable ℝ U := fun y => (hs y).hasFDerivAt.differentiableAt
  have a := MdlNetLoss.convex_first cv d y m
  rw [(hs y).hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply, inner_neg_left, h0, ← neg_sub y m, inner_neg_right, neg_neg] at a
  linarith

/-- **An example for part (iii) of `prop:near-gauss`.** The second chain has the scores `s' + ξ'`, which agree with the scores of the first chain for
`|y| < R` and are arbitrary continuous functions elsewhere. -/
theorem near_line {κ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 10000) {R : ℝ} (R0 : 0 < R) {s' : ℝ → ℝ} {ξ' : Fin 2 → ℝ → ℝ} (cs' : Continuous s')
    (cξ' : ∀ i, Continuous (ξ' i)) (m0' : ∀ y, ∑ i, wt i • ξ' i y = 0) (hs : ∀ y, |y| < R → s' y = scr κ y)
    (hξ : ∀ i y, |y| < R → ξ' i y = err κ i y) :
    ∃ (ν : Measure ((Fin 2 → Fin 2) × (Fin 2 → Fin 2))) (_ : IsProbabilityMeasure ν) (γ : ℝ), 0 < γ ∧ (∀ b, ν.real {b} = pp (pr wt) b) ∧
      ∃ μ : Measure (ℝ × ℝ), Fin2 0 μ ∧ Pa ν (scr κ) (err κ) 0.4 γ ∘ₘ μ = μ ∧ ∀ (k : ℕ) (S : Set (ℝ × ℝ)), MeasurableSet S →
        |((Pa ν s' ξ' 0.4 γ ^ k : Kernel (ℝ × ℝ) (ℝ × ℝ)) ∘ₘ μ).real S - μ.real S| ≤ 1.53 * k / R ^ 2 := by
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
  obtain ⟨μ, f2, inv⟩ := exists_alg (ν := ν) wt0 wt1 (mean0 κ) (by simp) one_pos hl (by norm_num) γ0 hc le_rfl P cs cξ (err_le κ0 κ2)
    (by linarith) (score κ0 κ2) (star κ0 κ2)
  refine ⟨ν, hν, log 2 / 0.4, γ0, hb, μ, f2, inv, fun k S mS => ?_⟩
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
  have mb : ∀ u : ℝ, ∫ o, ⟪u, mid 0.4 o - 0⟫ ^ 2 ∂μ ≤ 1.53 * ⟪u, I u⟫ := fun u => by
    refine (b u).2.2.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
    have e : I u = u := hI u
    rw [e]; exact real_inner_self_nonneg
  have a := GsrLocal.local_law (J := Fin 2) (ν := ν) (w := wt) (h := 0.4) (γ := log 2 / 0.4) (m := 0) wt0 wt1 (by simp) m0' (mean0 κ) cs' cs cξ' cξ R0
    (fun y hy => hs y (by rwa [sub_zero, norm_eq_abs] at hy)) (fun i y hy => hξ i y (by rwa [sub_zero, norm_eq_abs] at hy)) f2 inv mb
    (stdOrthonormalBasis ℝ ℝ) k mS
  have tr : ∑ i, ⟪stdOrthonormalBasis ℝ ℝ i, I (stdOrthonormalBasis ℝ ℝ i)⟫ = 1 := by
    have e : ∀ x : ℝ, I x = x := hI
    simp only [e, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one]
    simp
  rw [tr, mul_one] at a
  exact a.trans_eq (by ring)

end RTS.RvDNear
