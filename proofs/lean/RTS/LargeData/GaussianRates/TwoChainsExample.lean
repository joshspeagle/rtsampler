import RTS.LargeData.GaussianRates.ScoresAgreeNearMode
import RTS.LargeData.GaussianRates.NearGaussianExample

/-!
# An example for the comparison of two chains

Supplement to the main theorem of Part B (`GsrRule.near_gauss`), last part of the statement. On the line, the first chain has the target `N(0, 10⁴)`, errors
`±2`, the step `h = 0.4`, `exp(-γh) = 1/2` and batches of four. The scores of the second chain agree with those of the first one for `|y| < R` and are arbitrary
elsewhere. All hypotheses of `GsrFree.leave` hold for every `R > 0`, and the bound is `9.1 · 10⁶ k/R²` for the start at rest in the mode.
-/

open Finset Real MeasureTheory Measure ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GsrFar

open ChainStep (mid)
open BatchVar CutSharp DampCov NoiseLimit HalvesRule RateAlgo RateEnergy GsrStep GsrWork GsrMargin GsrWit GsrFree

theorem ap (x : ℝ) : ((1 / 10000 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x = x / 10000 := by
  change (1 / 10000 : ℝ) * x = x / 10000
  ring

theorem e0 (i : Fin 2) (y : ℝ) : err 0 i y = sg i * 2 := by simp [err]

/-- **An example for part (iv) of `prop:near-gauss`.** -/
theorem far {R : ℝ} (R0 : 0 < R) {s' : ℝ → ℝ} {ξ' : Fin 2 → ℝ → ℝ} (cs' : Continuous s') (cξ' : ∀ i, Continuous (ξ' i))
    (m0' : ∀ y, ∑ i, wt i • ξ' i y = 0) (hs : ∀ y, |y| < R → s' y = -(y / 10000)) (hξ : ∀ i y, |y| < R → ξ' i y = sg i * 2) :
    ∃ (ν : Measure ((Fin 2 → Fin 2) × (Fin 2 → Fin 2))) (_ : IsProbabilityMeasure ν) (γ : ℝ), 0 < γ ∧ (∀ b, ν.real {b} = pp (pr wt) b) ∧
      ∀ (k : ℕ) (S : Set (ℝ × ℝ)), MeasurableSet S →
        |((Pa ν s' ξ' 0.4 γ ^ k : Kernel (ℝ × ℝ) (ℝ × ℝ)) ∘ₘ dirac ((0 : ℝ), (0 : ℝ))).real S -
          ((Pa ν (fun y => -(y / 10000)) (err 0) 0.4 γ ^ k : Kernel (ℝ × ℝ) (ℝ × ℝ)) ∘ₘ dirac ((0 : ℝ), (0 : ℝ))).real S| ≤ 9100000 * k / R ^ 2 := by
  have p0 : ∀ β : Fin 2 → Fin 2, 0 ≤ pr wt β := pr_nonneg wt0
  have p1 : ∑ β : Fin 2 → Fin 2, pr wt β = 1 := pr_sum wt1
  obtain ⟨ν, hν, hb⟩ := law_batch (μ := pp (pr (J := Fin 2) wt)) (fun b => mul_nonneg (p0 _) (p0 _))
    (by simp only [pp, Fintype.sum_prod_type, ← mul_sum, p1, mul_one])
  have γ0 : 0 < log 2 / 0.4 := div_pos (log_pos (by norm_num)) (by norm_num)
  have hc : (1 / 2 : ℝ) = exp (-(log 2 / 0.4) * 0.4) := by
    rw [neg_mul, div_mul_cancel₀ _ (by norm_num), exp_neg, exp_log two_pos, one_div]
  refine ⟨ν, hν, log 2 / 0.4, γ0, hb, fun k S mS => ?_⟩
  refine (leave (J := Fin 2) (ν := ν) (w := wt) (ξ := err 0) (ξ' := ξ') (s := fun y => -(y / 10000)) (s' := s')
    (H := (1 / 10000 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (m := 0) (h := 0.4) (l := 1 / 10000) (Λ := 1 / 10000) (c := 1 / 2) (γ := log 2 / 0.4)
    (U := fun y => y ^ 2 / 20000) (M := 1 / 10000) (n₀ := 2) (ℓ := 0) (ρ := 0) (ε := 0) (S2 := 4) (a := 0.08) (R := R) (δ := 0) (L := 0) (Z := 0.16)
    (κ := 182000) (μ := dirac ((0 : ℝ), (0 : ℝ))) (W₀ := 0) (S := S) wt0 wt1 (mean0 0) m0' (by simp) hb
    (fun x y => by rw [ap, ap, inn, inn]; ring) (by norm_num) (fun x => by rw [ap, inn, nsq]; exact le_of_eq (by ring))
    (fun x => by rw [ap, inn, nsq]; exact le_of_eq (by ring)) (by norm_num) γ0 (by norm_num) hc le_rfl (by fun_prop) (fun y v => ?_)
    (fun y => by positivity) (fun y => ?_) (by norm_num) (by norm_num) (fun y => ?_) (by fun_prop) (fun i => ?_) (by norm_num)
    (err_le le_rfl zero_le_one) le_rfl (fun x y => by simp [e0]) le_rfl (fun y => by simp [e0]) le_rfl (fun y => ?_)
    (fun e => by rw [cov0, nsq]) (by norm_num) (by norm_num) (fun e => ?_) cs' cξ' R0 (fun y hy => ?_) (fun i y hy => ?_)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [mul_zero]; exact zero_le_one) (by norm_num)
    (by rw [Module.finrank_self]; norm_num) le_rfl ?_ k mS).trans (le_of_eq ?_)
  · change (y + v) ^ 2 / 20000 ≤ y ^ 2 / 20000 - ⟪-(y / 10000), v⟫ + 1 / 10000 / 2 * ‖v‖ ^ 2
    rw [inn, nsq]; exact le_of_eq (by ring)
  · change y ^ 2 / 20000 ≤ ⟪((1 / 10000 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (y - 0), y - 0⟫
    rw [ap, inn, sub_zero]; nlinarith [sq_nonneg y]
  · change y ^ 2 / 20000 ≤ -⟪-(y / 10000), y - 0⟫
    rw [inn, sub_zero]; nlinarith [sq_nonneg y]
  · have : err 0 i = fun _ => sg i * 2 := funext fun y => e0 i y
    rw [this]; exact continuous_const
  · change ‖-(y / 10000) + ((1 / 10000 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (y - 0)‖ ≤ _
    rw [ap, sub_zero, neg_add_cancel, norm_zero, zero_mul]
  · have := loss_low (J := Fin 2) wt0 wt1 (mean0 0 0) (by simp) 0.4 e
    rw [cov0, exc0, nsq, Fintype.card_fin] at this
    rw [nsq]
    refine le_trans (le_of_eq ?_) this
    push_cast; ring
  · rw [sub_zero] at hy; exact (hs y hy).symm
  · rw [sub_zero] at hy; rw [e0, hξ i y hy]
  · rw [lintegral_dirac]; simp [mid]
  · have := R0.ne'
    first | (field_simp; ring) | field_simp | (field_simp; norm_num)

end RTS.GsrFar
