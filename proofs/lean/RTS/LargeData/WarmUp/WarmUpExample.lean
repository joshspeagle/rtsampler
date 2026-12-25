import RTS.LargeData.WarmUp.WarmUpTheorem
import RTS.Cost.CostLaw.CostUnderStepRule

/-!
# An example for `thm:warm-up`

In the plane let `H = diag(1, 4)`, and let the error of a score be one of `± e₀`, `± e₁` with equal probabilities. With
batches of four draws every eigenvalue that the warm-up computes at `h = 1` is at most `1/2`, and `κ = 4` bounds the spread of
the contributions of a batch to both means at every step (`spread_both`, `spread_ex`). `plane` applies `WarmUp.main` with 1000
batches.
-/

open MeasureTheory ProbabilityTheory Finset Real
open RTS.CutSharp RTS.AlgoTwo RTS.BatchVar RTS.NoiseLimit RTS.WarmBounds RTS.WarmRule RTS.WarmUp
open scoped RealInnerProductSpace

namespace RTS.WarmEx

/-- The plane. -/
abbrev Pl := EuclideanSpace ℝ (Fin 2)

/-- The coordinate vectors. -/
noncomputable def e (i : Fin 2) : Pl := EuclideanSpace.single i 1

/-- The four errors. -/
noncomputable def err : Fin 4 → Pl := ![e 0, -e 0, e 1, -e 1]

/-- The index of the opposite error. -/
def opp : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- The equal probabilities. -/
noncomputable def wt : Fin 4 → ℝ := fun _ => 1 / 4

/-- The precision `diag(1, 4)`. -/
noncomputable def Hd : Pl →L[ℝ] Pl := ContinuousLinearMap.id ℝ Pl + (3 : ℝ) • (innerSL ℝ (e 1)).smulRight (e 1)

theorem e_norm (i : Fin 2) : ‖e i‖ = 1 := by simp [e]

theorem e_orth : ⟪e 1, e 0⟫ = 0 := by rw [e, e, EuclideanSpace.inner_single_left]; simp

theorem err_norm (a : Fin 4) : ‖err a‖ = 1 := by fin_cases a <;> simp [err, e_norm]

theorem err_opp (a : Fin 4) : err (opp a) = -err a := by fin_cases a <;> simp [err, opp]

theorem err_mean : ∑ x, wt x • err x = 0 := by simp [wt, err, Fin.sum_univ_four]

theorem wt_sum : ∑ x, wt x = 1 := by simp [wt]

theorem wt_nonneg (x : Fin 4) : 0 ≤ wt x := by simp [wt]

theorem Hd_apply (x : Pl) : Hd x = x + (3 : ℝ) • ⟪e 1, x⟫ • e 1 := rfl

theorem Hd_sym (x y : Pl) : ⟪Hd x, y⟫ = ⟪x, Hd y⟫ := by
  rw [Hd_apply, Hd_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm (e 1) x]
  ring

theorem Hd_form (x : Pl) : ⟪Hd x, x⟫ = ‖x‖ ^ 2 + 3 * ⟪e 1, x⟫ ^ 2 := by
  rw [Hd_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

theorem Hd_pos (x : Pl) (x0 : x ≠ 0) : 0 < ⟪Hd x, x⟫ := by
  rw [Hd_form]
  have := norm_pos_iff.mpr x0
  positivity

theorem Hd_le (x : Pl) : ⟪Hd x, x⟫ ≤ 4 * ‖x‖ ^ 2 := by
  rw [Hd_form]
  have a := abs_real_inner_le_norm (e 1) x
  rw [e_norm, one_mul] at a
  have := sq_le_sq' (abs_le.mp a).1 (abs_le.mp a).2
  linarith

/-- The estimate from a half with two draws. -/
theorem half_form (β : Fin 2 → Fin 4) (x : Pl) : ⟪Rb err 1 β x, x⟫ = ⟪err (β 0) - err (β 1), x⟫ ^ 2 / 8 := by
  change ⟪(1 / 2 : ℝ) • Zh err 1 β x, x⟫ = _
  rw [real_inner_smul_left, Zh_form]
  simp only [av, Fin.sum_univ_two, Fintype.card_fin, inner_sub_left, inner_add_left, real_inner_smul_left]
  norm_num
  ring

theorem half_le (β : Fin 2 → Fin 4) (x : Pl) : ⟪Rb err 1 β x, x⟫ ≤ 1 / 2 * ‖x‖ ^ 2 := by
  rw [half_form]
  have a := abs_real_inner_le_norm (err (β 0) - err (β 1)) x
  have b : ‖err (β 0) - err (β 1)‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [err_norm, err_norm]; norm_num)
  have c : |⟪err (β 0) - err (β 1), x⟫| ≤ 2 * ‖x‖ := a.trans (by gcongr)
  have := sq_le_sq' (abs_le.mp c).1 (abs_le.mp c).2
  linarith

theorem Rb_symm (β : Fin 2 → Fin 4) (x y : Pl) : ⟪Rb err 1 β x, y⟫ = ⟪x, Rb err 1 β y⟫ :=
  (half_batch (J := Fin 2) (h := 1) wt_nonneg wt_sum err_mean (by simp)).sym β x y

theorem top_le (β : Fin 2 → Fin 4) : HalvesRule.top err β ≤ 1 / 2 :=
  CostRule.lmax_le_of (Rb_symm β) (by norm_num) (half_le β)

theorem both_le (c : (Fin 2 → Fin 4) × (Fin 2 → Fin 4)) : HalvesRule.both err c ≤ 1 / 2 := by
  refine CostRule.lmax_le_of (fun x y => ?_) (by norm_num) fun x => ?_
  · rw [← real_inner_comm x, pool_form, pool_form, Rb_symm, Rb_symm, real_inner_comm x, real_inner_comm x]
  · rw [pool_form]
    have := half_le c.1 x
    have := half_le c.2 x
    linarith

/-- A half with two opposite errors has the eigenvalue `1/2`. -/
theorem top_opp (a : Fin 4) : 1 / 2 ≤ HalvesRule.top err ![a, opp a] := by
  have k := lmax_le (Rb_symm ![a, opp a]) (err a)
  rw [half_form] at k
  have s : err a - err (opp a) = (2 : ℝ) • err a := by rw [err_opp, sub_neg_eq_add, two_smul]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at k
  rw [s, real_inner_smul_left, real_inner_self_eq_norm_sq, err_norm] at k
  norm_num at k ⊢
  exact k

theorem ex_mono (h : ℝ) {x y : ℝ} (le : x ≤ y) : ex h x ≤ ex h y := by
  unfold ex
  exact max_le_max (sub_le_sub_right (mul_le_mul_of_nonneg_left le (sq_nonneg h)) _) le_rfl

/-- One half in four has two opposite errors. -/
theorem mean_ex (h : ℝ) : 1 / 4 * ex h (1 / 2) ≤ ∑ β : Fin 2 → Fin 4, pr wt β * ex h (HalvesRule.top err β) := by
  have inj : Function.Injective fun a : Fin 4 => (![a, opp a] : Fin 2 → Fin 4) := fun a b k => congrFun k 0
  have pw : ∀ β : Fin 2 → Fin 4, pr wt β = 1 / 16 := fun β => by simp [pr, wt]; norm_num
  calc 1 / 4 * ex h (1 / 2) = ∑ _a : Fin 4, 1 / 16 * ex h (1 / 2) := by simp; ring
    _ ≤ ∑ a : Fin 4, 1 / 16 * ex h (HalvesRule.top err ![a, opp a]) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (ex_mono h (top_opp a)) (by norm_num)
    _ = ∑ β ∈ univ.image fun a : Fin 4 => (![a, opp a] : Fin 2 → Fin 4), 1 / 16 * ex h (HalvesRule.top err β) :=
        (sum_image (f := fun β => 1 / 16 * ex h (HalvesRule.top err β)) fun a _ b _ k => inj k).symm
    _ ≤ ∑ β : Fin 2 → Fin 4, 1 / 16 * ex h (HalvesRule.top err β) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun β _ _ => mul_nonneg (by norm_num) (ex_nonneg _ _)
    _ = _ := sum_congr rfl fun β _ => by rw [pw]

theorem spread_ex (h : ℝ) : Spread (pp (pr wt)) (ex2 (HalvesRule.top (J := Fin 2) err) h) 4 := by
  have p0 : ∀ β : Fin 2 → Fin 4, 0 ≤ pr wt β := pr_nonneg wt_nonneg
  have p1 : ∑ β : Fin 2 → Fin 4, pr wt β = 1 := pr_sum wt_sum
  refine spread_bdd (fun c => mul_nonneg (p0 _) (p0 _)) (ex2_nonneg _ h) (M := ex h (1 / 2)) (fun c => ?_) ?_
  · have := ex_mono h (top_le c.1)
    have := ex_mono h (top_le c.2)
    unfold ex2; linarith
  · rw [mean_half p1]
    linarith [mean_ex h]

theorem spread_both : Spread (pp (pr wt)) (HalvesRule.both (J := Fin 2) err) 4 := by
  have p0 : ∀ β : Fin 2 → Fin 4, 0 ≤ pr wt β := pr_nonneg wt_nonneg
  refine spread_bdd (fun c => mul_nonneg (p0 _) (p0 _)) (HalvesRule.both_nonneg wt_nonneg wt_sum err_mean (by simp))
    (M := 1 / 2) both_le ?_
  have a := (half_batch (J := Fin 2) (h := 1) wt_nonneg wt_sum err_mean (by simp)).rule_mean le_rfl (e 0)
  rw [half_cov wt_nonneg wt_sum err_mean (by simp), real_inner_smul_left, Cv_form, e_norm] at a
  have b : ∑ x, wt x * ⟪err x, e 0⟫ ^ 2 = 1 / 2 := by
    simp only [wt, err, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, inner_neg_left, e_orth,
      real_inner_self_eq_norm_sq, e_norm]
    norm_num
  rw [b] at a
  norm_num at a
  change 1 / 2 ≤ 4 * ∑ c, pp (pr wt) c * lmax (pool (fun β : Fin 2 → Fin 4 => Rb err 1 β) c)
  linarith

/-- The equal probabilities as a measure. -/
noncomputable def unif : Measure (Fin 4) := uniformOn Set.univ

instance : IsProbabilityMeasure unif := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

theorem unif_law (i : Fin 4) : unif.real {i} = wt i := by
  rw [unif, Measure.real, uniformOn_univ, Measure.count_singleton]
  simp [wt]

/-- **An example for `thm:warm-up`.** Target `N(m, diag(1, 1/4))`, errors `± e₀`, `± e₁` with equal probabilities, batches of
four draws, 1000 batches in the warm-up and ten steps of power iteration, for every friction. Except with probability `10⁻⁴`
the warm-up picks a positive step of at most `4/3` of the largest step of `thm:step-rule`, and with every step up to it the
second moments of the position converge from every start to a matrix between `0.716` and `1.267` times `H⁻¹`, and those of the
velocity to numbers between `0.716` and `1.767` in every unit direction. Except with probability `0.06` the picked step is at
least `min (0.8 hmax) 0.2`. -/
theorem plane (m : Pl) {γ : ℝ} (hγ : 0 < γ) :
    ∃ hmax, 0 < hmax ∧ (∀ h, 0 < h → (HalvesRule.Rule (Fin 2) wt err γ h ↔ h ≤ hmax)) ∧
      (draws 1000 (batch (Fin 2) unif) Pl).real {ω | ¬ (0 < step err Hd γ ω ∧ step err Hd γ ω ≤ 4 / 3 * hmax ∧
        ∀ h, 0 < h → h ≤ step err Hd γ ω → Keeps m Hd (HalvesRule.run (Fin 2) wt err Hd m h γ) 0.716 1.267 1.767)} ≤ 1e-4 ∧
      (draws 1000 (batch (Fin 2) unif) Pl).real {ω | step err Hd γ ω < min (0.8 * hmax) 0.2} ≤ 0.06 := by
  have tp : 0 < tr wt err := by
    simp only [tr, err_norm, wt]
    norm_num
  obtain ⟨hmax, hp, m0, m1, p0, -, le, eq, a, b⟩ := main (J := Fin 2) (m := m) (γ := γ) wt_nonneg wt_sum err_mean (by simp)
    unif_law Hd_sym Hd_pos hγ tp
  refine ⟨hmax, m0, m1, ?_, ?_⟩
  · have k := a 4 (by norm_num) (eq.imp (fun e => ⟨e, spread_both⟩) fun e => ⟨e, spread_ex hp⟩) 1000 (by norm_num)
    refine le_trans (measureReal_mono fun ω hω => ?_) (k.trans ?_)
    · exact fun ⟨u, _, v, x⟩ => hω ⟨u, v.trans le, x⟩
    · have d : ((Module.finrank ℝ Pl : ℕ) : ℝ) = 2 := by simp
      have s : √(2:ℝ) ≤ 1.5 := by rw [sqrt_le_left (by norm_num)]; norm_num
      have x : exp (-(((1000 : ℕ) : ℝ) / (32 * 4 - 29))) ≤ 5e-5 := by
        calc _ ≤ exp (-10) := exp_le_exp.mpr (by norm_num)
          _ = (exp 1 ^ 10)⁻¹ := by rw [← exp_nat_mul, ← exp_neg]; norm_num
          _ ≤ ((2.7 : ℝ) ^ 10)⁻¹ := by
              have := exp_one_gt_d9
              gcongr; linarith
          _ ≤ _ := by norm_num
      rw [d]
      calc _ ≤ 5e-5 + 3.7e-6 * (1.5 : ℝ) := by gcongr
        _ ≤ _ := by norm_num
  · have k := b 4 spread_both (spread_ex _) 4 (by norm_num) Hd_le 1000 (by norm_num)
    have s : 0.4 / √(4:ℝ) = 0.2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]; norm_num
    rw [s] at k
    exact k.trans (by norm_num)

end RTS.WarmEx
