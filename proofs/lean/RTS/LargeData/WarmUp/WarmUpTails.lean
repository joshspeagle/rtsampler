import Mathlib

/-!
# Averages of independent nonnegative variables (paper: `thm:warm-up`)

`lower_tail`: if every variable has the mean `μ` and a second moment of at most `κ μ²`, the average of `R` of them is below
`(1 - t) μ` with probability at most `exp (-R t² / (2 (κ - 1 + t / 3)))`. This is Bernstein's inequality for the variables
`μ - X ≤ μ`. No upper tail enters. `upper_tail` is Chebyshev's inequality for the average.
-/

open MeasureTheory ProbabilityTheory Real Finset

namespace RTS.WarmTail

/-- `e^x ≤ 1 + x + x² / 2` for `x ≤ 0`. -/
theorem exp_neg_quad {x : ℝ} (x0 : x ≤ 0) : exp x ≤ 1 + x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun y => 1 - y + y ^ 2 / 2 - exp (-y)
  have hd : ∀ y, HasDerivAt f (y - 1 + exp (-y)) y := fun y => by
    have h1 := ((hasDerivAt_id y).const_sub 1).add (((hasDerivAt_id y).pow 2).div_const 2)
    have h2 := (hasDerivAt_neg y).exp
    refine (h1.sub h2).congr_deriv ?_
    simp; ring
  have mono : Monotone f := monotone_of_deriv_nonneg (fun y => (hd y).differentiableAt) fun y => by
    rw [(hd y).deriv]; have := add_one_le_exp (-y); linarith
  have := mono (neg_nonneg.mpr x0)
  simp only [f, neg_neg, neg_zero, exp_zero] at this
  linarith [neg_sq x]

/-- `e^x ≤ 1 + x + x² / (2 (1 - x / 3))` for `0 ≤ x < 3`. -/
theorem exp_pos_quad {x : ℝ} (x0 : 0 ≤ x) (x3 : x < 3) : exp x ≤ 1 + x + x ^ 2 / (2 * (1 - x / 3)) := by
  let f1 : ℝ → ℝ := fun y => 2 * y + 2 / 3 * (exp y - 1 - y) - (2 - 2 * y / 3) * (exp y - 1)
  let f : ℝ → ℝ := fun y => y ^ 2 - (2 - 2 * y / 3) * (exp y - 1 - y)
  have h1 : ∀ y, HasDerivAt f1 (2 / 3 * (1 + (y - 1) * exp y)) y := fun y => by
    have a := (hasDerivAt_id y).const_mul 2
    have b := (((hasDerivAt_exp y).sub_const 1).sub (hasDerivAt_id y)).const_mul (2 / 3)
    have c := ((((hasDerivAt_id y).const_mul 2).div_const 3).const_sub 2).mul ((hasDerivAt_exp y).sub_const 1)
    refine ((a.add b).sub c).congr_deriv ?_
    simp; ring
  have h0 : ∀ y, HasDerivAt f (f1 y) y := fun y => by
    have a := (hasDerivAt_id y).pow 2
    have b := ((hasDerivAt_exp y).sub_const 1).sub (hasDerivAt_id y)
    have c := ((((hasDerivAt_id y).const_mul 2).div_const 3).const_sub 2).mul b
    refine (a.sub c).congr_deriv ?_
    simp [f1]; ring
  have m1 : Monotone f1 := monotone_of_deriv_nonneg (fun y => (h1 y).differentiableAt) fun y => by
    rw [(h1 y).deriv]
    have a := add_one_le_exp (-y)
    have b : exp (-y) * exp y = 1 := by rw [← exp_add]; simp
    have c := mul_le_mul_of_nonneg_right a (exp_pos y).le
    rw [b] at c
    nlinarith
  have m0 : MonotoneOn f (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (h0 y).continuousAt.continuousWithinAt) (fun y _ => (h0 y).differentiableAt.differentiableWithinAt)
    fun y hy => by
      rw [interior_Ici] at hy
      rw [(h0 y).deriv]
      have := m1 (Set.mem_Ioi.mp hy).le
      simp only [f1, exp_zero] at this
      simp only [f1]; linarith
  have k := m0 Set.self_mem_Ici x0 x0
  simp only [f, exp_zero] at k
  have d : 0 < 2 * (1 - x / 3) := by linarith
  have e : exp x - 1 - x ≤ x ^ 2 / (2 * (1 - x / 3)) := by
    rw [le_div_iff₀ d]; linarith
  linarith

/-- The quadratic bound on `(-∞, a]`. -/
theorem exp_quad {x a : ℝ} (hx : x ≤ a) (a0 : 0 ≤ a) (a3 : a < 3) : exp x ≤ 1 + x + x ^ 2 / (2 * (1 - a / 3)) := by
  have d : 0 < 2 * (1 - a / 3) := by linarith
  rcases le_total x 0 with h | h
  · refine (exp_neg_quad h).trans ?_
    gcongr
    linarith
  · refine (exp_pos_quad h (hx.trans_lt a3)).trans ?_
    gcongr

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The exponential moment of the shortfall of a nonnegative variable. -/
theorem mgf_short {X : Ω → ℝ} (nn : ∀ ω, 0 ≤ X ω) (hX : MemLp X 2 P) {μ κ s : ℝ} (mean : ∫ ω, X ω ∂P = μ)
    (sec : ∫ ω, X ω ^ 2 ∂P ≤ κ * μ ^ 2) (s0 : 0 ≤ s) (s3 : s * μ < 3) :
    Integrable (fun ω => exp (s * (μ - X ω))) P ∧
      ∫ ω, exp (s * (μ - X ω)) ∂P ≤ exp (s ^ 2 * ((κ - 1) * μ ^ 2) / (2 * (1 - s * μ / 3))) := by
  have μ0 : 0 ≤ μ := by rw [← mean]; exact integral_nonneg nn
  have i1 : Integrable X P := hX.integrable (by norm_num)
  have i2 : Integrable (fun ω => X ω ^ 2) P := hX.integrable_sq
  have d : 0 < 2 * (1 - s * μ / 3) := by linarith
  have pt : ∀ ω, exp (s * (μ - X ω)) ≤ 1 + s * (μ - X ω) + (s * (μ - X ω)) ^ 2 / (2 * (1 - s * μ / 3)) := fun ω =>
    exp_quad (by nlinarith [mul_nonneg s0 (nn ω)]) (mul_nonneg s0 μ0) s3
  have ir : Integrable (fun ω => 1 + s * (μ - X ω) + (s * (μ - X ω)) ^ 2 / (2 * (1 - s * μ / 3))) P := by
    have : (fun ω => 1 + s * (μ - X ω) + (s * (μ - X ω)) ^ 2 / (2 * (1 - s * μ / 3))) = fun ω =>
        (1 + s * μ + s ^ 2 * μ ^ 2 / (2 * (1 - s * μ / 3))) + ((-s - 2 * s ^ 2 * μ / (2 * (1 - s * μ / 3))) * X ω +
          s ^ 2 / (2 * (1 - s * μ / 3)) * X ω ^ 2) := by funext ω; ring
    rw [this]
    exact (integrable_const _).add ((i1.const_mul _).add (i2.const_mul _))
  have il : Integrable (fun ω => exp (s * (μ - X ω))) P := by
    have me := ((aestronglyMeasurable_const (b := μ)).sub hX.aestronglyMeasurable).const_mul s
    refine ir.mono' me.aemeasurable.exp.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [norm_of_nonneg (exp_pos _).le]
    exact pt ω
  refine ⟨il, (integral_mono il ir pt).trans ?_⟩
  have e : ∫ ω, (1 + s * (μ - X ω) + (s * (μ - X ω)) ^ 2 / (2 * (1 - s * μ / 3))) ∂P =
      1 + s ^ 2 * (∫ ω, X ω ^ 2 ∂P - μ ^ 2) / (2 * (1 - s * μ / 3)) := by
    have : (fun ω => 1 + s * (μ - X ω) + (s * (μ - X ω)) ^ 2 / (2 * (1 - s * μ / 3))) = fun ω =>
        (1 + s * μ + s ^ 2 * μ ^ 2 / (2 * (1 - s * μ / 3))) + ((-s - 2 * s ^ 2 * μ / (2 * (1 - s * μ / 3))) * X ω +
          s ^ 2 / (2 * (1 - s * μ / 3)) * X ω ^ 2) := by funext ω; ring
    have lin : ∀ A B C : ℝ, ∫ ω, (C + (A * X ω + B * X ω ^ 2)) ∂P = C + (A * μ + B * ∫ ω, X ω ^ 2 ∂P) := fun A B C => by
      have j : Integrable (fun ω => A * X ω + B * X ω ^ 2) P := (i1.const_mul A).add (i2.const_mul B)
      rw [integral_add (integrable_const C) j, integral_add (i1.const_mul A) (i2.const_mul B), integral_const_mul,
        integral_const_mul, mean]
      simp
    rw [this, lin]
    ring
  rw [e]
  refine le_trans ?_ (add_one_le_exp _)
  rw [add_comm]
  gcongr
  linarith

/-- **The lower tail of an average.** -/
theorem lower_tail {R : ℕ} {X : Fin R → Ω → ℝ} (ind : iIndepFun X P) (meas : ∀ r, Measurable (X r)) (nn : ∀ r ω, 0 ≤ X r ω)
    (hX : ∀ r, MemLp (X r) 2 P) {μ κ t : ℝ} (μ0 : 0 < μ) (κ1 : 1 < κ) (t0 : 0 < t) (mean : ∀ r, ∫ ω, X r ω ∂P = μ)
    (sec : ∀ r, ∫ ω, X r ω ^ 2 ∂P ≤ κ * μ ^ 2) :
    P.real {ω | ∑ r, X r ω ≤ R * ((1 - t) * μ)} ≤ exp (-(R * t ^ 2 / (2 * (κ - 1 + t / 3)))) := by
  obtain ⟨v, hv⟩ : ∃ v, v = κ - 1 + t / 3 := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; linarith
  obtain ⟨s, hs⟩ : ∃ s, s = t / (v * μ) := ⟨_, rfl⟩
  have s0 : 0 < s := by rw [hs]; positivity
  have sμ : s * μ = t / v := by rw [hs]; field_simp
  have s3 : s * μ < 3 := by rw [sμ, div_lt_iff₀ v0, hv]; linarith
  let Y : Fin R → Ω → ℝ := fun r ω => μ - X r ω
  have iY : iIndepFun Y P := ind.comp (fun _ x => μ - x) fun _ => measurable_const.sub measurable_id
  have mY : ∀ r, Measurable (Y r) := fun r => (meas r).const_sub μ
  have b := fun r => mgf_short (nn r) (hX r) (mean r) (sec r) s0.le s3
  have int : Integrable (fun ω => exp (s * (∑ r, Y r) ω)) P := by
    have := iY.integrable_exp_mul_sum (t := s) mY (s := univ) fun r _ => (b r).1
    exact this
  have c := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ r, Y r) (R * (t * μ)) s0.le int
  have set : {ω | ∑ r, X r ω ≤ R * ((1 - t) * μ)} = {ω | R * (t * μ) ≤ (∑ r, Y r) ω} := by
    ext ω
    simp only [Set.mem_setOf_eq, Finset.sum_apply, Y, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [set]
  refine c.trans ?_
  rw [iY.mgf_sum mY]
  have d : ∏ r : Fin R, mgf (Y r) P s ≤ ∏ _r : Fin R, exp (s ^ 2 * ((κ - 1) * μ ^ 2) / (2 * (1 - s * μ / 3))) :=
    prod_le_prod₀ (fun r _ => mgf_nonneg) fun r _ => (b r).2
  refine (mul_le_mul_of_nonneg_left d (exp_pos _).le).trans (le_of_eq ?_)
  rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul, ← exp_add]
  congr 1
  have k1 : 0 < κ - 1 := by linarith
  have e1 : 1 - s * μ / 3 = (κ - 1) / v := by rw [sμ]; field_simp; rw [hv]; ring
  have e2 : s ^ 2 * ((κ - 1) * μ ^ 2) = (κ - 1) * (t / v) ^ 2 := by rw [← sμ]; ring
  rw [e1, e2, ← hv, hs]
  field_simp
  ring

/-- **The upper tail of an average**, from its variance. -/
theorem upper_tail {R : ℕ} (hR : 0 < R) {X : Fin R → Ω → ℝ} (ind : iIndepFun X P) (hX : ∀ r, MemLp (X r) 2 P) {μ V c : ℝ}
    (hc : μ < c) (mean : ∀ r, ∫ ω, X r ω ∂P = μ) (var : ∀ r, ∫ ω, X r ω ^ 2 ∂P - μ ^ 2 ≤ V) :
    P.real {ω | R * c < ∑ r, X r ω} ≤ V / (R * (c - μ) ^ 2) := by
  have R0 : (0:ℝ) < R := by exact_mod_cast hR
  have d0 : 0 < R * (c - μ) := mul_pos R0 (by linarith)
  have L : MemLp (∑ r, X r) 2 P := memLp_finsetSum' _ fun r _ => hX r
  have m : ∫ ω, (∑ r, X r) ω ∂P = R * μ := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun r _ => (hX r).integrable (by norm_num)]
    simp [mean]
  have v : variance (∑ r, X r) P ≤ R * V := by
    rw [IndepFun.variance_sum (fun r _ => hX r) fun r _ r' _ h => ind.indepFun h]
    refine (sum_le_card_nsmul univ _ V fun r _ => ?_).trans (by simp)
    rw [variance_eq_sub (hX r), mean]
    exact var r
  have V0 : 0 ≤ V := by
    have := (variance_nonneg (∑ r, X r) P).trans v
    exact nonneg_of_mul_nonneg_right this R0
  have k := meas_ge_le_variance_div_sq L d0
  have sub : {ω | R * c < ∑ r, X r ω} ⊆ {ω | R * (c - μ) ≤ |(∑ r, X r) ω - ∫ ω, (∑ r, X r) ω ∂P|} := fun ω hω => by
    simp only [Set.mem_setOf_eq] at hω ⊢
    rw [m, Finset.sum_apply]
    refine le_trans ?_ (le_abs_self _)
    linarith
  have q := (measure_mono sub).trans k
  have r := ENNReal.toReal_mono ENNReal.ofReal_ne_top q
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at r
  refine r.trans ?_
  calc _ ≤ R * V / (R * (c - μ)) ^ 2 := by gcongr
    _ = _ := by field_simp

end RTS.WarmTail
