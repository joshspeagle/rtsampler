import RTS.Optimality.BoundAttained.NormalErrorMoments

/-!
# The mean of the damping (paper: `thm:optimal`)

* `exp_one`, `exp_two`: `exp (-x) - 1` is at most `x`, and `exp (-x) - 1 + x` at most `x²`, for `x ≥ 0`.
* `samp_mean`: the two estimates of the covariance, one from each half of the batch, have together the mean `B Bᵀ / |J|`.
* `dmp_mean`: the damping is a quarter of the sum of the two estimates up to `r² |w|⁴` with `r = (h σ)²`, so its mean is `r / (4 |J|) B Bᵀ` up to `O(r²)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.LamNormMean

open LamDefs LamNormCut LamNormLaw LamNormMom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {J : Type*} [Fintype J]

/-! ### Exponentials -/

theorem exp_one {x : ℝ} (x0 : 0 ≤ x) : |exp (-x) - 1| ≤ x := by
  rw [abs_le]
  exact ⟨by linarith [add_one_le_exp (-x)], by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr x0)]⟩

theorem exp_two {x : ℝ} (x0 : 0 ≤ x) : |exp (-x) - 1 + x| ≤ x ^ 2 := by
  have h1 := add_one_le_exp (-x)
  have h2 : exp (-x) ≤ 1 - x + x ^ 2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have h3 := add_one_le_exp x
    have h4 : 0 ≤ 1 - x + x ^ 2 := by nlinarith [sq_nonneg (x - 1)]
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    have h6 : 0 ≤ x ^ 3 := by positivity
    nlinarith
  rw [abs_le]
  exact ⟨by nlinarith, by linarith⟩

/-! ### The mean of the damping -/

section damping

variable {B : E →L[ℝ] E} {κ r : ℝ}

theorem samp_meas (v : E) : Measurable fun w : J → E => samp B w v :=
  ((samp_cont B).clm_apply continuous_const).measurable

theorem dmp_meas (v : E) : Measurable fun w : ((J → E) × (J → E)) × E => dmp κ r B w.1 v :=
  (((dmp_cont (κ := κ) (r := r) B).clm_apply continuous_const).measurable).comp measurable_fst

theorem sq_dom (x : ℝ) : x ^ 2 ≤ (1 + x ^ 2) ^ 3 := by
  have h : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith [mul_nonneg h h, mul_nonneg (mul_nonneg h h) h]

theorem four_dom (x : ℝ) : x ^ 4 ≤ (1 + x ^ 2) ^ 3 := by
  have h : 0 ≤ x ^ 2 := sq_nonneg x
  nlinarith [mul_nonneg h h, mul_nonneg (mul_nonneg h h) h]

theorem samp_int (hN : 2 ≤ Fintype.card J) (v : E) {f : ((J → E) × (J → E)) × E → J → E} (mf : Measurable f) (hf : ∀ w, ‖f w‖ ≤ ‖w‖) :
    Integrable (fun w => samp B (f w) v) (noise J E) := by
  refine (dom (C := 2 * ‖B‖ ^ 2 * ‖v‖) ((samp_meas v).comp mf) fun w => ?_).1
  have h1 := (samp B (f w)).le_opNorm v
  have h2 := mul_le_mul_of_nonneg_right ((samp_le (B := B) (w := f w) hN).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (hf w) 2).trans (sq_dom ‖w‖)) (by positivity))) (norm_nonneg v)
  exact h1.trans (h2.trans (le_of_eq (by ring)))

/-- **The mean of the two estimates.** -/
theorem samp_mean (hN : 2 ≤ Fintype.card J) (v : E) : ∫ w, (samp B w.1.1 v + samp B w.1.2 v) ∂noise J E =
    (Fintype.card J : ℝ)⁻¹ • B (ContinuousLinearMap.adjoint B v) := by
  have h2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hN
  have i1 : Integrable (fun w : ((J → E) × (J → E)) × E => samp B w.1.1 v) (noise J E) :=
    samp_int hN v (by fun_prop) fun w => (norm_fst_le _).trans (norm_fst_le _)
  have i2 : Integrable (fun w : ((J → E) × (J → E)) × E => samp B w.1.2 v) (noise J E) :=
    samp_int hN v (by fun_prop) fun w => (norm_snd_le _).trans (norm_fst_le _)
  refine ext_inner_right ℝ fun b => ?_
  have k : ∀ f : ((J → E) × (J → E)) × E → E, Integrable f (noise J E) → ⟪∫ w, f w ∂noise J E, b⟫ = ∫ w, ⟪f w, b⟫ ∂noise J E := fun f i => by
    have := (innerSL ℝ b).integral_comp_comm i
    simp only [innerSL_apply_apply] at this
    rw [real_inner_comm, ← this]
    exact integral_congr_ae (.of_forall fun w => real_inner_comm _ _)
  have e1 : ∫ w, ⟪samp B w.1.1 v, b⟫ ∂noise J E = (2 * Fintype.card J : ℝ)⁻¹ * ⟪B (ContinuousLinearMap.adjoint B v), b⟫ := by
    rw [noise, integral_fun_fst (f := fun q : (J → E) × (J → E) => ⟪samp B q.1 v, b⟫),
      integral_fun_fst (f := fun w : J → E => ⟪samp B w v, b⟫), samp_mean_half hN]
    simp
  have e2 : ∫ w, ⟪samp B w.1.2 v, b⟫ ∂noise J E = (2 * Fintype.card J : ℝ)⁻¹ * ⟪B (ContinuousLinearMap.adjoint B v), b⟫ := by
    rw [noise, integral_fun_fst (f := fun q : (J → E) × (J → E) => ⟪samp B q.2 v, b⟫),
      integral_fun_snd (f := fun w : J → E => ⟪samp B w v, b⟫), samp_mean_half hN]
    simp
  rw [integral_add i1 i2, inner_add_left, k _ i1, k _ i2, e1, e2, real_inner_smul_left]
  field_simp
  ring

theorem dmp_int (hN : 2 ≤ Fintype.card J) (κ0 : 0 < κ) (r0 : 0 ≤ r) (v : E) : Integrable (fun w => dmp κ r B w.1 v) (noise J E) := by
  refine (dom (C := (1 + κ) * ‖B‖ ^ 2 * r * ‖v‖) (dmp_meas v) fun w => ?_).1
  have h1 := (dmp κ r B w.1).le_opNorm v
  have h2 := mul_le_mul_of_nonneg_right ((dmp_small (B := B) hN κ0 r0 w.1).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le w) 2).trans (sq_dom ‖w‖)) (by positivity))) (norm_nonneg v)
  exact h1.trans (h2.trans (le_of_eq (by ring)))

/-- **The mean of the damping** is that of a quarter of the two estimates, up to terms of the order `r²`. -/
theorem dmp_mean (hN : 2 ≤ Fintype.card J) (κ0 : 0 < κ) (r0 : 0 ≤ r) (v : E) :
    ‖∫ w, dmp κ r B w.1 v ∂noise J E - (r / (4 * Fintype.card J)) • B (ContinuousLinearMap.adjoint B v)‖ ≤
      (1 / κ + 1) * (8 * ‖B‖ ^ 4) * r ^ 2 * ‖v‖ * Q3 J E := by
  have i1 : Integrable (fun w : ((J → E) × (J → E)) × E => samp B w.1.1 v) (noise J E) :=
    samp_int hN v (by fun_prop) fun w => (norm_fst_le _).trans (norm_fst_le _)
  have i2 : Integrable (fun w : ((J → E) × (J → E)) × E => samp B w.1.2 v) (noise J E) :=
    samp_int hN v (by fun_prop) fun w => (norm_snd_le _).trans (norm_fst_le _)
  have i3 : Integrable (fun w : ((J → E) × (J → E)) × E => (r / 4) • (samp B w.1.1 v + samp B w.1.2 v)) (noise J E) := (i1.add i2).smul _
  have e : ∫ w, dmp κ r B w.1 v ∂noise J E - (r / (4 * Fintype.card J)) • B (ContinuousLinearMap.adjoint B v) =
      ∫ w, (dmp κ r B w.1 v - (r / 4) • (samp B w.1.1 v + samp B w.1.2 v)) ∂noise J E := by
    rw [integral_sub (dmp_int hN κ0 r0 v) i3, integral_smul, samp_mean hN, smul_smul]
    congr 2
    rw [div_mul_eq_div_div, div_eq_mul_inv (r / 4)]
  rw [e]
  refine (dom ((dmp_meas v).sub (((((samp_meas v).comp (measurable_fst.comp measurable_fst))).add
    ((samp_meas v).comp (measurable_snd.comp measurable_fst))).const_smul _)) fun w => ?_).2
  have h1 := (dmp κ r B w.1 - (r / 4) • (samp B w.1.1 + samp B w.1.2)).le_opNorm v
  have h2 := mul_le_mul_of_nonneg_right ((dmp_rest (B := B) hN κ0 r0 w.1).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le w) 4).trans (four_dom ‖w‖)) (by positivity))) (norm_nonneg v)
  exact h1.trans (h2.trans (le_of_eq (by ring)))

end damping

end RTS.LamNormMean
