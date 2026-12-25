import RTS.Directional.OtherKicks.SymmetricFunctions

/-!
# The errors of a batch (paper on the thermostat: `eq:one-estimate`, `sec:relation`)

The errors `ε j` of the `B` data of a batch are independent and have a common law `ν` on a Euclidean space, with mean zero and finite third
moments (`ErrorLaw`). The finite set `J` numbers the data, so `B = |J|`. No other condition on `ν` is needed.

* `mean ε`, `Zhat h ε`: the mean `n` of the errors and the single estimate `Ẑ = h² / (B (B - 1)) ∑_j (ε_j - n)(ε_j - n)ᵀ`.
* `triple`: the mean of `(ε_i · ε_j) ε_l` is zero unless `i = j = l`.
* `Zhat_mean`: **`E[Ẑ n] = (h² / B²) k` with `k = E[ε |ε|²]`**, exactly.
-/

open MeasureTheory Measure Finset
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace RTS.OtherKicks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {J : Type*} [Fintype J]

/-! ### The mean and the single estimate -/

/-- The mean `n` of the errors of a batch. The noise of the kick is `h n`. -/
noncomputable def mean (ε : J → E) : E := (Fintype.card J : ℝ)⁻¹ • ∑ j, ε j

/-- **The single estimate** `Ẑ = h² / (B (B - 1)) ∑_j (ε_j - n)(ε_j - n)ᵀ`. -/
noncomputable def Zhat (h : ℝ) (ε : J → E) : E →L[ℝ] E :=
  (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) • ∑ j, (innerSL ℝ (ε j - mean ε)).smulRight (ε j - mean ε)

theorem Zhat_apply (h : ℝ) (ε : J → E) (x : E) : Zhat h ε x =
    (h ^ 2 / (Fintype.card J * (Fintype.card J - 1))) • ∑ j, ⟪ε j - mean ε, x⟫ • (ε j - mean ε) := by
  simp only [Zhat, smul_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

theorem Zhat_scale (h : ℝ) (ε : J → E) : Zhat h ε = h ^ 2 • Zhat 1 ε := by
  rw [Zhat, Zhat, smul_smul]; congr 1; ring

theorem Zhat_psd (h : ℝ) (ε : J → E) : Psd (Zhat h ε) := by
  have c : 0 ≤ h ^ 2 / ((Fintype.card J : ℝ) * (Fintype.card J - 1)) := by
    rcases Nat.eq_zero_or_pos (Fintype.card J) with z | z
    · simp [z]
    · have : (1 : ℝ) ≤ Fintype.card J := by exact_mod_cast z
      exact div_nonneg (sq_nonneg h) (mul_nonneg (by linarith) (by linarith))
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · rw [Zhat_apply, Zhat_apply, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (ε j - mean ε) x]; ring
  · rw [Zhat_apply, real_inner_smul_left, sum_inner]
    refine mul_nonneg c (sum_nonneg fun j _ => ?_)
    rw [real_inner_smul_left]; exact mul_self_nonneg _

theorem mean_continuous : Continuous (mean : (J → E) → E) := by unfold mean; fun_prop

/-- The product of the estimate and the mean in terms of products of three errors. -/
theorem Zhat_mean_eq (hB : 2 ≤ Fintype.card J) (h : ℝ) (ε : J → E) : Zhat h ε (mean ε) =
    (h ^ 2 / (Fintype.card J ^ 2 * (Fintype.card J - 1))) • (∑ i, ∑ j, ⟪ε i, ε j⟫ • ε i -
      (Fintype.card J : ℝ)⁻¹ • ∑ i, ∑ j, ∑ l, ⟪ε i, ε j⟫ • ε l) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card J := ⟨_, rfl⟩
  have N2 : (2 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hB
  have n0 : N ≠ 0 := by linarith
  have n1 : N - 1 ≠ 0 := by linarith
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ j, ε j := ⟨_, rfl⟩
  have hm : mean ε = N⁻¹ • S := by rw [mean, hN, hS]
  have e1 : ∑ i, ∑ j, ⟪ε i, ε j⟫ • ε i = ∑ i, ⟪ε i, S⟫ • ε i := sum_congr rfl fun i _ => by rw [hS, inner_sum, sum_smul]
  have e2 : ∑ i, ∑ j, ∑ l, ⟪ε i, ε j⟫ • ε l = ⟪S, S⟫ • S := by
    simp only [← smul_sum, ← hS, ← sum_smul, ← inner_sum, ← sum_inner]
  have e3 : ∑ j, ⟪ε j - N⁻¹ • S, N⁻¹ • S⟫ • (ε j - N⁻¹ • S) =
      N⁻¹ • ∑ j, ⟪ε j, S⟫ • ε j - (N⁻¹ * N⁻¹ * ⟪S, S⟫) • S := by
    have a : ∀ j, ⟪ε j - N⁻¹ • S, N⁻¹ • S⟫ • (ε j - N⁻¹ • S) = N⁻¹ • (⟪ε j, S⟫ • ε j) - (N⁻¹ * N⁻¹ * ⟪S, S⟫) • ε j -
        (N⁻¹ * N⁻¹ * ⟪ε j, S⟫) • S + (N⁻¹ * N⁻¹ * N⁻¹ * ⟪S, S⟫) • S := fun j => by
      simp only [inner_sub_left, real_inner_smul_left, real_inner_smul_right]; module
    simp only [a, sum_add_distrib, sum_sub_distrib, ← smul_sum, ← sum_smul, ← mul_sum, ← sum_inner, ← hS, sum_const, card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, ← hN]
    match_scalars <;> field_simp <;> ring
  rw [Zhat_apply, hm, ← hN, e3, e1, e2, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 2 <;> field_simp

/-! ### The law of a batch -/

section law

variable [MeasurableSpace E]

/-- **The law `ν` of one error**: mean zero and finite third moments. -/
structure ErrorLaw (ν : Measure E) : Prop where
  prob : IsProbabilityMeasure ν
  third : Integrable (fun e => ‖e‖ ^ 3) ν
  mean : ∫ e, e ∂ν = 0

/-- **The third moment** `k = E[ε |ε|²]`, which is zero for symmetric laws. -/
noncomputable def skew (ν : Measure E) : E := ∫ e, ‖e‖ ^ 2 • e ∂ν

variable (J) in
/-- The law of the errors of a batch: independent errors with the law `ν`. -/
noncomputable def batch (ν : Measure E) : Measure (J → E) := Measure.pi fun _ => ν

variable {ν : Measure E}

instance [IsProbabilityMeasure ν] : IsProbabilityMeasure (batch J ν) := by unfold batch; infer_instance

theorem batch_integrable [IsProbabilityMeasure ν] {V : Type*} [NormedAddCommGroup V] {f : E → V} (hf : Integrable f ν) (i : J) :
    Integrable (fun ε : J → E => f (ε i)) (batch J ν) := integrable_comp_eval (μ := fun _ : J => ν) (i := i) hf

theorem batch_integral [IsProbabilityMeasure ν] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V}
    (hf : AEStronglyMeasurable f ν) (i : J) : ∫ ε : J → E, f (ε i) ∂batch J ν = ∫ x, f x ∂ν :=
  integral_comp_eval (μ := fun _ : J => ν) (i := i) hf

/-- Drawing one error again does not change the law of a batch. -/
theorem batch_update [DecidableEq J] [IsProbabilityMeasure ν] (i : J) :
    MeasurePreserving (fun q : (J → E) × E => Function.update q.1 i q.2) ((batch J ν).prod ν) (batch J ν) := by
  have mU : Measurable fun q : (J → E) × E => Function.update q.1 i q.2 := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using measurable_snd
    · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨mU, (Measure.pi_eq fun s hs => ?_).symm⟩
  have e : (fun q : (J → E) × E => Function.update q.1 i q.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ (s i) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [Measure.map_apply mU (MeasurableSet.univ_pi hs), e, Measure.prod_prod, batch, Measure.pi_pi,
    ← mul_prod_erase univ (fun j => ν (s j)) (mem_univ i), ← mul_prod_erase univ (fun j => ν (Function.update s i Set.univ j)) (mem_univ i),
    Function.update_self, measure_univ, one_mul, mul_comm]
  congr 1
  exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

/-- A function of the batch has mean zero if its mean over one of the errors is zero. -/
theorem integral_zero [DecidableEq J] [IsProbabilityMeasure ν] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (i : J)
    {F : (J → E) → V} (hF : Integrable F (batch J ν)) (h0 : ∀ ε, ∫ x, F (Function.update ε i x) ∂ν = 0) : ∫ ε, F ε ∂batch J ν = 0 := by
  have U := batch_update (ν := ν) i
  have I : Integrable (fun q : (J → E) × E => F (Function.update q.1 i q.2)) ((batch J ν).prod ν) :=
    (U.integrable_comp hF.aestronglyMeasurable).mpr hF
  have e : ∫ ε, F ε ∂batch J ν = ∫ q, F (Function.update q.1 i q.2) ∂(batch J ν).prod ν := by
    conv_lhs => rw [← U.map_eq]
    exact integral_map U.aemeasurable (by rw [U.map_eq]; exact hF.aestronglyMeasurable)
  rw [e, integral_prod _ I]
  simp [h0]

variable [FiniteDimensional ℝ E] [BorelSpace E]

theorem ErrorLaw.integrable (hν : ErrorLaw ν) : Integrable (fun e : E => e) ν := by
  have := hν.prob
  refine ((integrable_const (1 : ℝ)).add hν.third).mono' (by fun_prop) (.of_forall fun e => ?_)
  have := norm_nonneg e
  change ‖e‖ ≤ 1 + ‖e‖ ^ 3
  nlinarith [sq_nonneg (‖e‖ - 1), sq_nonneg (‖e‖ + 1), mul_nonneg this (sq_nonneg (‖e‖ - 1))]

/-- **Products of three errors.** The mean of `(ε_i · ε_j) ε_l` is `k` if the three errors are the same and zero otherwise. -/
theorem triple [DecidableEq J] (hν : ErrorLaw ν) (i j l : J) : Integrable (fun ε : J → E => ⟪ε i, ε j⟫ • ε l) (batch J ν) ∧
    ∫ ε, ⟪ε i, ε j⟫ • ε l ∂batch J ν = if i = j ∧ j = l then skew ν else 0 := by
  have := hν.prob
  have t : ∀ i, Integrable (fun ε : J → E => ‖ε i‖ ^ 3) (batch J ν) := fun i => batch_integrable (f := fun e : E => ‖e‖ ^ 3) hν.third i
  have I : Integrable (fun ε : J → E => ⟪ε i, ε j⟫ • ε l) (batch J ν) := by
    refine (((t i).add (t j)).add (t l)).mono' (by fun_prop) (.of_forall fun ε => ?_)
    change ‖⟪ε i, ε j⟫ • ε l‖ ≤ ‖ε i‖ ^ 3 + ‖ε j‖ ^ 3 + ‖ε l‖ ^ 3
    rw [norm_smul]
    have a := norm_nonneg (ε i)
    have b := norm_nonneg (ε j)
    have c := norm_nonneg (ε l)
    have s : 0 ≤ ‖ε i‖ + ‖ε j‖ + ‖ε l‖ := by positivity
    have p : 0 ≤ ‖ε i‖ * ‖ε j‖ * ‖ε l‖ := by positivity
    calc _ ≤ ‖ε i‖ * ‖ε j‖ * ‖ε l‖ := mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) c
      _ ≤ _ := by
        nlinarith [mul_nonneg s (sq_nonneg (‖ε i‖ - ‖ε j‖)), mul_nonneg s (sq_nonneg (‖ε j‖ - ‖ε l‖)),
          mul_nonneg s (sq_nonneg (‖ε l‖ - ‖ε i‖))]
  refine ⟨I, ?_⟩
  have z : ∀ u : E, ∫ x, ⟪x, u⟫ ∂ν = 0 := fun u => by
    simp only [real_inner_comm u]; rw [integral_inner hν.integrable, hν.mean, inner_zero_right]
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e
    rw [batch_integral (f := fun x : E => ⟪x, x⟫ • x) (by fun_prop) i, skew]
    simp only [real_inner_self_eq_norm_sq]
  · by_cases ij : i = j
    · subst ij
      have il : i ≠ l := fun h => e ⟨rfl, h⟩
      refine integral_zero l I fun ε => ?_
      simp only [Function.update_self, Function.update_of_ne il]
      rw [integral_smul, hν.mean, smul_zero]
    · by_cases il : i = l
      · subst il
        refine integral_zero j I fun ε => ?_
        simp only [Function.update_self, Function.update_of_ne ij, real_inner_comm _ (ε i)]
        rw [integral_smul_const, z, zero_smul]
      · refine integral_zero i I fun ε => ?_
        simp only [Function.update_self, Function.update_of_ne (Ne.symm ij), Function.update_of_ne (Ne.symm il)]
        rw [integral_smul_const, z, zero_smul]

/-- The noise of the kick has mean zero. -/
theorem mean_integral (hν : ErrorLaw ν) : Integrable (mean : (J → E) → E) (batch J ν) ∧ ∫ ε, mean ε ∂batch J ν = 0 := by
  have := hν.prob
  have i : ∀ j, Integrable (fun ε : J → E => ε j) (batch J ν) := fun j => batch_integrable (f := fun e : E => e) hν.integrable j
  refine ⟨(integrable_finsetSum _ fun j _ => i j).smul (Fintype.card J : ℝ)⁻¹, ?_⟩
  simp only [mean]
  rw [integral_smul, integral_finsetSum _ fun j _ => i j]
  have z : ∀ j : J, ∫ ε : J → E, ε j ∂batch J ν = 0 := fun j => by
    rw [batch_integral (f := fun x : E => x) (by fun_prop) j, hν.mean]
  simp [z]

/-- **The estimate and the noise of the same batch are correlated for skewed errors**: `E[Ẑ n] = (h² / B²) k` with `k = E[ε |ε|²]`. -/
theorem Zhat_mean (hν : ErrorLaw ν) (hB : 2 ≤ Fintype.card J) (h : ℝ) :
    Integrable (fun ε : J → E => Zhat h ε (mean ε)) (batch J ν) ∧
      ∫ ε, Zhat h ε (mean ε) ∂batch J ν = (h ^ 2 / Fintype.card J ^ 2) • skew ν := by
  classical
  have N2 : (2 : ℝ) ≤ Fintype.card J := by exact_mod_cast hB
  have n0 : (Fintype.card J : ℝ) ≠ 0 := by linarith
  have n1 : (Fintype.card J : ℝ) - 1 ≠ 0 := by linarith
  have i1 : Integrable (fun ε : J → E => ∑ i, ∑ j, ⟪ε i, ε j⟫ • ε i) (batch J ν) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (triple hν i j i).1
  have i2 : Integrable (fun ε : J → E => ∑ i, ∑ j, ∑ l, ⟪ε i, ε j⟫ • ε l) (batch J ν) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (triple hν i j l).1
  have i3 : Integrable (fun ε : J → E => (Fintype.card J : ℝ)⁻¹ • ∑ i, ∑ j, ∑ l, ⟪ε i, ε j⟫ • ε l) (batch J ν) := i2.smul _
  simp only [Zhat_mean_eq hB]
  refine ⟨(i1.sub i3).smul _, ?_⟩
  have v1 : ∫ ε : J → E, ∑ i, ∑ j, ⟪ε i, ε j⟫ • ε i ∂batch J ν = (Fintype.card J : ℝ) • skew ν := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (triple hν i j i).1]
    have : ∀ i : J, ∫ ε : J → E, ∑ j, ⟪ε i, ε j⟫ • ε i ∂batch J ν = skew ν := fun i => by
      rw [integral_finsetSum _ fun j _ => (triple hν i j i).1, sum_eq_single i]
      · rw [(triple hν i i i).2]; simp
      · intro j _ hj; rw [(triple hν i j i).2, if_neg fun h => hj h.2]
      · simp
    simp only [this, sum_const, card_univ, Nat.cast_smul_eq_nsmul]
  have v2 : ∫ ε : J → E, ∑ i, ∑ j, ∑ l, ⟪ε i, ε j⟫ • ε l ∂batch J ν = (Fintype.card J : ℝ) • skew ν := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (triple hν i j l).1]
    have : ∀ i : J, ∫ ε : J → E, ∑ j, ∑ l, ⟪ε i, ε j⟫ • ε l ∂batch J ν = skew ν := fun i => by
      rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun l _ => (triple hν i j l).1, sum_eq_single i]
      · rw [integral_finsetSum _ fun l _ => (triple hν i i l).1, sum_eq_single i]
        · rw [(triple hν i i i).2]; simp
        · intro l _ hl; rw [(triple hν i i l).2, if_neg fun h => hl h.2.symm]
        · simp
      · intro j _ hj
        rw [integral_finsetSum _ fun l _ => (triple hν i j l).1]
        exact sum_eq_zero fun l _ => by rw [(triple hν i j l).2, if_neg fun h => hj h.1.symm]
      · simp
    simp only [this, sum_const, card_univ, Nat.cast_smul_eq_nsmul]
  rw [integral_smul, integral_sub i1 i3, integral_smul, v1, v2, smul_smul, inv_mul_cancel₀ n0, one_smul]
  have : (Fintype.card J : ℝ) • skew ν - skew ν = ((Fintype.card J : ℝ) - 1) • skew ν := by module
  rw [this, smul_smul]
  congr 1
  field_simp

end law

end RTS.OtherKicks
