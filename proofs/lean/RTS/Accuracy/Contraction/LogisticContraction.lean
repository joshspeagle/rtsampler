import RTS.Accuracy.Contraction.PositionDependentErrors

/-!
# Logistic regression satisfies the conditions of the mixing theorems (paper: `thm:contraction`)

The target is the posterior of logistic regression with a Gaussian prior of precision `p` and mean `μ₀`. The vector `b i` is the row `i` of the
design matrix times the sign of its label. The curvature lies between `p` and `p + Λ / 4`, where `Λ` is the largest eigenvalue of `∑ i, b i (b i)ᵀ`.

* `geo_of`: a simple condition on the step, `h ≤ 1 / (5 √M) - 1 / γ`, that implies `5 √M h ≤ 1 - e^{-γ h}`.
* `tgt`: the posterior is strongly log-concave.
* `err_ok`: draws with replacement have score errors that depend on the position, and they satisfy the conditions on the errors.
-/

open Finset Real MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RateExample

open AlgoTwo BatchVar RateForm RateTarget RatePair RateEnergy RateKernel RateDrift RateTransport RateMixing RateLaw RateCut RateBatch
  RandomStep RefreshExpansion RateAlgo RateGeneral

/-! ### The conditions on the step -/

/-- `5 √M h ≤ 1 - e^{-γ h}` holds up to the step `1 / (5 √M) - 1 / γ`. -/
theorem geo_of {h γ M : ℝ} (h0 : 0 < h) (γ0 : 0 < γ) (M0 : 0 < M) (hh : h ≤ 1 / (5 * √M) - 1 / γ) : 5 * √M * h ≤ 1 - exp (-γ * h) := by
  have r0 : 0 < √M := Real.sqrt_pos.mpr M0
  have g0 : 0 < γ * h := mul_pos γ0 h0
  have a : exp (-γ * h) ≤ 1 / (1 + γ * h) := by
    rw [show -γ * h = -(γ * h) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (γ * h)])
  have b : 5 * √M * h ≤ 1 - 1 / (1 + γ * h) := by
    rw [show 1 - 1 / (1 + γ * h) = γ * h / (1 + γ * h) by field_simp; ring, le_div_iff₀ (by positivity)]
    have c : 5 * √M * γ * h ≤ γ - 5 * √M := by
      have := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 5 * √M * γ)
      have e : 5 * √M * γ * (1 / (5 * √M) - 1 / γ) = γ - 5 * √M := by field_simp
      rwa [e] at this
    nlinarith
  linarith

/-! ### The target -/

section target

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The potential: a Gaussian prior and the logistic loss. -/
noncomputable def pot (p : ℝ) (μ₀ : E) (b : ι → E) (x : E) : ℝ := p / 2 * ‖x - μ₀‖ ^ 2 + ∑ i, log (1 + exp (-⟪b i, x⟫))

/-- The score. -/
noncomputable def scr (p : ℝ) (μ₀ : E) (b : ι → E) (x : E) : E := -(p • (x - μ₀)) + ∑ i, sigmoid (-⟪b i, x⟫) • b i

/-- The Hessian of the potential. -/
noncomputable def hes (p : ℝ) (b : ι → E) (x : E) : E →L[ℝ] E :=
  p • ContinuousLinearMap.id ℝ E +
    ∑ i, (sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫))) • (innerSL ℝ (b i)).smulRight (b i)

theorem hes_apply (p : ℝ) (b : ι → E) (x v : E) :
    hes p b x v = p • v + ∑ i, (sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫))) • (⟪b i, v⟫ • b i) := by
  unfold hes
  rw [_root_.add_apply, _root_.sum_apply]
  rfl

theorem quarter (t : ℝ) : 0 ≤ sigmoid t * (1 - sigmoid t) ∧ sigmoid t * (1 - sigmoid t) ≤ 1 / 4 :=
  ⟨mul_nonneg (sigmoid_nonneg t) (by linarith [sigmoid_le_one t]), by nlinarith [sq_nonneg (sigmoid t - 1 / 2)]⟩

theorem sig_lip (s t : ℝ) : |sigmoid s - sigmoid t| ≤ 1 / 4 * |s - t| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ) (C := 1 / 4) (f := sigmoid)
    (fun x _ => (hasDerivAt_sigmoid x).hasDerivWithinAt)
    (fun x _ => by rw [Real.norm_eq_abs, abs_of_nonneg (quarter x).1]; exact (quarter x).2) convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa using this

theorem scr_deriv (p : ℝ) (μ₀ : E) (b : ι → E) (x : E) : HasFDerivAt (scr p μ₀ b) (-(hes p b x)) x := by
  have a : ∀ i, HasFDerivAt (fun x : E => -⟪b i, x⟫) (-(innerSL ℝ (b i))) x := fun i => ((innerSL ℝ (b i)).hasFDerivAt (x := x)).neg
  have d : ∀ i, HasFDerivAt (fun x : E => sigmoid (-⟪b i, x⟫) • b i)
      (((sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫))) • -(innerSL ℝ (b i))).smulRight (b i)) x := fun i => by
    have g0 := HasDerivAt.comp_hasFDerivAt (h₂ := sigmoid) (f := fun x : E => -⟪b i, x⟫) x (hasDerivAt_sigmoid (-⟪b i, x⟫)) (a i)
    have g : HasFDerivAt (fun x : E => sigmoid (-⟪b i, x⟫)) ((sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫))) • -(innerSL ℝ (b i))) x := g0
    exact g.smul_const (b i)
  have e : HasFDerivAt (fun x : E => -(p • (x - μ₀))) (-(p • ContinuousLinearMap.id ℝ E)) x :=
    (((hasFDerivAt_id x).sub_const μ₀).const_smul p).neg
  refine (e.add (HasFDerivAt.fun_sum fun i _ => d i)).congr_fderiv ?_
  ext v
  rw [_root_.neg_apply, hes_apply, _root_.add_apply, _root_.sum_apply, neg_add, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change ((sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫))) * -⟪b i, v⟫) • b i = _
  module

/-- **The posterior is strongly log-concave.** -/
theorem tgt {p Λ : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2) (Λ0 : 0 ≤ Λ) :
    Tgt (scr p μ₀ b) p (p + Λ / 4) := by
  have q : ∀ x v, ⟪hes p b x v, v⟫ = p * ‖v‖ ^ 2 + ∑ i, sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) * ⟪b i, v⟫ ^ 2 := fun x v => by
    rw [hes_apply, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sum_inner]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]; ring
  refine tgt_of_hessian (H := hes p b) p0 (by linarith) (scr_deriv p μ₀ b) (fun x u v => ?_) (fun x v => ?_) fun x v => ?_
  · rw [hes_apply, hes_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, sum_inner, inner_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, real_inner_comm (b i) u]; ring
  · rw [q]
    have : 0 ≤ ∑ i, sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) * ⟪b i, v⟫ ^ 2 :=
      sum_nonneg fun i _ => mul_nonneg (quarter _).1 (sq_nonneg _)
    linarith
  · rw [q]
    have : ∑ i, sigmoid (-⟪b i, x⟫) * (1 - sigmoid (-⟪b i, x⟫)) * ⟪b i, v⟫ ^ 2 ≤ ∑ i, 1 / 4 * ⟪b i, v⟫ ^ 2 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (quarter _).2 (sq_nonneg _)
    rw [← mul_sum] at this
    linarith [hΛ v]

theorem pot_nonneg {p : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (x : E) : 0 ≤ pot p μ₀ b x := by
  have : ∀ i, 0 ≤ log (1 + exp (-⟪b i, x⟫)) := fun i => Real.log_nonneg (by linarith [exp_pos (-⟪b i, x⟫)])
  have := sum_nonneg fun i (_ : i ∈ univ) => this i
  unfold pot; positivity

theorem pot_grad [CompleteSpace E] (p : ℝ) (μ₀ : E) (b : ι → E) (x : E) : HasGradientAt (pot p μ₀ b) (-(scr p μ₀ b x)) x := by
  have a : ∀ i, HasFDerivAt (fun x : E => -⟪b i, x⟫) (-(innerSL ℝ (b i))) x := fun i => ((innerSL ℝ (b i)).hasFDerivAt (x := x)).neg
  have d : ∀ i, HasFDerivAt (fun x : E => log (1 + exp (-⟪b i, x⟫))) (sigmoid (-⟪b i, x⟫) • -(innerSL ℝ (b i))) x := fun i => by
    have h := (((a i).exp).const_add 1).log (by positivity)
    refine h.congr_fderiv ?_
    rw [smul_smul]
    congr 1
    rw [sigmoid_def, neg_neg, Real.exp_neg]; field_simp; ring
  have n : HasFDerivAt (fun x : E => p / 2 * ‖x - μ₀‖ ^ 2) ((p / 2) • (2 • innerSL ℝ (x - μ₀))) x := by
    have h := (hasStrictFDerivAt_norm_sq (x - μ₀)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const μ₀)
    refine (h.const_mul (p / 2)).congr_fderiv ?_
    ext v; simp
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (n.add (HasFDerivAt.fun_sum fun i _ => d i)).congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, _root_.add_apply, _root_.sum_apply, scr, inner_neg_left, inner_add_left, inner_neg_left,
    real_inner_smul_left, sum_inner, neg_add, neg_neg, ← sum_neg_distrib]
  congr 1
  · change p / 2 * (2 • ⟪x - μ₀, v⟫) = _
    rw [nsmul_eq_mul]; push_cast; ring
  · refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left]
    change sigmoid (-⟪b i, x⟫) * -⟪b i, v⟫ = _
    ring

/-- The error of the score of one datum that is drawn uniformly. -/
noncomputable def err (b : ι → E) (i : ι) (x : E) : E := (Fintype.card ι * sigmoid (-⟪b i, x⟫)) • b i - ∑ j, sigmoid (-⟪b j, x⟫) • b j

end target

/-! ### The errors of the scores -/

section errors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι] [Nonempty ι]

theorem err_bd {b : ι → E} {β : ℝ} (hβ : ∀ i, ‖b i‖ ≤ β) (i : ι) (x : E) : ‖err b i x‖ ≤ 2 * Fintype.card ι * β := by
  have t : ∀ j, ‖sigmoid (-⟪b j, x⟫) • b j‖ ≤ β := fun j => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sigmoid_nonneg _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sigmoid_le_one _)).trans (hβ j)
  have e : err b i x = (Fintype.card ι : ℝ) • (sigmoid (-⟪b i, x⟫) • b i) - ∑ j, sigmoid (-⟪b j, x⟫) • b j := by rw [err, mul_smul]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have a : ‖(Fintype.card ι : ℝ) • (sigmoid (-⟪b i, x⟫) • b i)‖ ≤ Fintype.card ι * β := by
    rw [norm_smul, Real.norm_natCast]; exact mul_le_mul_of_nonneg_left (t i) (Nat.cast_nonneg _)
  have c : ‖∑ j, sigmoid (-⟪b j, x⟫) • b j‖ ≤ Fintype.card ι * β := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => t j).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

theorem err_lip {b : ι → E} {β : ℝ} (hβ : ∀ i, ‖b i‖ ≤ β) (i : ι) (x y : E) :
    ‖err b i x - err b i y‖ ≤ Fintype.card ι * β ^ 2 / 2 * ‖x - y‖ := by
  have t : ∀ j, ‖(sigmoid (-⟪b j, x⟫) - sigmoid (-⟪b j, y⟫)) • b j‖ ≤ β ^ 2 / 4 * ‖x - y‖ := fun j => by
    have β0 : 0 ≤ β := (norm_nonneg _).trans (hβ j)
    rw [norm_smul, Real.norm_eq_abs]
    have k : |-⟪b j, x⟫ - -⟪b j, y⟫| ≤ β * ‖x - y‖ := by
      have : -⟪b j, x⟫ - -⟪b j, y⟫ = -⟪b j, x - y⟫ := by rw [inner_sub_right]; ring
      rw [this, abs_neg]
      exact (abs_real_inner_le_norm _ _).trans (by gcongr; exact hβ j)
    calc _ ≤ 1 / 4 * (β * ‖x - y‖) * β := mul_le_mul ((sig_lip _ _).trans (by gcongr)) (hβ j) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have e : err b i x - err b i y = (Fintype.card ι : ℝ) • ((sigmoid (-⟪b i, x⟫) - sigmoid (-⟪b i, y⟫)) • b i) -
      ∑ j, (sigmoid (-⟪b j, x⟫) - sigmoid (-⟪b j, y⟫)) • b j := by
    simp only [err, sub_smul, sum_sub_distrib, mul_smul, smul_sub]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have a : ‖(Fintype.card ι : ℝ) • ((sigmoid (-⟪b i, x⟫) - sigmoid (-⟪b i, y⟫)) • b i)‖ ≤ Fintype.card ι * (β ^ 2 / 4 * ‖x - y‖) := by
    rw [norm_smul, Real.norm_natCast]; exact mul_le_mul_of_nonneg_left (t i) (Nat.cast_nonneg _)
  have c : ‖∑ j, (sigmoid (-⟪b j, x⟫) - sigmoid (-⟪b j, y⟫)) • b j‖ ≤ Fintype.card ι * (β ^ 2 / 4 * ‖x - y‖) := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => t j).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]
  linarith

theorem unif_sum : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]

theorem cov_le {w : ι → ℝ} (w0 : ∀ i, 0 ≤ w i) (w1 : ∑ i, w i = 1) {ζ : ι → E} {B : ℝ} (hB : ∀ i, ‖ζ i‖ ≤ B) (e : E) :
    ⟪Cv w ζ e, e⟫ ≤ B ^ 2 * ‖e‖ ^ 2 := by
  rw [Cv_form]
  calc _ ≤ ∑ i, w i * (B ^ 2 * ‖e‖ ^ 2) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w0 i)
        rw [← mul_pow, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _))) 2
    _ = _ := by rw [← sum_mul, w1, one_mul]

/-- **Uniform draws with replacement satisfy the conditions on the errors.** -/
theorem err_ok [FiniteDimensional ℝ E] {b : ι → E} {β : ℝ} (hβ : ∀ i, ‖b i‖ ≤ β) :
    Err (fun _ => (Fintype.card ι : ℝ)⁻¹) (err b) (2 * Fintype.card ι * β) (Fintype.card ι * β ^ 2 / 2) ((2 * Fintype.card ι * β) ^ 2) := by
  have β0 : 0 ≤ β := by obtain ⟨i⟩ := ‹Nonempty ι›; exact (norm_nonneg _).trans (hβ i)
  have n0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have w0 : ∀ _ : ι, 0 ≤ (Fintype.card ι : ℝ)⁻¹ := fun _ => by positivity
  refine ⟨w0, unif_sum, fun x => ?_, fun i => ?_, by positivity, by positivity, by positivity, err_bd hβ, fun x y => ?_,
    fun x => cov_le w0 unif_sum fun i => err_bd hβ i x⟩
  · rw [← smul_sum]
    simp only [err, sum_sub_distrib, sum_const, card_univ, mul_smul]
    rw [← smul_sum, ← Nat.cast_smul_eq_nsmul ℝ, sub_self, smul_zero]
  · unfold err
    have a : ∀ j, Continuous fun x : E => sigmoid (-⟪b j, x⟫) • b j := fun j =>
      (continuous_sigmoid.comp (by fun_prop)).smul continuous_const
    have c : Continuous fun x : E => ∑ j, sigmoid (-⟪b j, x⟫) • b j := continuous_finsetSum _ fun j _ => a j
    exact ((continuous_const.mul (continuous_sigmoid.comp (by fun_prop))).smul continuous_const).sub c
  · calc _ ≤ ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ * (Fintype.card ι * β ^ 2 / 2 * ‖x - y‖) ^ 2 := by
          refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (w0 i)
          exact pow_le_pow_left₀ (norm_nonneg _) (err_lip hβ i x y) 2
      _ = _ := by rw [← sum_mul, unif_sum, one_mul, mul_pow]

end errors

end RTS.RateExample
