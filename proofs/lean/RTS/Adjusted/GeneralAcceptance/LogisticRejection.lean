import RTS.Adjusted.GeneralAcceptance.RidgeLinearTerm

/-!
# The rejection rate for logistic regression with a normal prior (paper: text after `thm:test`, and text after `thm:s-test`)

The potential is `L(x) = x·Px/2 + b·x + ∑ₙ log(1 + e^{-yₙ aₙ·x})` with labels `yₙ = ±1`, any vectors `aₙ`, any vector `b` and a positive definite `P`. So the
prior is any normal law. Let `Λ` be a bound of `∑ₙ (aₙ·x)²/|x|²`, for example the largest eigenvalue of `∑ₙ aₙ aₙᵀ`, and let `M = ‖P‖ + Λ/4`, which bounds the
Hessian. The step is `h = ℓ M^{-1/2} D^{-1/4}` with `ℓ ≤ 1/9`, and a trajectory has at most the duration `ϑ`.

* `rejection`: the rejection rate is at most `29 D/(20 (D - 1)) √M ϑ ℓ²`, for every data set. The bound also holds for the probability that at least one of the
  trajectories of `1, …, K` steps is rejected, if all of them are tested with the same uniform number.
* `acceptance`: for `ℓ = 1/9` and `ϑ = M^{-1/2}` the rejection rate is at most `29/810 < 0.036` for every `D ≥ 2` and less than `0.02` for `D ≥ 10`. So the
  acceptance rate is more than `0.96` and more than `0.98`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RTS.LogisticRejection

open AccDefs AccExRidge RidgeLinearTerm

/-! ### The derivatives of the logistic loss -/

theorem logit1 (y t : ℝ) : HasDerivAt (fun t => log (1 + exp (-(y * t)))) (-(sigmoid (-(y * t)) * y)) t := by
  have h1 : HasDerivAt (fun t => 1 + exp (-(y * t))) (exp (-(y * t)) * -y) t :=
    ((((hasDerivAt_id t).const_mul y).neg.congr_deriv (by simp)).exp).const_add 1
  refine (h1.log (by positivity)).congr_deriv ?_
  rw [sigmoid_def, neg_neg]
  have h2 : exp (y * t) * exp (-(y * t)) = 1 := by rw [← exp_add]; simp
  field_simp
  linear_combination (-y) * h2

theorem logit2 {y : ℝ} (hy : y = 1 ∨ y = -1) (t : ℝ) : HasDerivAt (fun t => -(sigmoid (-(y * t)) * y)) (sigmoid t * (1 - sigmoid t)) t := by
  rcases hy with rfl | rfl
  · have e : (fun t => -(sigmoid (-(1 * t)) * 1)) = fun t => sigmoid t - 1 := funext fun t => by rw [one_mul, sigmoid_neg]; ring
    rw [e]; exact (hasDerivAt_sigmoid t).sub_const 1
  · have e : (fun t => -(sigmoid (-(-1 * t)) * -1)) = fun t => sigmoid t := funext fun t => by ring_nf
    rw [e]; exact hasDerivAt_sigmoid t

theorem logit3 (t : ℝ) : HasDerivAt (fun t => sigmoid t * (1 - sigmoid t)) (sigmoid t * (1 - sigmoid t) * (1 - 2 * sigmoid t)) t := by
  refine ((hasDerivAt_sigmoid t).mul ((hasDerivAt_sigmoid t).const_sub 1)).congr_deriv ?_
  ring

/-- The second and the third derivative of the logistic loss are at most `1/4` and `1/10`. -/
theorem logit_bound (t : ℝ) : |sigmoid t * (1 - sigmoid t)| ≤ 1 / 4 ∧ |sigmoid t * (1 - sigmoid t) * (1 - 2 * sigmoid t)| ≤ 1 / 10 := by
  have h0 := sigmoid_pos t
  have h1 := sigmoid_lt_one t
  obtain ⟨p, hp⟩ : ∃ p, p = sigmoid t := ⟨_, rfl⟩
  rw [← hp] at h0 h1 ⊢
  have q0 : 0 < p * (1 - p) := mul_pos h0 (by linarith)
  refine ⟨by rw [abs_of_pos q0]; nlinarith [sq_nonneg (p - 1 / 2)], ?_⟩
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  have e : (p * (1 - p) * (1 - 2 * p)) ^ 2 = (p * (1 - p)) ^ 2 * (1 - 4 * (p * (1 - p))) := by ring
  rw [e]
  nlinarith [mul_nonneg (sq_nonneg (p * (1 - p) - 1 / 6)) (by linarith : (0 : ℝ) ≤ p * (1 - p) + 1 / 12)]

/-! ### The rejection rate -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {P : E →L[ℝ] E} {a : ι → E} {y : ι → ℝ} {lam Λ ℓ ϑ h : ℝ} {K : ℕ}

/-- The logistic loss `t ↦ log(1 + e^{-y t})` of an observation with the label `y`. -/
noncomputable def loss (y : ι → ℝ) (i : ι) (t : ℝ) : ℝ := log (1 + exp (-(y i * t)))

/-- The bound `M = ‖P‖ + Λ/4` of the Hessian. -/
noncomputable def curv (P : E →L[ℝ] E) (Λ : ℝ) : ℝ := ‖P‖ + 1 / 4 * Λ

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The posterior is in the class of `RidgeLinearTerm` with `m₂ = 1/4` and `m₃ = 1/10`. -/
theorem target (hy : ∀ i, y i = 1 ∨ y i = -1) (l0 : 0 < lam) (sym : ∀ x z, ⟪P x, z⟫ = ⟪x, P z⟫) (low : ∀ x, lam * ‖x‖ ^ 2 ≤ ⟪P x, x⟫)
    (Λ0 : 0 ≤ Λ) (hΛ : ∀ x, ∑ i, ⟪a i, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2) (b : E) : Target P b a (loss y) (1 / 4) (1 / 10) Λ := by
  have h1 : ∀ i t, HasDerivAt (loss y i) (-(sigmoid (-(y i * t)) * y i)) t := fun i => logit1 (y i)
  have it := fun i => iter (h1 i) (logit2 (hy i)) logit3
  exact prior l0 sym low (fun i => smooth_of (h1 i) (logit2 (hy i)) logit3 (by have := continuous_sigmoid; fun_prop))
    (fun i t => log_nonneg (by linarith [exp_pos (-(y i * t))])) (fun i t => by rw [(it i).2.1]; exact (logit_bound t).1)
    (fun i t => by rw [(it i).2.2]; exact (logit_bound t).2) hΛ (by norm_num) (by norm_num) Λ0 b

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `M_F M^{-3/2} ≤ 4/5`. -/
theorem ratio (P : E →L[ℝ] E) (Λ0 : 0 ≤ Λ) (M0 : 0 < curv P Λ) : 1 / 10 * Λ ^ (3 / 2 : ℝ) * curv P Λ ^ (-(3 / 2) : ℝ) ≤ 4 / 5 := by
  have r : _ ≤ 1 / 10 * (curv P Λ / (1 / 4)) ^ (3 / 2 : ℝ) := ratio_le P (m₂ := 1 / 4) (m₃ := 1 / 10) (by norm_num) (by norm_num) Λ0
  have e : ((1 / 4 : ℝ)) ^ (3 / 2 : ℝ) = 1 / 8 := by
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
  rw [div_rpow M0.le (by norm_num), e] at r
  rw [rpow_neg M0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

/-- **The rejection rate for logistic regression with a normal prior** is at most `29 D/(20 (D - 1)) √M ϑ ℓ²`, for every data set. The first bound is for the
probability that at least one of the trajectories of at most `K` steps is rejected, and the second one is for the trajectory of `K` steps. -/
theorem rejection (hy : ∀ i, y i = 1 ∨ y i = -1) (l0 : 0 < lam) (sym : ∀ x z, ⟪P x, z⟫ = ⟪x, P z⟫) (low : ∀ x, lam * ‖x‖ ^ 2 ≤ ⟪P x, x⟫)
    (Λ0 : 0 ≤ Λ) (hΛ : ∀ x, ∑ i, ⟪a i, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2) (b : E) (hD : 2 ≤ Module.finrank ℝ E) (ℓ0 : 0 < ℓ) (ℓ1 : ℓ ≤ 1 / 9)
    (hh : h = ℓ * curv P Λ ^ (-(1 / 2) : ℝ) * (Module.finrank ℝ E : ℝ) ^ (-(1 / 4) : ℝ)) (hK : K * h ≤ ϑ) :
    ∫ z, ⨆ k : Fin (K + 1), (1 - min 1 (exp (-en (potential P b a (loss y)) (scoreAt P b a (loss y)) (√(Module.finrank ℝ E) * h) k z)))
        ∂stat (potential P b a (loss y)) ≤
      29 * Module.finrank ℝ E / (20 * (Module.finrank ℝ E - 1)) * √(curv P Λ) * ϑ * ℓ ^ 2 ∧
    1 - pacc (potential P b a (loss y)) (scoreAt P b a (loss y)) (√(Module.finrank ℝ E) * h) K ≤
      29 * Module.finrank ℝ E / (20 * (Module.finrank ℝ E - 1)) * √(curv P Λ) * ϑ * ℓ ^ 2 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have T := (target hy l0 sym low Λ0 hΛ b).smo
  have M0 : 0 < curv P Λ := T.M0
  have D0 := AccMain.dim_pos hD
  have d1 : (0 : ℝ) < Module.finrank ℝ E - 1 := by have : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
                                                   linarith
  have arc : √(Module.finrank ℝ E) * h = ℓ * curv P Λ ^ (-(1 / 2) : ℝ) * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) := by
    have e : √(Module.finrank ℝ E : ℝ) * (Module.finrank ℝ E : ℝ) ^ (-(1 / 4) : ℝ) = (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) := by
      rw [sqrt_eq_rpow, ← rpow_add D0]; norm_num
    rw [hh, ← e]; ring
  have h0 : 0 < h := by rw [hh]; positivity
  have t0 : 0 ≤ ϑ := le_trans (by positivity) hK
  have num : (K : ℝ) ≤ √(curv P Λ) * ϑ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ := by
    have e : h * (√(curv P Λ) * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ) = 1 := by
      rw [hh, rpow_neg M0.le, rpow_neg D0.le, ← sqrt_eq_rpow]; field_simp
    calc (K : ℝ) = K * h * (√(curv P Λ) * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ) := by rw [mul_assoc, e, mul_one]
      _ ≤ ϑ * (√(curv P Λ) * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ) := by gcongr
      _ = _ := by ring
  have main := AccMain.length_all T hD ℓ0 ℓ1 arc num
  have le : 1 / 4 * (Module.finrank ℝ E / (Module.finrank ℝ E - 1)) * (5 + 1 / 10 * Λ ^ (3 / 2 : ℝ) * curv P Λ ^ (-(3 / 2) : ℝ)) *
      (√(curv P Λ) * ϑ) * ℓ ^ 2 ≤ 29 * (Module.finrank ℝ E : ℝ) / (20 * (Module.finrank ℝ E - 1)) * √(curv P Λ) * ϑ * ℓ ^ 2 := by
    calc _ ≤ 1 / 4 * ((Module.finrank ℝ E : ℝ) / (Module.finrank ℝ E - 1)) * (5 + 4 / 5) * (√(curv P Λ) * ϑ) * ℓ ^ 2 := by
          gcongr; exact ratio P Λ0 M0
      _ = _ := by field_simp; ring
  exact ⟨main.trans le, ((AccTele.reject_le T.toTar hD _ K).trans main).trans le⟩

/-- **The acceptance rate in numbers.** With `ℓ = 1/9` and trajectories of at most the duration `M^{-1/2}` the rejection rate for logistic regression with a
normal prior is at most `29/810` for every `D ≥ 2`, and the acceptance rate is more than `0.96`. For `D ≥ 10` the acceptance rate is more than `0.98`. Both
hold for every data set. -/
theorem acceptance (hy : ∀ i, y i = 1 ∨ y i = -1) (l0 : 0 < lam) (sym : ∀ x z, ⟪P x, z⟫ = ⟪x, P z⟫) (low : ∀ x, lam * ‖x‖ ^ 2 ≤ ⟪P x, x⟫)
    (Λ0 : 0 ≤ Λ) (hΛ : ∀ x, ∑ i, ⟪a i, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2) (b : E) (hD : 2 ≤ Module.finrank ℝ E)
    (hh : h = 1 / 9 * curv P Λ ^ (-(1 / 2) : ℝ) * (Module.finrank ℝ E : ℝ) ^ (-(1 / 4) : ℝ)) (hK : K * h ≤ curv P Λ ^ (-(1 / 2) : ℝ)) :
    1 - pacc (potential P b a (loss y)) (scoreAt P b a (loss y)) (√(Module.finrank ℝ E) * h) K ≤ 29 / 810 ∧
    0.96 < pacc (potential P b a (loss y)) (scoreAt P b a (loss y)) (√(Module.finrank ℝ E) * h) K ∧
    (10 ≤ Module.finrank ℝ E → 0.98 < pacc (potential P b a (loss y)) (scoreAt P b a (loss y)) (√(Module.finrank ℝ E) * h) K) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have M0 : 0 < curv P Λ := (target hy l0 sym low Λ0 hΛ b).smo.M0
  have H := (rejection hy l0 sym low Λ0 hΛ b hD (by norm_num) le_rfl hh hK).2
  have one : √(curv P Λ) * curv P Λ ^ (-(1 / 2) : ℝ) = 1 := by rw [sqrt_eq_rpow, ← rpow_add M0]; norm_num
  rw [mul_assoc _ √_, one, mul_one] at H
  have d2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have b2 : 29 * (Module.finrank ℝ E : ℝ) / (20 * (Module.finrank ℝ E - 1)) * (1 / 9) ^ 2 ≤ 29 / 810 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
  refine ⟨H.trans b2, by linarith, fun h10 => ?_⟩
  have d10 : (10 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast h10
  have b10 : 29 * (Module.finrank ℝ E : ℝ) / (20 * (Module.finrank ℝ E - 1)) * (1 / 9) ^ 2 < 0.02 := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith
  linarith

/-- The hypotheses can hold together for every data set: the prior `N(0, I)`, the number `Λ = ∑ₙ |aₙ|²` and nine steps. -/
example (hy : ∀ i, y i = 1 ∨ y i = -1) (hD : 10 ≤ Module.finrank ℝ E) : 0.98 < pacc (potential 1 0 a (loss y)) (scoreAt 1 0 a (loss y))
    (√(Module.finrank ℝ E) * (1 / 9 * curv (1 : E →L[ℝ] E) (∑ i, ‖a i‖ ^ 2) ^ (-(1 / 2) : ℝ) * (Module.finrank ℝ E : ℝ) ^ (-(1 / 4) : ℝ))) 9 := by
  have D1 : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E)
  have M0 : 0 ≤ curv (1 : E →L[ℝ] E) (∑ i, ‖a i‖ ^ 2) := by rw [curv]; positivity
  refine (acceptance hy one_pos (fun x z => rfl) (fun x => by simp) (by positivity) (fun x => ?_) 0 (by omega) rfl ?_).2.2 hD
  · rw [Finset.sum_mul]
    gcongr with i
    rw [← mul_pow, ← sq_abs ⟪a i, x⟫]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  · have d := rpow_le_one_of_one_le_of_nonpos D1 (by norm_num : (-(1 / 4) : ℝ) ≤ 0)
    have := mul_le_mul_of_nonneg_left d (rpow_nonneg M0 (-(1 / 2)))
    push_cast; linarith

end RTS.LogisticRejection
