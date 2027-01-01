import RTS.LargeData.Logistic.LogisticIndependentData
import RTS.LargeData.Window.StationaryCovPosterior
import RTS.LargeData.Window.LargeDataWarmUp

/-!
# The Hessian for the warm-up in logistic regression (paper: `thm:large-data`(iii), `prop:ld-logistic`)

For logistic regression the matrix of the power iteration is the Hessian of the loss at the start `q₀`.

* `hess_deriv`: the matrix `N • hess a τ q` is the derivative of the gradient of the logistic loss at `q`.
* `hess_facts`: this matrix is symmetric and positive definite, and its eigenvalues are at most `N (A² + A)`.
-/

open MeasureTheory Measure Real Finset Set ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.BigLogit

open BigDefs BigPostGen BigPost
open BigWin (Win)
open BatchVar (pr)
open CutSharp (pp)

universe u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The Hessian of the logistic loss** at any point `q` is `N • hess a τ q`: it is the derivative of the gradient. -/
theorem hess_deriv {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → E} {y : ι → ℝ} (hy : ∀ i, y i = 1 ∨ y i = -1) (τ : ℝ) (q : E) :
    HasFDerivAt (fun x => ∑ i, grad a y τ i x) ((Fintype.card ι : ℝ) • hess a τ q) q := by
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (fun x => ∑ i, grad a y τ i x) = fun x => ∑ i, (-(sigmoid (-(y i * ⟪a i, x⟫)) * y i)) • a i + τ • x := by
    funext x; rw [grad_glm]; exact BigLogitGlm.sum_grad a (fun i t => -(sigmoid (-(y i * t)) * y i)) τ x
  have h1 : ∀ i, HasFDerivAt (fun x => (-(sigmoid (-(y i * ⟪a i, x⟫)) * y i)) • a i)
      (((sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫)) • innerSL ℝ (a i)).smulRight (a i)) q := fun i =>
    ((d2 (hy i) ⟪a i, q⟫).comp_hasFDerivAt q (innerSL ℝ (a i)).hasFDerivAt).smul_const (a i)
  rw [e]
  refine ((HasFDerivAt.fun_sum fun i _ => h1 i).add ((hasFDerivAt_id q).const_smul τ)).congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  rw [_root_.smul_apply, hess_apply, smul_smul, mul_inv_cancel₀ N0, one_smul]
  simp

/-- **The Hessian of the logistic loss is a matrix for the power iteration**: it is symmetric and positive definite, and its eigenvalues are at most `N (A² + A)`. -/
theorem hess_facts {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → E} {y : ι → ℝ} {τ : ℝ} {m : E} {A lam : ℝ} (D : Design a y τ m A lam) (q : E) :
    (∀ x z, ⟪((Fintype.card ι : ℝ) • hess a τ q) x, z⟫ = ⟪x, ((Fintype.card ι : ℝ) • hess a τ q) z⟫) ∧
      (∀ x, x ≠ 0 → 0 < ⟪((Fintype.card ι : ℝ) • hess a τ q) x, x⟫) ∧
      ∀ x, ⟪((Fintype.card ι : ℝ) • hess a τ q) x, x⟫ ≤ Fintype.card ι * (A ^ 2 + A) * ‖x‖ ^ 2 := by
  have N1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have N0 : (Fintype.card ι : ℝ) ≠ 0 := by linarith
  have A0 : 0 ≤ A := zero_le_one.trans D.A1
  have e : ∀ x, ((Fintype.card ι : ℝ) • hess a τ q) x = ∑ i, (sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) * ⟪a i, x⟫) • a i + τ • x := fun x => by
    rw [_root_.smul_apply, hess_apply, smul_smul, mul_inv_cancel₀ N0, one_smul]
  have c0 : ∀ i, 0 < sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) := fun i => mul_pos (sigmoid_pos _) (by linarith [sigmoid_lt_one ⟪a i, q⟫])
  have e2 : ∀ x, ⟪((Fintype.card ι : ℝ) • hess a τ q) x, x⟫ = ∑ i, sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) * ⟪a i, x⟫ ^ 2 + τ * ‖x‖ ^ 2 := fun x => by
    rw [e, inner_add_left, sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq]
    congr 1
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_left]; ring
  refine ⟨fun x z => ?_, fun x hx => ?_, fun x => ?_⟩
  · rw [e, e, inner_add_left, inner_add_right, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    congr 1
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm x (a i)]; ring
  · rw [e2]
    have x0 : 0 < ‖x‖ := norm_pos_iff.2 hx
    have h1 : 0 < ∑ i, ⟪a i, x⟫ ^ 2 := lt_of_lt_of_le (mul_pos (by linarith) (mul_pos D.lam0 (by positivity))) (D.design x)
    obtain ⟨i, -, hi⟩ := exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ : ι => (0 : ℝ)) (g := fun i => ⟪a i, x⟫ ^ 2) (by simpa using h1)
    have h2 : 0 < ∑ i, sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) * ⟪a i, x⟫ ^ 2 :=
      sum_pos' (fun j _ => mul_nonneg (c0 j).le (sq_nonneg _)) ⟨i, mem_univ _, mul_pos (c0 i) hi⟩
    have h3 := mul_nonneg D.τ0 (sq_nonneg ‖x‖)
    linarith
  · rw [e2]
    have h1 : ∀ i, sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) * ⟪a i, x⟫ ^ 2 ≤ A ^ 2 * ‖x‖ ^ 2 := fun i => by
      have h2 : ⟪a i, x⟫ ^ 2 ≤ (A * ‖x‖) ^ 2 := by
        have h3 : |⟪a i, x⟫| ≤ A * ‖x‖ := (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (D.feat i) (norm_nonneg _))
        exact sq_le_sq' (neg_le_of_abs_le h3) (le_of_abs_le h3)
      have h4 : sigmoid ⟪a i, q⟫ * (1 - sigmoid ⟪a i, q⟫) ≤ 1 := (le_abs_self _).trans (d2_facts 0 _).1
      calc _ ≤ 1 * ⟪a i, x⟫ ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
        _ ≤ _ := by rw [one_mul, ← mul_pow]; exact h2
    have h2 := sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
    rw [sum_const, card_univ, nsmul_eq_mul] at h2
    have h3 : τ * ‖x‖ ^ 2 ≤ Fintype.card ι * A * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (D.τA.trans (le_mul_of_one_le_left A0 N1)) (sq_nonneg _)
    calc _ ≤ Fintype.card ι * (A ^ 2 * ‖x‖ ^ 2) + Fintype.card ι * A * ‖x‖ ^ 2 := add_le_add h2 h3
      _ = _ := by ring

end RTS.BigLogit
