import RTS.Models.Posteriors.ModelTools

/-!
# The scores of the data points of a posterior (paper: `prop:models`, used in `thm:models`)

A posterior has the potential `L = c + ∑ s, ℓ s + R`. The function `ℓ s` is the loss of the data point `s`, and `R` is the potential of the prior.
A mini-batch algorithm draws the data point `s` with the probability `w s` and computes the score `-∇R - (w s)⁻¹ ∇ℓ s`.
* `Sm.gradient`: the gradient of a slow function is slow.
* `scores`: if `L` is a model and every loss is slow, then the scores of the data points have the mean `-∇L`, and each of them is smooth
  with derivatives that grow more slowly than every exponential of `L`. The modules `MdlNet`, `MdlNetConvex`, `MdlHier`, `MdlHierHalf` and
  `MdlHierCentered` prove these two assumptions for networks, generalized linear models and hierarchical models.
-/

open Real Finset InnerProductSpace
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlNetScore

open MdlDefs MdlNetBase DerivNorm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem inner_gradient (f : E → ℝ) (x u : E) : ⟪gradient f x, u⟫ = fderiv ℝ f x u := toDual_symm_apply

/-- The gradient of a slow function is slow. -/
theorem Sm.gradient {V f : E → ℝ} (hV : ∀ x, 0 ≤ V x) (hf : Sm V f) : Sm V (gradient f) := by
  have h1 : Sm V (fderiv ℝ f) := Sm.of_iter hV (hf.1.fderiv_right (by simp)) fun i => by
    simpa only [norm_iteratedFDeriv_fderiv] using hf.iter (i + 1)
  let T : StrongDual ℝ E →L[ℝ] E := LinearMap.mkContinuous
    { toFun := (toDual ℝ E).symm, map_add' := map_add _, map_smul' := fun r y => by simp } 1 fun y => by simp
  exact Sm.clm hV T h1

/-- **The scores of the data points.** Let `L = c + ∑ s, ℓ s + R` be a model, and let every loss `ℓ s` be smooth with slow derivatives. The
data point `s` is drawn with the probability `w s`. Its score `-∇R - (w s)⁻¹ ∇ℓ s` is smooth, all derivatives of this score grow more
slowly than every exponential of `L`, and the mean of the scores is `-∇L`. -/
theorem scores {S : Type*} [Fintype S] {L R : E → ℝ} {F : E → E} {ℓ : S → E → ℝ} {c : ℝ} (h : Model L F)
    (hL : ∀ x, L x = c + ∑ s, ℓ s x + R x) (hℓ : ∀ s, Sm L (ℓ s)) {w : S → ℝ} (w0 : ∀ s, 0 < w s) (w1 : ∑ s, w s = 1) :
    (∀ x u, fderiv ℝ L x u = -⟪∑ s, w s • (-gradient R x - (w s)⁻¹ • gradient (ℓ s) x), u⟫) ∧
      ∀ s, ContDiff ℝ ∞ (fun x => -gradient R x - (w s)⁻¹ • gradient (ℓ s) x) ∧
        ∀ (k : ℕ) (θ : ℝ), 0 < θ → ∃ A : ℝ, ∀ x,
          ‖iteratedFDeriv ℝ k (fun x => -gradient R x - (w s)⁻¹ • gradient (ℓ s) x) x‖ ≤ A * exp (θ * L x) := by
  have hV : ∀ x, 0 ≤ L x := fun x => zero_le_one.trans (h.one x)
  have sL : Sm L L := Sm.of_iter hV h.smooth fun i θ hθ => by
    obtain ⟨A, hA⟩ := h.slow i θ hθ
    exact ⟨max A 0, le_max_right _ _, fun x => by
      rw [abs_norm]; exact (hA x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)⟩
  have sR : Sm L R := by
    refine (congrArg (Sm L) ?_).mp ((sL.add (Sm.const hV (-c))).add (Sm.sum univ hV fun s _ => (Sm.const hV (-1)).mul hV (hℓ s)))
    funext x
    simp only [neg_mul, one_mul, sum_neg_distrib, hL x]
    ring
  have dR : Differentiable ℝ R := sR.1.differentiable (by simp)
  have dℓ : ∀ s, Differentiable ℝ (ℓ s) := fun s => (hℓ s).1.differentiable (by simp)
  refine ⟨fun x u => ?_, fun s => ?_⟩
  · have e1 : fderiv ℝ L x u = ∑ s, fderiv ℝ (ℓ s) x u + fderiv ℝ R x u := by
      have h1 : HasFDerivAt L (∑ s, fderiv ℝ (ℓ s) x + fderiv ℝ R x) x := by
        refine HasFDerivAt.congr_of_eventuallyEq ?_ (.of_forall hL)
        exact ((HasFDerivAt.fun_sum fun s _ => (dℓ s x).hasFDerivAt).const_add c).add (dR x).hasFDerivAt
      rw [h1.fderiv]
      simp
    rw [e1, sum_inner]
    simp only [real_inner_smul_left, inner_sub_left, inner_neg_left, inner_gradient]
    have e2 : ∀ s, w s * (-fderiv ℝ R x u - (w s)⁻¹ * fderiv ℝ (ℓ s) x u) = w s * -fderiv ℝ R x u - fderiv ℝ (ℓ s) x u := fun s => by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ (w0 s).ne', one_mul]
    simp only [e2, sum_sub_distrib, ← sum_mul, w1]
    ring
  · have sg : Sm L fun x => -gradient R x - (w s)⁻¹ • gradient (ℓ s) x := by
      have h1 := (Sm.clm hV (-ContinuousLinearMap.id ℝ E) (Sm.gradient hV sR)).add
        (Sm.clm hV (-(w s)⁻¹ • ContinuousLinearMap.id ℝ E) (Sm.gradient hV (hℓ s)))
      refine (congrArg (Sm L) ?_).mp h1
      funext x
      simp [sub_eq_add_neg]
    refine ⟨sg.1, fun k θ hθ => ?_⟩
    obtain ⟨A, -, hA⟩ := sg.iter k θ hθ
    exact ⟨A, fun x => (le_abs_self _).trans (hA x)⟩

end RTS.MdlNetScore
