import RTS.Adjusted.GeneralAcceptance.AcceptanceGeneralTargets

/-!
# The assumptions of the acceptance theorem in terms of the potential (paper: `thm:acceptance`)

The modules before this one describe a target by its potential `U`, its score `s` and the constants of `AccDefs.Smo`. Here the target is given by the potential `L`
alone, as in the paper: `L` has three continuous derivatives, `e^{-L}` is integrable, the operator norm of the Hessian is at most `M`, and the Hessian has the Lipschitz
constant `N` in the Frobenius norm. The Hessian is the derivative of the gradient, and the score is minus the gradient.

`of_potential`: these assumptions give `AccDefs.Smo`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RTS.AccMainClass

open AccDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {M N : ℝ}

/-- **The class of targets in terms of the potential.** -/
theorem of_potential (C3 : ContDiff ℝ 3 L) (int : Integrable fun x => exp (-L x)) (M0 : 0 < M) (N0 : 0 ≤ N) (hM : ∀ x, ‖fderiv ℝ (gradient L) x‖ ≤ M)
    (hN : ∀ x y, √(fro (fderiv ℝ (gradient L) x - fderiv ℝ (gradient L) y)) ≤ N * ‖x - y‖) : Smo L (fun x => -gradient L x) M N := by
  have c2 : ContDiff ℝ 2 (gradient L) :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp (C3.fderiv_right (m := 2) (by norm_num))
  have df : Differentiable ℝ (gradient L) := c2.differentiable (by norm_num)
  have e : ∀ x, fderiv ℝ (fun x => -gradient L x) x = -fderiv ℝ (gradient L) x := fun x => fderiv_fun_neg
  exact
    { grad := fun x => by rw [neg_neg]; exact ((C3.differentiable (by norm_num)) x).hasGradientAt
      C1 := (c2.of_le (by norm_num)).neg
      M0 := M0
      lip := fun x y => by
        have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun z _ => df z) (fun z _ => hM z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
        rwa [neg_sub_neg, norm_sub_rev]
      int := int
      C2 := c2.neg
      N0 := N0
      hes := fun x y => by
        rw [e, e, neg_sub_neg, AccFro.fro_sub_comm]
        exact (sqrt_le_left (by positivity)).mp (hN x y) }

/-- The arc `√D h_⊥` of a step with `h_⊥ = ℓ M^{-1/2} D^{-1/4}`. -/
theorem arc_eq {D ℓ : ℝ} (hD : 0 < D) : √D * (ℓ * M ^ (-(1 / 2) : ℝ) * D ^ (-(1 / 4) : ℝ)) = ℓ * M ^ (-(1 / 2) : ℝ) * D ^ (1 / 4 : ℝ) := by
  have e : √D * D ^ (-(1 / 4) : ℝ) = D ^ (1 / 4 : ℝ) := by rw [sqrt_eq_rpow, ← rpow_add hD]; norm_num
  rw [← e]; ring

end RTS.AccMainClass
