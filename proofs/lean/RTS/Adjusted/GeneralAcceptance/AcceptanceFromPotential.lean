import RTS.Adjusted.GeneralAcceptance.AcceptanceGeneralTargets

/-!
# The acceptance theorem in terms of the potential (paper: `thm:acceptance`)

The modules before this one describe a target by its potential `U`, its score `s` and the constants of `AccDefs.Smo`. Here the target is given by the potential `L`
alone, as in the paper: `L` has three continuous derivatives, `e^{-L}` is integrable, the operator norm of the Hessian is at most `M`, and the Hessian has the Lipschitz
constant `N` in the Frobenius norm. The Hessian is the derivative of the gradient, and the score is minus the gradient.

* `of_potential`: these assumptions give `AccDefs.Smo`.
* `acceptance`: both parts of the theorem, with the constants and in the notation of the paper.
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

/-- **The acceptance rate on general targets, as in the paper.** Let `D ≥ 2`, and let a trajectory of `K` DKD steps of arc `h` with the exact kick start from the
stationary law.
(i) If `M h² ≤ √D/80`, the rejection rate is at most `(5 M^{3/2} + N)/2 · K h³/D`.
(ii) If `h_⊥ = h/√D = ℓ M^{-1/2} D^{-1/4}` with `ℓ ≤ 1/9` and `K ≤ ϑ D^{1/4}/ℓ`, then `√M K h_⊥ ≤ ϑ`, and the rejection rate is at most
`(5 + N M^{-3/2})/2 · ϑ ℓ²`. -/
theorem acceptance (hD : 2 ≤ Module.finrank ℝ E) (C3 : ContDiff ℝ 3 L) (int : Integrable fun x => exp (-L x)) (M0 : 0 < M) (N0 : 0 ≤ N)
    (hM : ∀ x, ‖fderiv ℝ (gradient L) x‖ ≤ M) (hN : ∀ x y, √(fro (fderiv ℝ (gradient L) x - fderiv ℝ (gradient L) y)) ≤ N * ‖x - y‖) :
    (∀ (h : ℝ) (K : ℕ), 0 ≤ h → M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E) →
      1 - pacc L (fun x => -gradient L x) h K ≤ (5 * M ^ (3 / 2 : ℝ) + N) / 2 * (K * h ^ 3 / Module.finrank ℝ E)) ∧
    ∀ (ℓ ϑ hp : ℝ) (K : ℕ), 0 < ℓ → ℓ ≤ 1 / 9 → hp = ℓ * M ^ (-(1 / 2) : ℝ) * (Module.finrank ℝ E : ℝ) ^ (-(1 / 4) : ℝ) →
      (K : ℝ) ≤ ϑ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ →
      √M * (K * hp) ≤ ϑ ∧ 1 - pacc L (fun x => -gradient L x) (√(Module.finrank ℝ E) * hp) K ≤ 1 / 2 * (5 + N * M ^ (-(3 / 2) : ℝ)) * ϑ * ℓ ^ 2 := by
  have T := of_potential C3 int M0 N0 hM hN
  have D0 := AccMain.dim_pos hD
  refine ⟨fun h K h0 small => (AccMain.main T hD h0 small K).trans (le_of_eq (by ring)), fun ℓ ϑ hp K l0 l1 e hK => ?_⟩
  have hh := arc_eq (M := M) (ℓ := ℓ) D0
  rw [← e] at hh
  refine ⟨?_, (AccMain.length T hD l0 l1 hh hK).trans (le_of_eq (by ring))⟩
  have n := AccMainRun.number_of M0 D0 l0 hh hK
  have m0 : 0 < √M := sqrt_pos.mpr M0
  have d0 : 0 < √(Module.finrank ℝ E : ℝ) := sqrt_pos.mpr D0
  rw [sqrt_div D0.le, mul_div_assoc', le_div_iff₀ m0] at n
  refine le_of_mul_le_mul_right ?_ d0
  calc √M * (K * hp) * √(Module.finrank ℝ E) = K * (√(Module.finrank ℝ E) * hp) * √M := by ring
    _ ≤ _ := n

end RTS.AccMainClass
