import RTS.Models.Posteriors.LossFunctions
import RTS.Models.Posteriors.NormalPriorBlocks

/-!
# Posteriors: the potential `c + ∑ s, ℓ s (η s x) + R x`

`η s x` is the output of a statistical model for the data point `s` if the parameters are `x`, `ℓ s` is the loss of this data point, and
`R` is the potential of the prior. The output may be a linear predictor or the output of a network. These two lemmas are used for all models.
* `post_sm`: the potential, and the loss of every single data point, are smooth and slow relative to the potential.
* `descent`: the change of the data part along a vector field that multiplies all outputs by about the same number.
-/

open Real Finset Filter Topology
open scoped ContDiff

namespace RTS.MdlNetPost

open MdlNetBase MdlNetLoss MdlNetPrior

variable {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype S]
  {ℓ : S → H → ℝ} {η : S → E → H} {R : E → ℝ} {c : ℝ}

/-- **Posteriors are slow relative to themselves**, and so is the loss of every single data point. -/
theorem post_sm (hℓ : ∀ s, Loss (ℓ s)) (c0 : 0 ≤ c) (R0 : ∀ x, 0 ≤ R x)
    (hη : ∀ s, Sm (fun x => c + ∑ s, ℓ s (η s x) + R x) (η s)) (hR : Sm (fun x => c + ∑ s, ℓ s (η s x) + R x) R) :
    (∀ s, Sm (fun x => c + ∑ s, ℓ s (η s x) + R x) fun x => ℓ s (η s x)) ∧
      Sm (fun x => c + ∑ s, ℓ s (η s x) + R x) fun x => c + ∑ s, ℓ s (η s x) + R x := by
  have d0 : ∀ x, 0 ≤ ∑ s, ℓ s (η s x) := fun x => sum_nonneg fun s _ => (hℓ s).nonneg _
  have hV : ∀ x, 0 ≤ c + ∑ s, ℓ s (η s x) + R x := fun x => by linarith [d0 x, R0 x]
  have h1 : ∀ s, Sm (fun x => c + ∑ s, ℓ s (η s x) + R x) fun x => ℓ s (η s x) := fun s =>
    (hℓ s).sm hV (hη s) fun x => by
      have h2 : ℓ s (η s x) ≤ ∑ s, ℓ s (η s x) :=
        single_le_sum (f := fun s => ℓ s (η s x)) (fun s _ => (hℓ s).nonneg _) (mem_univ s)
      linarith [R0 x]
  exact ⟨h1, ((Sm.const hV c).add (Sm.sum univ hV fun s _ => h1 s)).add hR⟩

/-- **Descent of the data part.** Let `d s` be the derivative of the output for the data point `s` along `w`. If every `d s` differs from
`a` times the output by at most `δ`, the data part increases along `w` at least at the rate `(a - δ) ∑ s, |Dℓ s| - a C`. The constant `C`
depends on the losses only. -/
theorem descent (hℓ : ∀ s, Loss (ℓ s)) (dη : ∀ s, Differentiable ℝ (η s)) (c : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x w : E) (d : S → H) (a δ : ℝ), 0 ≤ a → (∀ s, HasDerivAt (fun t : ℝ => η s (x + t • w)) (d s) 0) →
      (∀ s, ‖d s - a • η s x‖ ≤ δ) →
      (a - δ) * ∑ s, ‖fderiv ℝ (ℓ s) (η s x)‖ - a * C ≤ fderiv ℝ (fun x => c + ∑ s, ℓ s (η s x)) x w := by
  choose C hC using fun s => (hℓ s).inward
  refine ⟨∑ s, |C s|, sum_nonneg fun _ _ => abs_nonneg _, fun x w d a δ ha hd hδ => ?_⟩
  have dℓ : ∀ s, Differentiable ℝ (ℓ s) := fun s => (hℓ s).smooth.differentiable (by simp)
  have e : fderiv ℝ (fun x => c + ∑ s, ℓ s (η s x)) x w = ∑ s, fderiv ℝ (ℓ s) (η s x) (d s) := by
    refine fderiv_of_line (((Differentiable.fun_sum fun s _ => (dℓ s).comp (dη s)).const_add c) x)
      ((HasDerivAt.fun_sum fun s _ => ?_).const_add c)
    have h1 : HasFDerivAt (ℓ s) (fderiv ℝ (ℓ s) (η s x)) (η s (x + (0 : ℝ) • w)) := by
      rw [zero_smul, add_zero]; exact (dℓ s _).hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => η s (x + t • w)) 0 h1 (hd s)
  rw [e, mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun s _ => ?_
  have e1 : fderiv ℝ (ℓ s) (η s x) (d s) =
      a * fderiv ℝ (ℓ s) (η s x) (η s x) + fderiv ℝ (ℓ s) (η s x) (d s - a • η s x) := by
    rw [map_sub, map_smul, smul_eq_mul]; ring
  have h1 := mul_le_mul_of_nonneg_left (hC s (η s x)) ha
  have h2 := ((fderiv ℝ (ℓ s) (η s x)).le_opNorm (d s - a • η s x)).trans (mul_le_mul_of_nonneg_left (hδ s) (norm_nonneg _))
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self (C s)) ha
  rw [norm_eq_abs] at h2
  rw [e1]
  linarith [neg_le_of_abs_le h2]

end RTS.MdlNetPost
