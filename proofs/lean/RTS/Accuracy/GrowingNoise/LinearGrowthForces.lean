import RTS.Accuracy.GrowingNoise.ClippedGlm

/-!
# Fields with bounded derivatives from the first on (paper: `thm:minibatch`)

The class `ChainBounds.Force` contains affine fields and the terms `p ⟪a, x⟫ • a` of a generalized linear model, and it is
closed under sums and multiples.
-/

open Real Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.GrowForce

open ChainBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → E} {M : ℕ → ℝ}

theorem force_ridge {p : ℝ → ℝ} (hp : Force p M) (a : E) : Force (fun x => p ⟪a, x⟫ • a) fun k => ‖a‖ * (M k * ‖a‖ ^ k) := by
  have e : (fun x => p ⟪a, x⟫ • a) = ContinuousLinearMap.toSpanSingleton ℝ a ∘ (p ∘ innerSL ℝ a) := by
    funext x; simp
  have s : ContDiff ℝ ∞ (p ∘ innerSL ℝ a) := hp.smooth.comp (innerSL ℝ a).contDiff
  refine ⟨by rw [e]; exact (ContinuousLinearMap.contDiff _).comp s, fun k hk x => ?_⟩
  rw [e]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ (N := ∞) s.contDiffAt (by exact_mod_cast le_top)).trans ?_
  rw [ContinuousLinearMap.norm_toSpanSingleton]
  gcongr
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right (innerSL ℝ a) hp.smooth x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin, innerSL_apply_norm]
  gcongr
  exact hp.bound k hk _

theorem force_smul (hf : Force f M) (c : ℝ) : Force (fun x => c • f x) fun k => |c| * M k := by
  have e : (fun x => c • f x) = (c • ContinuousLinearMap.id ℝ E) ∘ f := by funext x; simp
  refine ⟨hf.smooth.const_smul c, fun k hk x => ?_⟩
  rw [e]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left _ (N := ∞) hf.smooth.contDiffAt (by exact_mod_cast le_top)).trans ?_
  have n : ‖c • ContinuousLinearMap.id ℝ E‖ ≤ |c| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  exact mul_le_mul n (hf.bound k hk x) (norm_nonneg _) (abs_nonneg _)

theorem force_sum {ι : Type*} [Fintype ι] {f : ι → E → E} {M : ι → ℕ → ℝ} (hf : ∀ i, Force (f i) (M i)) :
    Force (fun x => ∑ i, f i x) fun k => ∑ i, M i k := by
  refine ⟨ContDiff.sum fun i _ => (hf i).smooth, fun k hk x => ?_⟩
  rw [iteratedFDeriv_fun_sum_apply fun i _ => ((hf i).smooth.of_le (by exact_mod_cast le_top)).contDiffAt]
  exact norm_sum_le_of_le _ fun i _ => (hf i).bound k hk x

theorem force_affine {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (L : F →L[ℝ] F) (b : F) :
    Force (fun x => L x + b) fun _ => ‖L‖ := by
  refine ⟨L.contDiff.add contDiff_const, fun k hk x => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have d : fderiv ℝ (fun x => L x + b) = fun _ => L := by
    funext y; rw [fderiv_add_const]; exact L.fderiv
  rw [← norm_iteratedFDeriv_fderiv, d]
  cases n with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ n => rw [iteratedFDeriv_succ_const]; simp

end RTS.GrowForce
