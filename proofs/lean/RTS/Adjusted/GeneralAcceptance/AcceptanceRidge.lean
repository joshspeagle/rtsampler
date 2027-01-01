import RTS.Adjusted.GeneralAcceptance.FrobeniusNorm

/-!
# Ridge functions: derivatives of the potential (paper: `thm:test`, examples)

The potentials are `U(x) = x·Px/2 + ∑ₙ ψₙ(aₙ·x)` with a symmetric matrix `P`, vectors `aₙ` and functions `ψₙ` of one variable. They contain normal laws (no
function `ψₙ`), laws with independent coordinates (`P = 0`, the `aₙ` are an orthonormal basis) and the posteriors of generalized linear models with a normal
prior (`P` is the precision of the prior, the `aₙ` are the features). `RidgeLinearTerm` adds a linear term and applies the acceptance theorem.

* `grad`, `has_hes`, `smooth`: the gradient, the Hessian and the smoothness.
* `comb_sq`, `len_le`: with `∑ₙ (aₙ·x)² ≤ Λ |x|²` the combination `∑ₙ βₙ aₙ` has at most the squared length `Λ ∑ₙ βₙ²`, and every `aₙ` at most the length `√Λ`.
  The vectors do not have to be orthogonal, and their number does not enter.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RTS.AccExRidge

open AccDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]

/-- The potential `x·Px/2 + ∑ₙ ψₙ(aₙ·x)`. -/
noncomputable def pot (P : E →L[ℝ] E) (a : ι → E) (ψ : ι → ℝ → ℝ) (x : E) : ℝ := ⟪P x, x⟫ / 2 + ∑ n, ψ n ⟪a n, x⟫

/-- Its score, the negative gradient. -/
noncomputable def sco (P : E →L[ℝ] E) (a : ι → E) (ψ : ι → ℝ → ℝ) (x : E) : E := -(P x + ∑ n, deriv (ψ n) ⟪a n, x⟫ • a n)

/-- A linear combination of the vectors `aₙ` in terms of the largest eigenvalue `Λ` of `∑ₙ aₙ aₙᵀ`. -/
theorem comb_sq {a : ι → E} {Λ : ℝ} (Λ0 : 0 ≤ Λ) (frame : ∀ x, ∑ n, ⟪a n, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2) (β : ι → ℝ) :
    ‖∑ n, β n • a n‖ ^ 2 ≤ Λ * ∑ n, β n ^ 2 := by
  obtain ⟨v, hv⟩ : ∃ v, v = ∑ n, β n • a n := ⟨_, rfl⟩
  have S0 : 0 ≤ ∑ n, β n ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have e : ‖v‖ ^ 2 = ∑ n, β n * ⟪a n, v⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [hv]
    rw [sum_inner]
    exact Finset.sum_congr rfl fun n _ => real_inner_smul_left _ _ _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ β fun n => ⟪a n, v⟫
  rw [← e] at cs
  rw [← hv]
  have h : (‖v‖ ^ 2) * ‖v‖ ^ 2 ≤ (Λ * ∑ n, β n ^ 2) * ‖v‖ ^ 2 := by
    calc (‖v‖ ^ 2) * ‖v‖ ^ 2 = (‖v‖ ^ 2) ^ 2 := by ring
      _ ≤ (∑ n, β n ^ 2) * ∑ n, ⟪a n, v⟫ ^ 2 := cs
      _ ≤ (∑ n, β n ^ 2) * (Λ * ‖v‖ ^ 2) := by gcongr; exact frame v
      _ = _ := by ring
  rcases (sq_nonneg ‖v‖).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_right h h0

/-- Each vector has at most the length `√Λ`. -/
theorem len_le {a : ι → E} {Λ : ℝ} (Λ0 : 0 ≤ Λ) (frame : ∀ x, ∑ n, ⟪a n, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2) (n : ι) : ‖a n‖ ≤ √Λ := by
  refine le_sqrt_of_sq_le ?_
  rcases (norm_nonneg (a n)).eq_or_lt with h | h
  · rw [← h]; simpa using Λ0
  · have h1 : ⟪a n, a n⟫ ^ 2 ≤ ∑ k, ⟪a k, a n⟫ ^ 2 := Finset.single_le_sum (f := fun k => ⟪a k, a n⟫ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ n)
    rw [real_inner_self_eq_norm_sq] at h1
    have h2 : ‖a n‖ ^ 2 * ‖a n‖ ^ 2 ≤ Λ * ‖a n‖ ^ 2 := by have := h1.trans (frame (a n)); nlinarith
    exact le_of_mul_le_mul_right h2 (by positivity)

/-- `M^{3/2} = (√M)³`. -/
theorem pow_eq {M : ℝ} (M0 : 0 ≤ M) : M ^ (3 / 2 : ℝ) = √M ^ 3 := by
  rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul M0]; norm_num

/-- A function of one variable whose derivative is bounded by `C` has the Lipschitz constant `C`. -/
theorem lip_of {f f' : ℝ → ℝ} {C : ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (b : ∀ t, |f' t| ≤ C) (s t : ℝ) : |f t - f s| ≤ C * |t - s| := by
  simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := C) (x := s) (y := t)
    (fun t _ => (hf t).hasDerivWithinAt) (fun t _ => b t) (Set.mem_univ _) (Set.mem_univ _)

/-- Three derivatives in a row are the iterated derivatives. -/
theorem iter {f f₁ f₂ f₃ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f₁ t) t) (h2 : ∀ t, HasDerivAt f₁ (f₂ t) t) (h3 : ∀ t, HasDerivAt f₂ (f₃ t) t) :
    deriv f = f₁ ∧ iteratedDeriv 2 f = f₂ ∧ iteratedDeriv 3 f = f₃ := by
  have e1 : deriv f = f₁ := funext fun t => (h1 t).deriv
  have e2 : deriv f₁ = f₂ := funext fun t => (h2 t).deriv
  have e3 : deriv f₂ = f₃ := funext fun t => (h3 t).deriv
  refine ⟨e1, ?_, ?_⟩
  · rw [iteratedDeriv_succ, iteratedDeriv_one, e1, e2]
  · rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, e1, e2, e3]

/-- A function with three derivatives, the last one continuous. -/
theorem smooth_of {f f₁ f₂ f₃ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f₁ t) t) (h2 : ∀ t, HasDerivAt f₁ (f₂ t) t) (h3 : ∀ t, HasDerivAt f₂ (f₃ t) t)
    (c : Continuous f₃) : ContDiff ℝ 3 f := by
  have e1 : deriv f = f₁ := funext fun t => (h1 t).deriv
  have e2 : deriv f₁ = f₂ := funext fun t => (h2 t).deriv
  have e3 : deriv f₂ = f₃ := funext fun t => (h3 t).deriv
  have s2 : ContDiff ℝ 1 f₂ := contDiff_one_iff_deriv.mpr ⟨fun t => (h3 t).differentiableAt, by rwa [e3]⟩
  have s1 : ContDiff ℝ (1 + 1) f₁ := contDiff_succ_iff_deriv.mpr ⟨fun t => (h2 t).differentiableAt, by simp, by rwa [e2]⟩
  have s0 : ContDiff ℝ (1 + 1 + 1) f := contDiff_succ_iff_deriv.mpr ⟨fun t => (h1 t).differentiableAt, by simp, by rwa [e1]⟩
  exact s0.of_le (by norm_num)

section Deriv

variable {P : E →L[ℝ] E} {a : ι → E} {ψ : ι → ℝ → ℝ}

theorem deriv_smooth (C3 : ∀ n, ContDiff ℝ 3 (ψ n)) (n : ι) : ContDiff ℝ 2 (deriv (ψ n)) := by
  have h : ContDiff ℝ (2 + 1) (ψ n) := (C3 n).of_le (by norm_num)
  exact (contDiff_succ_iff_deriv.mp h).2.2

theorem has1 (C3 : ∀ n, ContDiff ℝ 3 (ψ n)) (n : ι) (t : ℝ) : HasDerivAt (ψ n) (deriv (ψ n) t) t :=
  (((C3 n).differentiable (by norm_num)) t).hasDerivAt

theorem has2 (C3 : ∀ n, ContDiff ℝ 3 (ψ n)) (n : ι) (t : ℝ) : HasDerivAt (deriv (ψ n)) (iteratedDeriv 2 (ψ n) t) t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (((deriv_smooth C3 n).differentiable (by norm_num)) t).hasDerivAt

theorem has3 (C3 : ∀ n, ContDiff ℝ 3 (ψ n)) (n : ι) (t : ℝ) : HasDerivAt (iteratedDeriv 2 (ψ n)) (iteratedDeriv 3 (ψ n) t) t := by
  have h : ContDiff ℝ 1 (iteratedDeriv 2 (ψ n)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have h : ContDiff ℝ (1 + 1) (deriv (ψ n)) := (deriv_smooth C3 n).of_le (by norm_num)
    exact (contDiff_succ_iff_deriv.mp h).2.2
  rw [iteratedDeriv_succ (n := 2)]
  exact ((h.differentiable (by norm_num)) t).hasDerivAt

/-- The gradient of the potential. -/
theorem grad [CompleteSpace E] (sym : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (C3 : ∀ n, ContDiff ℝ 3 (ψ n)) (x : E) :
    HasGradientAt (pot P a ψ) (-(sco P a ψ x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun x => ⟪P x, x⟫ / 2) (innerSL ℝ (P x)) x := by
    have h := ((P.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)).mul_const (1 / 2 : ℝ)
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
    · ext w
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.id_apply, id,
        innerSL_apply_apply, smul_eq_mul]
      rw [sym w x, real_inner_comm w (P x)]; ring
    · simp only [id]; ring
  have h2 : ∀ n, HasFDerivAt (fun x => ψ n ⟪a n, x⟫) (deriv (ψ n) ⟪a n, x⟫ • innerSL ℝ (a n)) x := fun n =>
    (has1 C3 n _).comp_hasFDerivAt x (innerSL ℝ (a n)).hasFDerivAt
  refine (h1.add (HasFDerivAt.fun_sum fun n _ => h2 n)).congr_fderiv ?_
  ext w
  simp [sco, inner_add_left, sum_inner, real_inner_smul_left]

/-- The Hessian of the potential. -/
noncomputable def hes (P : E →L[ℝ] E) (a : ι → E) (ψ : ι → ℝ → ℝ) (x : E) : E →L[ℝ] E :=
  P + ∑ n, iteratedDeriv 2 (ψ n) ⟪a n, x⟫ • (innerSL ℝ (a n)).smulRight (a n)

theorem has_hes (C3 : ∀ n, ContDiff ℝ 3 (ψ n)) (x : E) : HasFDerivAt (sco P a ψ) (-hes P a ψ x) x := by
  have h2 : ∀ n, HasFDerivAt (fun x => deriv (ψ n) ⟪a n, x⟫ • a n) (iteratedDeriv 2 (ψ n) ⟪a n, x⟫ • (innerSL ℝ (a n)).smulRight (a n)) x := fun n => by
    refine (((has2 C3 n _).comp_hasFDerivAt x (innerSL ℝ (a n)).hasFDerivAt).smul_const (a n)).congr_fderiv ?_
    ext w; simp [smul_smul]
  exact (P.hasFDerivAt.add (HasFDerivAt.fun_sum fun n _ => h2 n)).neg

theorem smooth (C3 : ∀ n, ContDiff ℝ 3 (ψ n)) : ContDiff ℝ 2 (sco P a ψ) :=
  (P.contDiff.add (ContDiff.sum fun n _ => ((deriv_smooth C3 n).comp (innerSL ℝ (a n)).contDiff).smul contDiff_const)).neg

end Deriv

end RTS.AccExRidge
