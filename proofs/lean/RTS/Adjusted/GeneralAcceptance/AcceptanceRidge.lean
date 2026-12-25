import RTS.Adjusted.GeneralAcceptance.FrobeniusNorm

/-!
# Ridge functions: a class of targets for the acceptance theorem (paper: `thm:acceptance`)

The potentials are `U(x) = x·Px/2 + ∑ₙ ψₙ(aₙ·x)` with a symmetric matrix `P`, vectors `aₙ` and functions `ψₙ` of one variable with bounded second
and third derivatives. The class contains normal laws (no function `ψₙ`), laws with independent coordinates (`P = 0`, the `aₙ` are an orthonormal
basis) and the posteriors of generalized linear models with a normal prior (`P` is the precision of the prior, the `aₙ` are the features).

`Ridge.smo`: with `‖P‖ ≤ λ`, `|ψₙ''| ≤ m₂`, `|ψₙ'''| ≤ m₃`, `|aₙ| ≤ A` and `∑ₙ (aₙ·x)² ≤ Λ |x|²` the target is in the class `Smo` with `M = λ + m₂ Λ`
and `N = m₃ Λ A`. The vectors do not have to be orthogonal, and their number does not enter. `len_le` shows that `A = √Λ` is always possible, and
then `N ≤ m₃ m₂^{-3/2} M^{3/2}` (`ratio`), so the ratio of the two constants depends on the functions `ψₙ` only.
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

/-- **The ratio of the two constants depends on the functions of one variable only**: `m₃ Λ A ≤ (m₃ / m₂^{3/2}) (λ + m₂ Λ)^{3/2}` for `A ≤ √Λ`. -/
theorem ratio {lam m₂ m₃ A Λ : ℝ} (l0 : 0 ≤ lam) (h2 : 0 < m₂) (h3 : 0 ≤ m₃) (Λ0 : 0 ≤ Λ) (hA : A ≤ √Λ) :
    m₃ * Λ * A ≤ m₃ / m₂ ^ (3 / 2 : ℝ) * (lam + m₂ * Λ) ^ (3 / 2 : ℝ) := by
  have e : (m₂ * Λ) ^ (3 / 2 : ℝ) = m₂ ^ (3 / 2 : ℝ) * (Λ * √Λ) := by
    rw [mul_rpow h2.le Λ0, pow_eq Λ0, pow_succ, sq_sqrt Λ0]
  have p : 0 < m₂ ^ (3 / 2 : ℝ) := rpow_pos_of_pos h2 _
  calc m₃ * Λ * A ≤ m₃ * Λ * √Λ := by gcongr
    _ = m₃ / m₂ ^ (3 / 2 : ℝ) * (m₂ * Λ) ^ (3 / 2 : ℝ) := by rw [e]; field_simp
    _ ≤ _ := by gcongr; linarith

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

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The class of ridge functions**, with the bound `lam` of the quadratic part, the bounds `m₂` and `m₃` of the second and third derivatives of the
functions `ψₙ`, the bound `A` of the lengths of the vectors `aₙ`, and the bound `Λ` of the eigenvalues of `∑ₙ aₙ aₙᵀ`. -/
structure Ridge (P : E →L[ℝ] E) (a : ι → E) (ψ : ι → ℝ → ℝ) (lam m₂ m₃ A Λ : ℝ) : Prop where
  sym : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫
  quad : ‖P‖ ≤ lam
  C3 : ∀ n, ContDiff ℝ 3 (ψ n)
  snd : ∀ n t, |iteratedDeriv 2 (ψ n) t| ≤ m₂
  thd : ∀ n t, |iteratedDeriv 3 (ψ n) t| ≤ m₃
  len : ∀ n, ‖a n‖ ≤ A
  frame : ∀ x, ∑ n, ⟪a n, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2
  m₂0 : 0 ≤ m₂
  m₃0 : 0 ≤ m₃
  A0 : 0 ≤ A
  Λ0 : 0 ≤ Λ
  pos : 0 < lam + m₂ * Λ
  int : Integrable fun x => exp (-pot P a ψ x)

variable {P : E →L[ℝ] E} {a : ι → E} {ψ : ι → ℝ → ℝ} {lam m₂ m₃ A Λ : ℝ}

/-- **Ridge functions are in the class of the acceptance theorem** with `M = λ + m₂ Λ` and `N = m₃ Λ A`. -/
theorem Ridge.smo (R : Ridge P a ψ lam m₂ m₃ A Λ) : Smo (pot P a ψ) (sco P a ψ) (lam + m₂ * Λ) (m₃ * Λ * A) where
  grad := grad R.sym R.C3
  C1 := (smooth R.C3).of_le (by norm_num)
  M0 := R.pos
  int := R.int
  C2 := smooth R.C3
  N0 := mul_nonneg (mul_nonneg R.m₃0 R.Λ0) R.A0
  lip x y := by
    have Λ0 := R.Λ0
    have m0 := R.m₂0
    have e : sco P a ψ x - sco P a ψ y = -(P (x - y) + ∑ n, (deriv (ψ n) ⟪a n, x⟫ - deriv (ψ n) ⟪a n, y⟫) • a n) := by
      simp only [sco, map_sub, sub_smul, Finset.sum_sub_distrib]; abel
    have h : ‖∑ n, (deriv (ψ n) ⟪a n, x⟫ - deriv (ψ n) ⟪a n, y⟫) • a n‖ ≤ m₂ * Λ * ‖x - y‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      calc _ ≤ Λ * ∑ n, (deriv (ψ n) ⟪a n, x⟫ - deriv (ψ n) ⟪a n, y⟫) ^ 2 := comb_sq Λ0 R.frame _
        _ ≤ Λ * ∑ n, m₂ ^ 2 * ⟪a n, x - y⟫ ^ 2 := by
            gcongr with n
            have h := lip_of (has2 R.C3 n) (R.snd n) ⟪a n, y⟫ ⟪a n, x⟫
            rw [← inner_sub_right] at h
            rw [← sq_abs, ← mul_pow, ← sq_abs (m₂ * _), abs_mul, abs_of_nonneg m0]
            gcongr
        _ ≤ Λ * (m₂ ^ 2 * (Λ * ‖x - y‖ ^ 2)) := by rw [← Finset.mul_sum]; gcongr; exact R.frame _
        _ = _ := by ring
    rw [e, norm_neg]
    calc _ ≤ ‖P (x - y)‖ + ‖∑ n, (deriv (ψ n) ⟪a n, x⟫ - deriv (ψ n) ⟪a n, y⟫) • a n‖ := norm_add_le _ _
      _ ≤ lam * ‖x - y‖ + m₂ * Λ * ‖x - y‖ := add_le_add (P.le_of_opNorm_le R.quad _) h
      _ = _ := by ring
  hes x y := by
    have Λ0 := R.Λ0
    have m0 := R.m₃0
    have A0 := R.A0
    rw [(has_hes R.C3 x).fderiv, (has_hes R.C3 y).fderiv]
    have e : ∀ w, (-hes P a ψ x - -hes P a ψ y) w =
        ∑ n, ((iteratedDeriv 2 (ψ n) ⟪a n, y⟫ - iteratedDeriv 2 (ψ n) ⟪a n, x⟫) * ⟪a n, w⟫) • a n := fun w => by
      simp only [hes, sub_apply, neg_apply, add_apply, _root_.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul,
        sub_mul, sub_smul, Finset.sum_sub_distrib]
      abel
    have c : ∀ n, (iteratedDeriv 2 (ψ n) ⟪a n, y⟫ - iteratedDeriv 2 (ψ n) ⟪a n, x⟫) ^ 2 ≤ m₃ ^ 2 * ⟪a n, x - y⟫ ^ 2 := fun n => by
      have h := lip_of (has3 R.C3 n) (R.thd n) ⟪a n, y⟫ ⟪a n, x⟫
      rw [← inner_sub_right, abs_sub_comm] at h
      rw [← sq_abs, ← mul_pow, ← sq_abs (m₃ * _), abs_mul, abs_of_nonneg m0]
      gcongr
    calc fro (-hes P a ψ x - -hes P a ψ y)
        ≤ ∑ i, Λ * ∑ n, ((iteratedDeriv 2 (ψ n) ⟪a n, y⟫ - iteratedDeriv 2 (ψ n) ⟪a n, x⟫) * ⟪a n, stdOrthonormalBasis ℝ E i⟫) ^ 2 := by
          unfold fro
          gcongr with i
          rw [e]; exact comb_sq Λ0 R.frame _
      _ = Λ * ∑ n, (iteratedDeriv 2 (ψ n) ⟪a n, y⟫ - iteratedDeriv 2 (ψ n) ⟪a n, x⟫) ^ 2 * ‖a n‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left (a n), Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.norm_eq_abs, sq_abs]
      _ ≤ Λ * ∑ n, m₃ ^ 2 * ⟪a n, x - y⟫ ^ 2 * A ^ 2 := by gcongr with n; exacts [c n, R.len n]
      _ = Λ * (m₃ ^ 2 * A ^ 2 * ∑ n, ⟪a n, x - y⟫ ^ 2) := by
          congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
      _ ≤ Λ * (m₃ ^ 2 * A ^ 2 * (Λ * ‖x - y‖ ^ 2)) := by gcongr; exact R.frame _
      _ = _ := by ring

end RTS.AccExRidge
