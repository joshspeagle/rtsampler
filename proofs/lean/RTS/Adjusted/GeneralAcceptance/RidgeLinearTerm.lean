import RTS.Adjusted.GeneralAcceptance.AcceptanceGeneralTargets
import RTS.Adjusted.GeneralAcceptance.AcceptanceRidge
import RTS.Bias.RadialTargets.RegularTargets

/-!
# Ridge functions with a linear term (paper on constant-speed samplers, online appendix, `thm:s-test`(iii))

The potentials are `L(x) = x·Px/2 + b·x + ∑ₙ ψₙ(aₙ·x)` with a symmetric matrix `P`, vectors `b, aₙ` and functions `ψₙ` with `|ψₙ''| ≤ m₂` and `|ψₙ'''| ≤ m₃`. The
module `AcceptanceRidge` has the derivatives for `b = 0`. The linear term changes the score by a constant and does not change the Hessian.

* `Target.smo`: with `∑ₙ (aₙ·x)² ≤ Λ |x|²` the target is in the class of the acceptance theorem, with `M = ‖P‖ + m₂ Λ` and `M_F = m₃ Λ^{3/2}`. That `M > 0` follows from
  the integrability of `e^{-L}` (`bound_pos`).
* `rejection`: a trajectory of `K` steps is rejected with a probability of at most `(5 M^{3/2} + M_F) √D K h³ / 2` if `M h² ≤ D^{-1/2}/80`.
* `ratio_le`: `M_F ≤ m₃ (M/m₂)^{3/2}`.
* `prior`: the class contains the targets with a positive definite `P`, any `b` and nonnegative `ψₙ`, such as a logistic regression with a normal prior whose mean is not zero.
-/

open MeasureTheory Measure Real
open scoped RealInnerProductSpace

namespace RTS.RidgeLinearTerm

open AccDefs AccExRidge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*} [Fintype ι]
  {P : E →L[ℝ] E} {b : E} {a : ι → E} {ψ : ι → ℝ → ℝ} {m₂ m₃ Λ : ℝ}

/-- The potential `x·Px/2 + b·x + ∑ₙ ψₙ(aₙ·x)`. -/
noncomputable def potential (P : E →L[ℝ] E) (b : E) (a : ι → E) (ψ : ι → ℝ → ℝ) (x : E) : ℝ := ⟪P x, x⟫ / 2 + ⟪b, x⟫ + ∑ n, ψ n ⟪a n, x⟫

/-- Its score, the negative gradient `-(P x + b + ∑ₙ ψₙ'(aₙ·x) aₙ)`. -/
noncomputable def scoreAt (P : E →L[ℝ] E) (b : E) (a : ι → E) (ψ : ι → ℝ → ℝ) (x : E) : E := sco P a ψ x - b

theorem gradient_at [CompleteSpace E] (sym : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (C3 : ∀ n, ContDiff ℝ 3 (ψ n)) (x : E) :
    HasGradientAt (potential P b a ψ) (-(scoreAt P b a ψ x)) x := by
  have h1 := (grad (a := a) sym C3 x).hasFDerivAt
  have h2 : HasFDerivAt (fun y : E => ⟪b, y⟫) (innerSL ℝ b) x := (innerSL ℝ b).hasFDerivAt
  have key : (InnerProductSpace.toDual ℝ E) (-(sco P a ψ x)) + innerSL ℝ b = (InnerProductSpace.toDual ℝ E) (-(scoreAt P b a ψ x)) := by
    ext w
    change ⟪-(sco P a ψ x), w⟫ + ⟪b, w⟫ = ⟪-(sco P a ψ x - b), w⟫
    rw [neg_sub, inner_sub_left, inner_neg_left]; ring
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((h1.add h2).congr_fderiv key).congr_of_eventuallyEq (.of_forall fun y => ?_)
  simp only [potential, pot, Pi.add_apply]; ring

theorem score_deriv (C3 : ∀ n, ContDiff ℝ 3 (ψ n)) (x : E) : HasFDerivAt (scoreAt P b a ψ) (-hes P a ψ x) x := (has_hes C3 x).sub_const b

theorem score_smooth (C3 : ∀ n, ContDiff ℝ 3 (ψ n)) : ContDiff ℝ 2 (scoreAt P b a ψ) := (smooth C3).sub contDiff_const

/-- The score has the Lipschitz constant `‖P‖ + m₂ Λ`. -/
theorem score_lip (C3 : ∀ n, ContDiff ℝ 3 (ψ n)) (snd : ∀ n t, |iteratedDeriv 2 (ψ n) t| ≤ m₂) (frame : ∀ x, ∑ n, ⟪a n, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2)
    (m0 : 0 ≤ m₂) (Λ0 : 0 ≤ Λ) (x y : E) : ‖scoreAt P b a ψ x - scoreAt P b a ψ y‖ ≤ (‖P‖ + m₂ * Λ) * ‖x - y‖ := by
  have e : scoreAt P b a ψ x - scoreAt P b a ψ y = -(P (x - y) + ∑ n, (deriv (ψ n) ⟪a n, x⟫ - deriv (ψ n) ⟪a n, y⟫) • a n) := by
    simp only [scoreAt, sco, map_sub, sub_smul, Finset.sum_sub_distrib]; abel
  have h : ‖∑ n, (deriv (ψ n) ⟪a n, x⟫ - deriv (ψ n) ⟪a n, y⟫) • a n‖ ≤ m₂ * Λ * ‖x - y‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc _ ≤ Λ * ∑ n, (deriv (ψ n) ⟪a n, x⟫ - deriv (ψ n) ⟪a n, y⟫) ^ 2 := comb_sq Λ0 frame _
      _ ≤ Λ * ∑ n, m₂ ^ 2 * ⟪a n, x - y⟫ ^ 2 := by
          gcongr with n
          have h := lip_of (has2 C3 n) (snd n) ⟪a n, y⟫ ⟪a n, x⟫
          rw [← inner_sub_right] at h
          rw [← sq_abs, ← mul_pow, ← sq_abs (m₂ * _), abs_mul, abs_of_nonneg m0]
          gcongr
      _ ≤ Λ * (m₂ ^ 2 * (Λ * ‖x - y‖ ^ 2)) := by rw [← Finset.mul_sum]; gcongr; exact frame _
      _ = _ := by ring
  rw [e, norm_neg]
  calc _ ≤ ‖P (x - y)‖ + ‖∑ n, (deriv (ψ n) ⟪a n, x⟫ - deriv (ψ n) ⟪a n, y⟫) • a n‖ := norm_add_le _ _
    _ ≤ ‖P‖ * ‖x - y‖ + m₂ * Λ * ‖x - y‖ := add_le_add (P.le_opNorm _) h
    _ = _ := by ring

variable [FiniteDimensional ℝ E]

/-- The Hessian has the Lipschitz constant `m₃ Λ^{3/2}` in the Frobenius norm. -/
theorem hessian_lip (C3 : ∀ n, ContDiff ℝ 3 (ψ n)) (thd : ∀ n t, |iteratedDeriv 3 (ψ n) t| ≤ m₃) (frame : ∀ x, ∑ n, ⟪a n, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2)
    (m0 : 0 ≤ m₃) (Λ0 : 0 ≤ Λ) (x y : E) :
    fro (fderiv ℝ (scoreAt P b a ψ) x - fderiv ℝ (scoreAt P b a ψ) y) ≤ (m₃ * Λ ^ (3 / 2 : ℝ) * ‖x - y‖) ^ 2 := by
  rw [(score_deriv C3 x).fderiv, (score_deriv C3 y).fderiv]
  have e : ∀ w, (-hes P a ψ x - -hes P a ψ y) w = ∑ n, ((iteratedDeriv 2 (ψ n) ⟪a n, y⟫ - iteratedDeriv 2 (ψ n) ⟪a n, x⟫) * ⟪a n, w⟫) • a n := fun w => by
    simp only [hes, _root_.sub_apply, _root_.neg_apply, _root_.add_apply, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul,
      sub_mul, sub_smul, Finset.sum_sub_distrib]
    abel
  have c : ∀ n, (iteratedDeriv 2 (ψ n) ⟪a n, y⟫ - iteratedDeriv 2 (ψ n) ⟪a n, x⟫) ^ 2 ≤ m₃ ^ 2 * ⟪a n, x - y⟫ ^ 2 := fun n => by
    have h := lip_of (has3 C3 n) (thd n) ⟪a n, y⟫ ⟪a n, x⟫
    rw [← inner_sub_right, abs_sub_comm] at h
    rw [← sq_abs, ← mul_pow, ← sq_abs (m₃ * _), abs_mul, abs_of_nonneg m0]
    gcongr
  have p : (Λ ^ (3 / 2 : ℝ)) ^ 2 = Λ ^ 2 * √Λ ^ 2 := by
    rw [pow_eq Λ0]
    calc (√Λ ^ 3) ^ 2 = (√Λ ^ 2) ^ 2 * √Λ ^ 2 := by ring
      _ = _ := by rw [sq_sqrt Λ0]
  calc fro (-hes P a ψ x - -hes P a ψ y)
      ≤ ∑ i, Λ * ∑ n, ((iteratedDeriv 2 (ψ n) ⟪a n, y⟫ - iteratedDeriv 2 (ψ n) ⟪a n, x⟫) * ⟪a n, stdOrthonormalBasis ℝ E i⟫) ^ 2 := by
        unfold fro
        gcongr with i
        rw [e]; exact comb_sq Λ0 frame _
    _ = Λ * ∑ n, (iteratedDeriv 2 (ψ n) ⟪a n, y⟫ - iteratedDeriv 2 (ψ n) ⟪a n, x⟫) ^ 2 * ‖a n‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left (a n), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [mul_pow, Real.norm_eq_abs, sq_abs]
    _ ≤ Λ * ∑ n, m₃ ^ 2 * ⟪a n, x - y⟫ ^ 2 * √Λ ^ 2 := by gcongr with n; exacts [c n, len_le Λ0 frame n]
    _ = Λ * (m₃ ^ 2 * √Λ ^ 2 * ∑ n, ⟪a n, x - y⟫ ^ 2) := by
        congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    _ ≤ Λ * (m₃ ^ 2 * √Λ ^ 2 * (Λ * ‖x - y‖ ^ 2)) := by gcongr; exact frame _
    _ = m₃ ^ 2 * (Λ ^ 2 * √Λ ^ 2) * ‖x - y‖ ^ 2 := by ring
    _ = _ := by rw [← p]; ring

variable [MeasurableSpace E] [BorelSpace E]

/-- **A bound `M` of the Hessian of an integrable target is positive.** With `M = 0` the function `L` would be affine, and `e^{-L}` is not integrable then. -/
theorem bound_pos [Nontrivial E] {U : E → ℝ} {s : E → E} {M : ℝ} (hM : 0 ≤ M) (gU : ∀ x, HasGradientAt U (-(s x)) x)
    (lip : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) (int : Integrable fun x => exp (-U x)) : 0 < M := by
  rcases hM.eq_or_lt with h | h
  · exfalso
    have c : ∀ x, s x = s 0 := fun x => by
      have := lip x 0
      rw [← h, zero_mul] at this
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    have e : ∀ x, U x = U 0 - ⟪s 0, x⟫ := fun x => by
      have d : ∀ y, HasFDerivAt (fun y => U y + ⟪s 0, y⟫) (0 : E →L[ℝ] ℝ) y := fun y => by
        have h1 := (gU y).hasFDerivAt
        rw [c y] at h1
        have h2 : HasFDerivAt (fun y : E => ⟪s 0, y⟫) (innerSL ℝ (s 0)) y := (innerSL ℝ (s 0)).hasFDerivAt
        refine (h1.add h2).congr_fderiv ?_
        ext w
        change ⟪-(s 0), w⟫ + ⟪s 0, w⟫ = 0
        rw [inner_neg_left]; ring
      have k := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := fun y => U y + ⟪s 0, y⟫) (fun y => (d y).differentiableAt) (fun y => (d y).fderiv) x 0
      simp only [inner_zero_right, add_zero] at k
      linarith
    have i1 : Integrable fun x : E => exp ⟪s 0, x⟫ := by
      refine (int.const_mul (exp (U 0))).congr (.of_forall fun x => ?_)
      simp only
      rw [e x, ← exp_add]; congr 1; ring
    have i2 : Integrable fun x : E => exp (-⟪s 0, x⟫) := by simpa only [inner_neg_right] using i1.comp_neg
    have i3 : Integrable fun _ : E => (1 : ℝ) := by
      refine (i1.add i2).mono' aestronglyMeasurable_const (.of_forall fun x => ?_)
      have h1 := add_one_le_exp ⟪s 0, x⟫
      have h2 := add_one_le_exp (-⟪s 0, x⟫)
      simp only [norm_one, Pi.add_apply]; linarith
    have nc : NoncompactSpace E := NormedSpace.noncompactSpace ℝ E
    have top : (volume : Measure E) Set.univ = ⊤ := measure_univ_of_isAddLeftInvariant _
    rcases integrable_const_iff.mp i3 with h | h
    · exact one_ne_zero h
    · exact absurd top (measure_ne_top _ _)
  · exact h

/-- **The class of targets** of the statement. -/
structure Target (P : E →L[ℝ] E) (b : E) (a : ι → E) (ψ : ι → ℝ → ℝ) (m₂ m₃ Λ : ℝ) : Prop where
  sym : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫
  C3 : ∀ n, ContDiff ℝ 3 (ψ n)
  snd : ∀ n t, |iteratedDeriv 2 (ψ n) t| ≤ m₂
  thd : ∀ n t, |iteratedDeriv 3 (ψ n) t| ≤ m₃
  frame : ∀ x, ∑ n, ⟪a n, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2
  m₂0 : 0 ≤ m₂
  m₃0 : 0 ≤ m₃
  Λ0 : 0 ≤ Λ
  int : Integrable fun x => exp (-potential P b a ψ x)

/-- **Ridge functions with a linear term are in the class of the acceptance theorem**, with `M = ‖P‖ + m₂ Λ` and `M_F = m₃ Λ^{3/2}`. -/
theorem Target.smo [Nontrivial E] (R : Target P b a ψ m₂ m₃ Λ) :
    Smo (potential P b a ψ) (scoreAt P b a ψ) (‖P‖ + m₂ * Λ) (m₃ * Λ ^ (3 / 2 : ℝ)) where
  grad := gradient_at R.sym R.C3
  C1 := (score_smooth R.C3).of_le (by norm_num)
  M0 := bound_pos (add_nonneg (norm_nonneg _) (mul_nonneg R.m₂0 R.Λ0)) (gradient_at R.sym R.C3) (score_lip R.C3 R.snd R.frame R.m₂0 R.Λ0) R.int
  int := R.int
  C2 := score_smooth R.C3
  N0 := mul_nonneg R.m₃0 (rpow_nonneg R.Λ0 _)
  lip := score_lip R.C3 R.snd R.frame R.m₂0 R.Λ0
  hes := hessian_lip R.C3 R.thd R.frame R.m₃0 R.Λ0

/-- The bound of `AccMain.main` for the arc `√D h`. -/
theorem in_units {U : E → ℝ} {s : E → E} {M N : ℝ} (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h)
    (small : M * h ^ 2 ≤ 1 / 80 * (Module.finrank ℝ E : ℝ) ^ (-(1 / 2) : ℝ)) (K : ℕ) :
    1 - pacc U s (√(Module.finrank ℝ E) * h) K ≤ 1 / 2 * (5 * M ^ (3 / 2 : ℝ) + N) * √(Module.finrank ℝ E) * K * h ^ 3 := by
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨r, hr⟩ : ∃ r, r = √(Module.finrank ℝ E : ℝ) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr D0
  have r2 : (Module.finrank ℝ E : ℝ) = r ^ 2 := by rw [hr, sq_sqrt D0.le]
  have e : (Module.finrank ℝ E : ℝ) ^ (-(1 / 2) : ℝ) = 1 / r := by rw [rpow_neg D0.le, ← sqrt_eq_rpow, ← hr, one_div]
  rw [e] at small
  have small' : M * (r * h) ^ 2 ≤ 1 / 80 * r := by
    have := mul_le_mul_of_nonneg_right small (sq_nonneg r)
    calc M * (r * h) ^ 2 = M * h ^ 2 * r ^ 2 := by ring
      _ ≤ 1 / 80 * (1 / r) * r ^ 2 := this
      _ = 1 / 80 * r := by field_simp
  have H := AccMain.main T hD (h := r * h) (by positivity) (by rw [← hr]; exact small') K
  rw [← hr]
  refine H.trans (le_of_eq ?_)
  rw [r2]; field_simp

/-- **The rejection rate of a trajectory** of `K` steps on a target of the class. -/
theorem rejection (R : Target P b a ψ m₂ m₃ Λ) (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h)
    (small : (‖P‖ + m₂ * Λ) * h ^ 2 ≤ 1 / 80 * (Module.finrank ℝ E : ℝ) ^ (-(1 / 2) : ℝ)) (K : ℕ) :
    1 - pacc (potential P b a ψ) (scoreAt P b a ψ) (√(Module.finrank ℝ E) * h) K ≤
      1 / 2 * (5 * (‖P‖ + m₂ * Λ) ^ (3 / 2 : ℝ) + m₃ * Λ ^ (3 / 2 : ℝ)) * √(Module.finrank ℝ E) * K * h ^ 3 :=
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  in_units R.smo hD h0 small K

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `M_F ≤ m₃ (M/m₂)^{3/2}`. -/
theorem ratio_le (P : E →L[ℝ] E) (h2 : 0 < m₂) (h3 : 0 ≤ m₃) (Λ0 : 0 ≤ Λ) :
    m₃ * Λ ^ (3 / 2 : ℝ) ≤ m₃ * ((‖P‖ + m₂ * Λ) / m₂) ^ (3 / 2 : ℝ) := by
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow Λ0 ?_ (by norm_num)) h3
  rw [le_div_iff₀ h2]; linarith [norm_nonneg P, mul_comm m₂ Λ]

/-- **Examples.** A positive definite `P`, any vector `b` and nonnegative functions `ψₙ` give an integrable target. A logistic regression with a normal prior has this form,
and `b` is not zero if the mean of the prior is not zero. -/
theorem prior {lam : ℝ} (l0 : 0 < lam) (sym : ∀ x y, ⟪P x, y⟫ = ⟪x, P y⟫) (low : ∀ x, lam * ‖x‖ ^ 2 ≤ ⟪P x, x⟫) (C3 : ∀ n, ContDiff ℝ 3 (ψ n))
    (nn : ∀ n t, 0 ≤ ψ n t) (snd : ∀ n t, |iteratedDeriv 2 (ψ n) t| ≤ m₂) (thd : ∀ n t, |iteratedDeriv 3 (ψ n) t| ≤ m₃)
    (frame : ∀ x, ∑ n, ⟪a n, x⟫ ^ 2 ≤ Λ * ‖x‖ ^ 2) (m₂0 : 0 ≤ m₂) (m₃0 : 0 ≤ m₃) (Λ0 : 0 ≤ Λ) (b : E) : Target P b a ψ m₂ m₃ Λ where
  sym := sym
  C3 := C3
  snd := snd
  thd := thd
  frame := frame
  m₂0 := m₂0
  m₃0 := m₃0
  Λ0 := Λ0
  int := by
    have c : Continuous (potential P b a ψ) := by
      have := fun n => (C3 n).continuous
      unfold potential; fun_prop
    refine (BiasTame.expint_aux (E := E) (by positivity : 0 < lam / 2) ‖b‖).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le]
    refine exp_le_exp.mpr ?_
    have h1 := (abs_le.mp (abs_real_inner_le_norm b x)).1
    have h2 : 0 ≤ ∑ n, ψ n ⟪a n, x⟫ := Finset.sum_nonneg fun n _ => nn n _
    have h3 := low x
    unfold potential; linarith

/-- The hypotheses can hold together: a normal target with the precision matrix `1` and the mean `-b`, where no function `ψₙ` occurs. Then `M = 1` and `M_F = 0`. -/
example (b : E) (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h) (small : h ^ 2 ≤ 1 / 80 * (Module.finrank ℝ E : ℝ) ^ (-(1 / 2) : ℝ)) (K : ℕ) :
    1 - pacc (potential 1 b (fun n : Fin 0 => n.elim0) fun n => n.elim0) (scoreAt 1 b (fun n : Fin 0 => n.elim0) fun n => n.elim0)
      (√(Module.finrank ℝ E) * h) K ≤ 5 / 2 * √(Module.finrank ℝ E) * K * h ^ 3 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have T : Target (1 : E →L[ℝ] E) b (fun n : Fin 0 => n.elim0) (fun n => n.elim0) 0 0 0 :=
    prior one_pos (fun x y => rfl) (fun x => by simp) (fun n => n.elim0) (fun n => n.elim0) (fun n => n.elim0) (fun n => n.elim0) (fun x => by simp)
      le_rfl le_rfl le_rfl b
  have n1 : ‖(1 : E →L[ℝ] E)‖ = 1 := norm_one
  refine (rejection T hD h0 (by rw [n1]; linarith) K).trans (le_of_eq ?_)
  rw [n1]; norm_num

end RTS.RidgeLinearTerm
