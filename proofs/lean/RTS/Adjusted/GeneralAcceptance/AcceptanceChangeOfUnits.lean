import RTS.Adjusted.GeneralAcceptance.FrobeniusNorm

/-!
# Change of units for the class of the acceptance theorem (paper: `thm:acceptance`)

If `x` has the density `e^{-U}` up to a constant, then `x / c` has the potential `U(c x)` and the score `c s(c x)`. This target is again in the class
`Smo`, with the constants `c² M` and `c³ N` (`scale`). So `M^{-1/2}` is a length in the units of `x`, and the ratio `N M^{-3/2}` in part (ii) of the
theorem does not depend on the units (`ratio`).
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RTS.AccExScale

open AccDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {M N c : ℝ}

/-- **The class in other units.** If the target with the potential `U` is in the class with the constants `M` and `N`, then the target with the
potential `U(c x)` is in the class with the constants `c² M` and `c³ N`. -/
theorem scale (T : Smo U s M N) (c0 : 0 < c) : Smo (fun x => U (c • x)) (fun x => c • s (c • x)) (c ^ 2 * M) (c ^ 3 * N) where
  grad x := by
    have h := (T.grad (c • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)
    refine hasGradientAt_iff_hasFDerivAt.mpr (h.congr_fderiv ?_)
    ext w
    simp
  C1 := (T.C1.comp (contDiff_const_smul c)).const_smul c
  M0 := mul_pos (pow_pos c0 2) T.M0
  lip x y := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg c0.le]
    calc c * ‖s (c • x) - s (c • y)‖ ≤ c * (M * ‖c • x - c • y‖) := by gcongr; exact T.lip _ _
      _ = _ := by rw [← smul_sub, norm_smul, Real.norm_of_nonneg c0.le]; ring
  int := T.int.comp_smul c0.ne'
  C2 := (T.C2.comp (contDiff_const_smul c)).const_smul c
  N0 := mul_nonneg (pow_pos c0 3).le T.N0
  hes x y := by
    have e : ∀ x, fderiv ℝ (fun x => c • s (c • x)) x = c ^ 2 • fderiv ℝ s (c • x) := fun x => by
      have h := (((T.C2.differentiable (by norm_num)) (c • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul c)).const_smul c
      refine (h.congr_fderiv ?_).fderiv
      ext w
      simp [smul_smul, sq]
    rw [e, e, ← smul_sub, AccFro.fro_smul]
    calc (c ^ 2) ^ 2 * fro (fderiv ℝ s (c • x) - fderiv ℝ s (c • y)) ≤ (c ^ 2) ^ 2 * (N * ‖c • x - c • y‖) ^ 2 := by gcongr; exact T.hes _ _
      _ = _ := by rw [← smul_sub, norm_smul, Real.norm_of_nonneg c0.le]; ring

/-- **The ratio of the two constants does not depend on the units.** -/
theorem ratio (M0 : 0 < M) (c0 : 0 < c) : c ^ 3 * N * (c ^ 2 * M) ^ (-(3 / 2) : ℝ) = N * M ^ (-(3 / 2) : ℝ) := by
  have e : (c ^ 2) ^ (-(3 / 2) : ℝ) = (c ^ 3)⁻¹ := by
    rw [← rpow_natCast c 2, ← rpow_mul c0.le, ← rpow_natCast c 3, ← rpow_neg c0.le]
    norm_num
  rw [mul_rpow (pow_pos c0 2).le M0.le, e]
  field_simp

/-- The unit of length `M^{-1/2}` scales like `x`: in the units of `x / c` it is `M^{-1/2} / c`. -/
theorem unit (M0 : 0 < M) (c0 : 0 < c) : (c ^ 2 * M) ^ (-(1 / 2) : ℝ) = M ^ (-(1 / 2) : ℝ) / c := by
  have e : (c ^ 2) ^ (-(1 / 2) : ℝ) = c⁻¹ := by
    rw [← rpow_natCast c 2, ← rpow_mul c0.le, ← rpow_neg_one]
    norm_num
  rw [mul_rpow (pow_pos c0 2).le M0.le, e]
  field_simp

end RTS.AccExScale
