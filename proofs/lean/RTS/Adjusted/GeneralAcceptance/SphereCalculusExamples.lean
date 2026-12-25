import RTS.Adjusted.GeneralAcceptance.SphereCalculus

/-!
# Examples for the calculus on the sphere (paper: `thm:acceptance`)

Each theorem of `AccSphere` is applied to a function for which both sides can be computed. This shows that the hypotheses can hold and that the
constants are right.

* `sq_mean`: the divergence theorem for `V x = Bᵀ B x` gives `D ∫ |B u|² = ‖B‖_F²` for every linear map `B`.
* `linear_sq`: the special case `D ∫ ⟪a, u⟫² = |a|²` for a linear function.
* `sharp`: no constant larger than `D - 1` is possible in the Poincaré inequality. Linear functions give equality.
* `exp_linear`: the reverse Hölder inequality for `a(u) = ⟪v, u⟫`.
-/

open Real MeasureTheory Measure
open scoped RealInnerProductSpace InnerProduct

namespace RTS.AccSphereEx

open Sampler AccDefs AccSphere

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The mean of `|B u|²` over the sphere** is the squared Frobenius norm divided by the dimension. -/
theorem sq_mean [Nontrivial E] (B : E →L[ℝ] E) : (Module.finrank ℝ E : ℝ) * ∫ u : Dir E, ‖B u‖ ^ 2 ∂unif E = fro B := by
  have h := div (V := fun x : E => (B†) (B x)) fun u => ((B†).contDiff.comp B.contDiff).contDiffAt
  have d : ∀ u z : E, fderiv ℝ (fun x : E => (B†) (B x)) u z = (B†) (B z) := fun u z => by
    have e : fderiv ℝ (fun x : E => (B†) (B x)) u = (B†).comp B := ((B†).comp B).hasFDerivAt.fderiv
    rw [e]; rfl
  have s : ∀ u : Dir E, ∑ i, ⟪B (stdOrthonormalBasis ℝ E i), B (stdOrthonormalBasis ℝ E i - ⟪(u : E), stdOrthonormalBasis ℝ E i⟫ • (u : E))⟫ =
      fro B - ‖B u‖ ^ 2 := fun u => by
    rw [AccFro.sum_tan]
    simp only [real_inner_self_eq_norm_sq]; rfl
  simp only [d, ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq, s] at h
  have i1 : Integrable (fun u : Dir E => ‖B u‖ ^ 2) (unif E) := int_dir (by fun_prop)
  rw [integral_sub (integrable_const _) i1, integral_const, probReal_univ, one_smul] at h
  have e : (cod E : ℝ) = Module.finrank ℝ E - 1 := by rw [cod, Nat.cast_sub Module.finrank_pos, Nat.cast_one]
  rw [e] at h; linarith

/-- The mean of the square of a linear function: `D ∫ ⟪a, u⟫² = |a|²`. -/
theorem linear_sq [Nontrivial E] (a : E) : (Module.finrank ℝ E : ℝ) * ∫ u : Dir E, ⟪a, (u : E)⟫ ^ 2 ∂unif E = ‖a‖ ^ 2 := by
  have h := linear a
  have n : ∀ u : Dir E, ‖a - ⟪(u : E), a⟫ • (u : E)‖ ^ 2 = ‖a‖ ^ 2 - ⟪a, (u : E)⟫ ^ 2 := fun u => by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, norm_dir u, mul_one, Real.norm_eq_abs, sq_abs, real_inner_comm a (u : E)]; ring
  have i1 : Integrable (fun u : Dir E => ⟪a, (u : E)⟫ ^ 2) (unif E) := int_dir (by fun_prop)
  simp only [n] at h
  rw [integral_sub (integrable_const _) i1, integral_const, probReal_univ, one_smul] at h
  have e : (cod E : ℝ) = Module.finrank ℝ E - 1 := by rw [cod, Nat.cast_sub Module.finrank_pos, Nat.cast_one]
  rw [e] at h; linarith

/-- **The constant `D - 1` of the Poincaré inequality is sharp.** If the inequality holds with the constant `c` for all `C¹` functions with mean
zero, then `c ≤ D - 1`. -/
theorem sharp (hD : 2 ≤ Module.finrank ℝ E) {c : ℝ} (hc : ∀ (f : E → ℝ) (G : Dir E → ℝ), ContDiff ℝ 1 f → ∫ u : Dir E, f u ∂unif E = 0 →
    Continuous G → (∀ u : Dir E, ∀ w : E, ⟪(u : E), w⟫ = 0 → |fderiv ℝ f u w| ≤ G u * ‖w‖) →
      c * ∫ u : Dir E, f u ^ 2 ∂unif E ≤ ∫ u, G u ^ 2 ∂unif E) : c ≤ cod E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨a⟩ := SphereMoments.dir_nonempty (E := E)
  have h := hc (fun x => ⟪(a : E), x⟫) (fun u => ‖(a : E) - ⟪(u : E), (a : E)⟫ • (u : E)‖) (contDiff_const.inner ℝ contDiff_id)
    (int_odd fun u => by simp) (by fun_prop) fun u w hw => by
      have e : fderiv ℝ (fun x : E => ⟪(a : E), x⟫) u = innerSL ℝ (a : E) := (innerSL ℝ (a : E)).hasFDerivAt.fderiv
      have t : ⟪(a : E), w⟫ = ⟪(a : E) - ⟪(u : E), (a : E)⟫ • (u : E), w⟫ := by rw [inner_sub_left, real_inner_smul_left, hw]; ring
      rw [e, innerSL_apply_apply, t]; exact abs_real_inner_le_norm _ _
  rw [← linear (a : E)] at h
  have k := linear_sq (a : E)
  rw [norm_dir a, one_pow] at k
  have D0 : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  have I0 : 0 < ∫ u : Dir E, ⟪(a : E), (u : E)⟫ ^ 2 ∂unif E := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos D0.le (not_lt.mp hn)
    rw [k] at this; linarith
  exact le_of_mul_le_mul_right h I0

/-- The reverse Hölder inequality for a linear function `⟪v, u⟫` with `2 |v|² ≤ D - 1`. -/
theorem exp_linear (hD : 2 ≤ Module.finrank ℝ E) {v : E} (h : 2 * ‖v‖ ^ 2 ≤ cod E) :
    ∫ u : Dir E, exp (-(2 * ⟪v, (u : E)⟫)) ∂unif E ≤ 2 * (∫ u : Dir E, exp (-⟪v, (u : E)⟫) ∂unif E) ^ 2 :=
  revHolder hD (a := fun x => ⟪v, x⟫) (fun u => (contDiff_const.inner ℝ contDiff_id).contDiffAt) (fun u w _ => by
    have e : fderiv ℝ (fun x : E => ⟪v, x⟫) u = innerSL ℝ v := (innerSL ℝ v).hasFDerivAt.fderiv
    rw [e, innerSL_apply_apply]; exact abs_real_inner_le_norm _ _) h

end RTS.AccSphereEx
