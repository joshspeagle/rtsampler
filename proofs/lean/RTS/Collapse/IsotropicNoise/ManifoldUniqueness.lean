import RTS.Collapse.IsotropicNoise.IsotropicGenerator
import RTS.Dynamics.Step.NoisyStep

/-!
# The trace of a projection and the total mass of `ρ` (paper: `prop:collapse`(iii))

`trace_proj`: the trace of an orthogonal projection is the dimension of its range.
`rho_ne_zero`: for a continuous `L` the law `ρ` is not zero.
`gauss_fin`: for the Gaussian target the law `ρ` is finite.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.AnisoRestrict

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse AnisoIso

section general
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace of an orthogonal projection is the dimension of its range. -/
theorem trace_proj (V : Submodule ℝ E) (r : ℝ) :
    LinearMap.trace ℝ E ((r • V.starProjection : E →L[ℝ] E) : E →ₗ[ℝ] E) = r * Module.finrank ℝ V := by
  have h : LinearMap.IsProj V ((V.starProjection : E →L[ℝ] E) : E →ₗ[ℝ] E) :=
    ⟨fun x => (V.orthogonalProjectionOnto x).2, fun x hx => V.starProjection_eq_self_iff.mpr hx⟩
  have e : ((r • V.starProjection : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      r • ((V.starProjection : E →L[ℝ] E) : E →ₗ[ℝ] E) := rfl
  rw [e, map_smul, h.trace, smul_eq_mul]

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

theorem rho_ne_zero {L : E → ℝ} (cL : Continuous L) : rho L Set.univ ≠ 0 := by
  have mL : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1)) := by fun_prop
  have h := lintegral_rho cL.measurable (E := E) (f := fun _ => 1) measurable_const
  rw [lintegral_one] at h
  rw [h]
  simp only [mul_one]
  have e : (Function.support fun z : Phase E => ENNReal.ofReal (exp (-L z.1))) = Set.univ :=
    Set.eq_univ_of_forall fun z => (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  refine ((lintegral_pos_iff_support mL).mpr ?_).ne'
  rw [e]
  have : Nonempty (Dir E) := nonempty_of_isProbabilityMeasure (unif E)
  exact isOpen_univ.measure_pos _ Set.univ_nonempty

/-- For `L = |x|² / 2` the law `ρ` is finite. -/
theorem gauss_fin {β : ℝ} (hβ : 0 < β) : rho (fun x : E => β * (‖x‖ ^ 2 / 2)) Set.univ ≠ ⊤ := by
  have hb : 0 < β / 2 := by positivity
  have i : Integrable (fun x : E => exp (-(β / 2) * ‖x‖ ^ 2)) volume := by
    refine Integrable.of_integral_ne_zero ?_
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
    positivity
  have mL : Measurable fun x : E => β * (‖x‖ ^ 2 / 2) := by fun_prop
  have h := lintegral_rho mL (E := E) (f := fun _ => 1) measurable_const
  rw [lintegral_one] at h
  have m : Measurable fun x : E => ENNReal.ofReal (exp (-(β * (‖x‖ ^ 2 / 2)))) := by fun_prop
  have h2 := lintegral_prod_mul (μ := (volume : Measure E)) (ν := unif E) m.aemeasurable
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  rw [h, h2, lintegral_one, measure_univ, mul_one]
  have e : ∀ x : E, exp (-(β * (‖x‖ ^ 2 / 2))) = exp (-(β / 2) * ‖x‖ ^ 2) := fun x => by congr 1; ring
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => (exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

end general

end RTS.AnisoRestrict
