import RTS.Dynamics.Flow.StepsToFlowRate
import RTS.Dynamics.Step.KickAngles
import Mathlib.Analysis.SpecialFunctions.Artanh

/-!
# The direction along a kick (paper: Section 2.2, caption of `fig:kick`)

`kick δ ê u` is the kick of the unit vector `u` along the unit vector `ê` with the strength `δ`.

`mem_span`: the kick stays in the plane of `u` and `ê`. `cosine_ode`, `rapidity`: `ς = u·ê` solves `ς' = a (1 - ς²)` if `δ = a t`, and `artanh ς`
grows by `δ`.
-/

open Real Set MeasureTheory
open scoped RealInnerProductSpace

namespace RTS.TextCleanKick

open RTS.Sampler RTS.FlowMap RTS.FlowSteps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e u : E}

/-- The kick stays in the span of `u` and the field. -/
theorem mem_span (w : E) (u : Dir E) : (KK w u : E) ∈ Submodule.span ℝ {(u : E), w} := by
  have h1 : (u : E) ∈ Submodule.span ℝ {(u : E), w} := Submodule.subset_span (by simp)
  have h2 : w ∈ Submodule.span ℝ {(u : E), w} := Submodule.subset_span (by simp)
  change kick ‖w‖ (‖w‖⁻¹ • w) (u : E) ∈ _
  unfold kick
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h2)))

/-- `ς(t) = u(t)·ê` along the kick with the field `g = a ê` solves `ς' = a (1 - ς²)`. -/
theorem cosine_ode (a t : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    HasDerivAt (fun t => ⟪kick (t * a) e u, e⟫) (a * (1 - ⟪kick (t * a) e u, e⟫ ^ 2)) t := by
  have d := (hasDerivAt_kick a t he hu).inner ℝ (hasDerivAt_const t e)
  refine d.congr_deriv ?_
  rw [inner_zero_right, zero_add, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he]
  ring

/-- The hyperbolic rapidity `artanh (u·ê)` grows by `δ`, so `d/dt artanh ς = |g|`. The poles `u = ±ê` are fixed points. -/
theorem rapidity (δ : ℝ) (he : ‖e‖ = 1) (h : ⟪u, e⟫ ∈ Ioo (-1 : ℝ) 1) :
    artanh ⟪kick δ e u, e⟫ = artanh ⟪u, e⟫ + δ := by
  set β := artanh ⟪u, e⟫ with hβ
  have hs : ⟪u, e⟫ = tanh β := (tanh_artanh h).symm
  have hc := (cosh_pos β).ne'
  have hd := (cosh_pos (β + δ)).ne'
  have : ⟪kick δ e u, e⟫ = tanh (β + δ) := by
    rw [inner_kick δ he, Z, hs, tanh_eq_sinh_div_cosh, tanh_eq_sinh_div_cosh]
    have e1 : cosh δ + sinh β / cosh β * sinh δ = cosh (β + δ) / cosh β := by
      rw [cosh_add]; field_simp
    have e2 : sinh β / cosh β * cosh δ + sinh δ = sinh (β + δ) / cosh β := by
      rw [sinh_add]; field_simp
    rw [e1, e2]; field_simp
  rw [this, artanh_tanh]

end RTS.TextCleanKick
