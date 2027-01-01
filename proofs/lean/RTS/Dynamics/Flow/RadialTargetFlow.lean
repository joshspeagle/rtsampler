import RTS.Dynamics.Flow.FlowInvariance
import RTS.Dynamics.Flow.RaysStayInPlane

/-!
# The flow of a radial target (paper: `prop:radial-targets`, `prop:reduction`(i))

For `L(x) = g(|x|²)` the flow map itself satisfies the statements of `GaussianReduction` and
`PlaneRay`: rays stay in the plane of `x(0)` and `u(0)`, `(R, q)` solves a closed system, and
`m e^{-2cL}` is constant (`radial_targets`).
-/

open MeasureTheory Real Set Metric
open scoped RealInnerProductSpace NNReal

namespace RTS.FlowRadial

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The score `-2 g'(|x|²) x` of `L(x) = g(|x|²)`. -/
noncomputable def rs (g' : ℝ → ℝ) (x : E) : E := -((2 * g' (‖x‖ ^ 2)) • x)

variable {g g' : ℝ → ℝ} {c : ℝ}

theorem lip_rs (hg' : LocallyLipschitz g') : LocallyLipschitz (rs g' : E → E) := by
  have h1 : ContDiff ℝ 1 fun p : ℝ × E => -((2 * p.1) • p.2) := by fun_prop
  have h2 : ContDiff ℝ 1 fun x : E => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
  exact h1.locallyLipschitz.comp
    ((hg'.comp h2.locallyLipschitz).prodMk LipschitzWith.id.locallyLipschitz)

/-- A radial potential with a locally Lipschitz `g'` has a score. -/
theorem score_rs [CompleteSpace E] (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g') :
    LocallyLipschitz (rs g' : E → E) ∧
      ∀ x : E, HasGradientAt (fun x : E => g (‖x‖ ^ 2)) (-(rs g' x)) x := by
  refine ⟨lip_rs hg', fun x => ?_⟩
  have h1 : HasFDerivAt (fun x : E => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((dg _).comp_hasFDerivAt x h1).congr_fderiv ?_
  ext v
  simp only [rs, neg_neg, InnerProductSpace.toDual_apply_apply, real_inner_smul_left, _root_.smul_apply,
    innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul]
  push_cast; ring

/-- A ray of the flow for the bending constant `c` is a `RadialRay`. -/
theorem radialRay (dg : ∀ r, HasDerivAt g (g' r) r) {γ : ℝ → Phase E}
    (h : IsRay (fun x => c • rs g' x) γ) :
    RadialRay c g g' (fun t => (γ t).1) (fun t => ((γ t).2 : E)) where
  dg := dg
  dx t := (h t).1
  du t := by
    refine (h t).2.congr_deriv ?_
    simp only [tang, rs, inner_smul_right, inner_neg_right, real_inner_comm ((γ t).1) ((γ t).2 : E)]
    module
  unit t := norm_dir _

section flow

variable [FiniteDimensional ℝ E]

theorem radialRay_flow (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g') (z : Phase E) :
    RadialRay c g g' (fun t => (flow (fun x => c • rs g' x) t z).1)
      (fun t => ((flow (fun x => c • rs g' x) t z).2 : E)) :=
  radialRay dg (isRay_flow (lip_smul c (lip_rs hg')) z)

/-- `prop:radial-targets` for the flow map: the plane, the system for `(R, q)`, and the invariant. -/
theorem radial_targets (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g') (z : Phase E)
    {φ : ℝ → Phase E} (hφ : φ = fun t => flow (fun x => c • rs g' x) t z) :
    (∀ t, (φ t).1 ∈ Submodule.span ℝ {z.1, (z.2 : E)} ∧
      ((φ t).2 : E) ∈ Submodule.span ℝ {z.1, (z.2 : E)}) ∧
    (∀ t, HasDerivAt (fun t => ‖(φ t).1‖ ^ 2) (2 * ⟪(φ t).1, ((φ t).2 : E)⟫) t) ∧
    (∀ t, HasDerivAt (fun t => ⟪(φ t).1, ((φ t).2 : E)⟫)
      (1 - 2 * c * g' (‖(φ t).1‖ ^ 2) * (‖(φ t).1‖ ^ 2 - ⟪(φ t).1, ((φ t).2 : E)⟫ ^ 2)) t) ∧
    ∀ t, (‖(φ t).1‖ ^ 2 - ⟪(φ t).1, ((φ t).2 : E)⟫ ^ 2) * exp (-(2 * c * g (‖(φ t).1‖ ^ 2))) =
      (‖z.1‖ ^ 2 - ⟪z.1, (z.2 : E)⟫ ^ 2) * exp (-(2 * c * g (‖z.1‖ ^ 2))) := by
  have h0 : φ 0 = z := by rw [hφ]; exact flow_zero (lip_smul c (lip_rs hg')) z
  have h : RadialRay c g g' (fun t => (φ t).1) (fun t => ((φ t).2 : E)) :=
    hφ ▸ radialRay_flow (c := c) dg hg' z
  clear hφ
  have p1 := PlaneRay.mem_span h hg'.continuous
  have p2 := h.bouguer_const
  simp only [h0] at p1
  refine ⟨p1, h.hasDerivAt_R, h.hasDerivAt_q, fun t => ?_⟩
  have p3 := p2 t 0
  simp only [h0] at p3
  exact p3

end flow

end RTS.FlowRadial
