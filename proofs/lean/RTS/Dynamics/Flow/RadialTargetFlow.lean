import RTS.Dynamics.Flow.FlowInvariance
import RTS.Dynamics.Flow.RaysStayInPlane

/-!
# The flow of a radial target (paper: `prop:radial-targets`, `prop:reduction`(i), (iii))

For `L(x) = g(|x|²)` the flow map itself satisfies the statements of `GaussianReduction` and
`PlaneRay`: rays stay in the plane of `x(0)` and `u(0)`, `(R, q)` solves a closed system, and
`m e^{-2cL}` is constant. The system has unique solutions, so `(R, q)` at time `t` is a function of
`(R, q)` at time `0`.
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

/-- The planar field of `(R, q)`. -/
noncomputable def planar (c : ℝ) (g' : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.2, 1 - 2 * c * g' p.1 * (p.1 - p.2 ^ 2))

theorem lip_planar (c : ℝ) (hg' : LocallyLipschitz g') : LocallyLipschitz (planar c g') := by
  have h1 : ContDiff ℝ 1 fun p : ℝ × (ℝ × ℝ) =>
      ((2 * p.2.2, 1 - 2 * c * p.1 * (p.2.1 - p.2.2 ^ 2)) : ℝ × ℝ) := by fun_prop
  have h3 : LocallyLipschitz fun p : ℝ × ℝ => g' p.1 :=
    hg'.comp (LipschitzWith.prod_fst (α := ℝ) (β := ℝ)).locallyLipschitz
  have h2 : LocallyLipschitz fun p : ℝ × ℝ => ((g' p.1, p) : ℝ × (ℝ × ℝ)) :=
    h3.prodMk LocallyLipschitz.id
  have h4 := h1.locallyLipschitz.comp h2
  have e : planar c g' = (fun p : ℝ × (ℝ × ℝ) => ((2 * p.2.2, 1 - 2 * c * p.1 * (p.2.1 - p.2.2 ^ 2)) : ℝ × ℝ)) ∘
      fun p : ℝ × ℝ => ((g' p.1, p) : ℝ × (ℝ × ℝ)) := by
    funext p; rfl
  rw [e]; exact h4

/-- Global solutions of an autonomous equation with a locally Lipschitz field on a proper space are
determined by their value at `0`. -/
theorem unique_global {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V → V}
    (lP : LocallyLipschitz P) {γ γ' : ℝ → V} (d : ∀ t, HasDerivAt γ (P (γ t)) t)
    (d' : ∀ t, HasDerivAt γ' (P (γ' t)) t) (e0 : γ 0 = γ' 0) (t : ℝ) : γ t = γ' t := by
  have cγ : Continuous γ := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  have cγ' : Continuous γ' := continuous_iff_continuousAt.mpr fun t => (d' t).continuousAt
  have hT : 0 < |t| + 1 := by positivity
  have cC : IsCompact (γ '' Icc (-(|t| + 1)) (|t| + 1) ∪ γ' '' Icc (-(|t| + 1)) (|t| + 1)) :=
    (isCompact_Icc.image cγ).union (isCompact_Icc.image cγ')
  obtain ⟨K, hK⟩ := (lP.locallyLipschitzOn).exists_lipschitzOnWith_of_compact cC
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => P)
    (s := fun _ => γ '' Icc (-(|t| + 1)) (|t| + 1) ∪ γ' '' Icc (-(|t| + 1)) (|t| + 1)) (fun _ _ => hK)
    (⟨by linarith, hT⟩ : (0 : ℝ) ∈ Ioo (-(|t| + 1)) (|t| + 1))
    (fun r hr => ⟨d r, Or.inl ⟨r, Ioo_subset_Icc_self hr, rfl⟩⟩)
    (fun r hr => ⟨d' r, Or.inr ⟨r, Ioo_subset_Icc_self hr, rfl⟩⟩) e0
    (abs_lt.mp (by linarith))

/-- The reduced variables `(R, q)`. -/
noncomputable def Rq (z : Phase E) : ℝ × ℝ := (‖z.1‖ ^ 2, ⟪z.1, (z.2 : E)⟫)

/-- `prop:reduction`(iii) for the flow of a radial target: `(R, q)` at time `t` is a function of
`(R, q)` at time `0`. The two starts may lie in different spaces. -/
theorem reduced {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    (dg : ∀ r, HasDerivAt g (g' r) r) (hg' : LocallyLipschitz g') {z : Phase E} {z' : Phase E'}
    (h0 : Rq z = Rq z') (t : ℝ) :
    Rq (flow (fun x => c • rs g' x) t z) = Rq (flow (fun x => c • rs g' x) t z') := by
  have h := radialRay_flow (c := c) dg hg' z
  have h' := radialRay_flow (c := c) dg hg' z'
  refine unique_global (lip_planar c hg') (γ := fun t => Rq (flow (fun x => c • rs g' x) t z))
    (γ' := fun t => Rq (flow (fun x => c • rs g' x) t z'))
    (fun t => (h.hasDerivAt_R t).prodMk (h.hasDerivAt_q t))
    (fun t => (h'.hasDerivAt_R t).prodMk (h'.hasDerivAt_q t)) ?_ t
  simp only [flow_zero (lip_smul c (lip_rs hg')), h0]

end flow

end RTS.FlowRadial
