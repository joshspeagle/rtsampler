import RTS.Dynamics.Flow.FlowStatements

/-!
# Claims about the flow in the running text (paper: Section 2.1)

`openPos_unif`: the uniform law on the unit sphere gives a positive probability to every nonempty open set.
`eikonal`, `index`: the ray equation of geometrical optics with the refractive index `π^{1/(D-1)}` is the equation of the flow.
-/

open MeasureTheory Measure ProbabilityTheory Real Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.TextCleanFlow

open RTS.Sampler RTS.FlowMap RTS.FlowInvariance RTS.FlowLaplace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section measure

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem openPos_unif : IsOpenPosMeasure (unif E) := by
  unfold unif
  exact isOpenPosMeasure_smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))

end measure

/-! ### The ray equation of geometrical optics -/

/-- Item (1), geometrical optics: along a curve of unit speed the ray equation `d(n u)/dℓ = ∇n` of a medium with refractive
index `n > 0` is the equation `x' = u`, `u' = P_u ∇ log n`. -/
theorem eikonal {n : E → ℝ} {n' : E → E} [CompleteSpace E] (n0 : ∀ x, 0 < n x) (dn : ∀ x, HasGradientAt n (n' x) x)
    (γ : ℝ → Phase E) :
    (∀ t, HasDerivAt (fun t => (γ t).1) ((γ t).2 : E) t ∧
      HasDerivAt (fun t => n (γ t).1 • ((γ t).2 : E)) (n' (γ t).1) t) ↔ IsRay (fun x => (n x)⁻¹ • n' x) γ := by
  have dN : (∀ t, HasDerivAt (fun t => (γ t).1) ((γ t).2 : E) t) →
      ∀ t, HasDerivAt (fun t => n (γ t).1) ⟪n' (γ t).1, ((γ t).2 : E)⟫ t := fun hx t => by
    have := (dn (γ t).1).hasFDerivAt.comp_hasDerivAt t (hx t)
    simpa [Function.comp_def] using this
  constructor
  · intro h t
    refine ⟨(h t).1, ?_⟩
    have hN := dN (fun t => (h t).1) t
    have d := (hN.inv (n0 _).ne').smul (h t).2
    have e : (fun t => (n (γ t).1)⁻¹ • n (γ t).1 • ((γ t).2 : E)) = fun t => ((γ t).2 : E) := by
      funext t; rw [smul_smul, inv_mul_cancel₀ (n0 _).ne', one_smul]
    have d' := d
    simp only [Pi.inv_apply] at d'
    change HasDerivAt (fun t => (n (γ t).1)⁻¹ • n (γ t).1 • ((γ t).2 : E)) _ t at d'
    rw [e] at d'
    refine d'.congr_deriv ?_
    rw [tang, real_inner_smul_right, real_inner_comm ((γ t).2 : E)]
    have := (n0 (γ t).1).ne'
    match_scalars <;> field_simp
  · intro h t
    refine ⟨(h t).1, ?_⟩
    have hN := dN (fun t => (h t).1) t
    refine (hN.smul (h t).2).congr_deriv ?_
    rw [tang, real_inner_smul_right, real_inner_comm ((γ t).2 : E)]
    have := (n0 (γ t).1).ne'
    match_scalars <;> field_simp
    ring

/-- With `n = π^{1/(D-1)}` the field `∇ log n = ∇n/n` is `c s`. -/
theorem index [CompleteSpace E] {L : E → ℝ} {s : E → E} (h : ∀ x, HasGradientAt L (-(s x)) x) (a : ℝ) (x : E) :
    HasGradientAt (fun x => exp (-L x) ^ a) ((exp (-L x) ^ a) • a • s x) x ∧
      (exp (-L x) ^ a)⁻¹ • ((exp (-L x) ^ a) • a • s x) = a • s x := by
  refine ⟨?_, by rw [smul_smul, inv_mul_cancel₀ (rpow_pos_of_pos (exp_pos _) _).ne', one_smul]⟩
  have e : (fun x => exp (-L x) ^ a) = fun x => exp (-(a * L x)) := by
    funext x; rw [← exp_mul]; ring_nf
  have e' : exp (-L x) ^ a = exp (-(a * L x)) := congrFun e x
  rw [e, e', hasGradientAt_iff_hasFDerivAt]
  have := ((hasGradientAt_iff_hasFDerivAt.mp (h x)).const_mul a).neg.exp
  refine this.congr_fderiv ?_
  ext v
  simp [real_inner_smul_left]

end RTS.TextCleanFlow
