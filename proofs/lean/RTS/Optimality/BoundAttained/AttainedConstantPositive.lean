import RTS.Optimality.LowerBound.BoundSmallestNoise
import RTS.Optimality.PositionCovariance.PositionCovStatements

/-!
# The constant of the information bound is positive (paper: `thm:optimal`)

`OptField.val U f P` is the supremum of `Cov_π (f, ψ)² / E_π [∇ψ · Σ⁻¹ ∇ψ]` over the smooth functions `ψ` with compact support.
* `val_pos`: it is positive for every function `f` that is not constant.
* `frm_pos`: every such `ψ ≠ 0` has `E_π [∇ψ · Σ⁻¹ ∇ψ] > 0`. So the supremum is over all `ψ ≠ 0`.
* `exists_direction`: there is a `ψ` with this property. The final theorem needs one also if `f` is constant.
* `root_unit`: a root `A(x)` of the covariance `Σ(x)` is invertible.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.LamMainVal

open HypoBoch InfoValue InfoCutoff OptField
open OverDeriv (Cx)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {U f : E → ℝ} {s : E → E} {S P A : E → E →L[ℝ] E} {g₀ Λ : ℝ}

/-- **A root of the covariance is invertible**: if `A(x) A(x)ᵀ = Σ(x)`, then `A(x)` has the inverse `A(x)ᵀ Σ(x)⁻¹`. -/
theorem root_unit (C : Cov S P g₀ Λ) (hA : ∀ x a, A x (ContinuousLinearMap.adjoint (A x) a) = S x a) (x : E) : IsUnit (A x) := by
  have r : A x * (ContinuousLinearMap.adjoint (A x) * P x) = 1 := by
    ext a
    change A x (ContinuousLinearMap.adjoint (A x) (P x a)) = a
    rw [hA, C.inv]
  have r' : (A x : E →ₗ[ℝ] E) * ((ContinuousLinearMap.adjoint (A x) * P x : E →L[ℝ] E) : E →ₗ[ℝ] E) = 1 := by
    ext a; exact DFunLike.congr_fun r a
  have l' := mul_eq_one_comm.mp r'
  refine ⟨⟨A x, ContinuousLinearMap.adjoint (A x) * P x, r, ?_⟩, rfl⟩
  ext a; exact LinearMap.congr_fun l' a

variable [MeasurableSpace E] [BorelSpace E]

/-- **The constant is positive** for every function `f` that is not constant. -/
theorem val_pos (T : Target U s) (C : Cov S P g₀ Λ) (hf : Cx f) (nc : ∃ x y, f x ≠ f y) : 0 < val U f P := by
  have := T.prob
  have pf : Pos f := test_cx hf
  have f2 := T.mem pf
  refine lt_of_le_of_ne (val_nonneg C) fun z => ?_
  obtain ⟨ψ, h1, h2, h3, -⟩ := approx (μ := volume.tilted fun x => -U x) pf.smooth f2 (T.mem_gradient pf) f2
    (B := fun _ => ContinuousLinearMap.id ℝ E) continuous_const (K := 1) fun _ => ContinuousLinearMap.norm_id_le
  have c0 : ∀ n, cov[f, ψ n; volume.tilted fun x => -U x] = 0 := fun n => by
    have h := le_val T C hf (u := ψ n) ⟨h1 n, h2 n⟩
    rw [← z, zero_mul] at h
    exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h (sq_nonneg _))
  simp only [c0] at h3
  have v0 := tendsto_nhds_unique h3 tendsto_const_nhds
  rw [covariance_self f2.aestronglyMeasurable.aemeasurable] at v0
  have ae := ae_eq_integral_of_variance_eq_zero f2 v0
  have ac := absolutelyContinuous_tilted T.integrable
  have e := (pf.smooth.continuous.ae_eq_iff_eq volume continuous_const).mp (ac.ae_eq ae)
  obtain ⟨x, y, hxy⟩ := nc
  exact hxy ((congrFun e x).trans (congrFun e y).symm)

/-- **Every direction except zero carries information**: `E_π [∇ψ · Σ⁻¹ ∇ψ] > 0` for every smooth function `ψ ≠ 0` with compact support. -/
theorem frm_pos [Nontrivial E] (T : Target U s) (C : Cov S P g₀ Λ) {ψ : E → ℝ} (hψ : CS ψ) (ne : ψ ≠ 0) : 0 < frm U P ψ ψ := by
  refine lt_of_le_of_ne (frm_nonneg C ψ) fun z => ne ?_
  have cg := (contDiff_gradient hψ.1).continuous
  have c : Continuous fun x => ⟪gradient ψ x, P x (gradient ψ x)⟫ := cg.inner (C.smooth.continuous.clm_apply cg)
  have ae := (integral_eq_zero_iff_of_nonneg (fun x => C.form_nonneg x _) (int_frm T C hψ hψ)).mp z.symm
  have e := (c.ae_eq_iff_eq volume continuous_const).mp ((absolutelyContinuous_tilted T.integrable).ae_eq ae)
  have d : ∀ x, fderiv ℝ ψ x = 0 := fun x => by
    have h := C.lo x (P x (gradient ψ x))
    rw [C.inv, real_inner_comm, show ⟪gradient ψ x, P x (gradient ψ x)⟫ = 0 from congrFun e x] at h
    have k : ‖P x (gradient ψ x)‖ ^ 2 = 0 := le_antisymm (nonpos_of_mul_nonpos_right h C.g0) (sq_nonneg _)
    have g : gradient ψ x = 0 := by
      rw [← C.inv x (gradient ψ x), norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp k), map_zero]
    simpa [gradient] using g
  obtain ⟨x, hx⟩ : ∃ x, x ∉ tsupport ψ := by
    by_contra h
    push Not at h
    exact noncompact_univ E (Set.eq_univ_of_forall h ▸ hψ.2)
  funext y
  rw [is_const_of_fderiv_eq_zero (hψ.1.differentiable (by simp)) d y x, image_eq_zero_of_notMem_tsupport hx]; rfl

/-- **There is a direction with positive information.** -/
theorem exists_direction [Nontrivial E] (T : Target U s) (C : Cov S P g₀ Λ) : ∃ ψ, CS ψ ∧ 0 < frm U P ψ ψ := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have h := val_pos T C (CovaMain.cx_mean e) ⟨e, 0, by simpa using he⟩
  by_contra k
  push Not at k
  have : {v | ∃ ψ : E → ℝ, CS ψ ∧ 0 < frm U P ψ ψ ∧ v = cov[fun x => ⟪e, x⟫, ψ; volume.tilted fun x => -U x] ^ 2 / frm U P ψ ψ} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro _ ⟨ψ, a, b, -⟩
    exact absurd b (not_lt.mpr (k ψ a))
  rw [val, this, Real.sSup_empty] at h
  exact lt_irrefl _ h

end RTS.LamMainVal
