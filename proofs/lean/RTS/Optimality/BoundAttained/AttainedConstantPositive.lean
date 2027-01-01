import RTS.Optimality.LowerBound.BoundSmallestNoise
import RTS.Optimality.PositionCovariance.PositionCovStatements

/-!
# The constant of the information bound is positive (paper: `thm:optimal`)

`OptField.val U f P` is the supremum of `Cov_π (f, ψ)² / E_π [∇ψ · Σ⁻¹ ∇ψ]` over the smooth functions `ψ` with compact support.
* `val_pos`: it is positive for every function `f` that is not constant.
* `exists_direction`: there is a `ψ` with `E_π [∇ψ · Σ⁻¹ ∇ψ] > 0`. The final theorem needs one also if `f` is constant.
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
