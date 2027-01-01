import RTS.Optimality.LowerBound.TiltedMeans

/-!
# Noisy scores along one perturbation of the target, and their information (paper: `thm:info`)

The target is `π ∝ exp (-L)`, and the perturbed targets are `π_ε ∝ exp (-L - ε ψ)`. `oracle` returns their scores with Gaussian errors
of covariance `A(x) A(x)ᵀ / b` for a batch of size `b` at `x`. The information of one datum at `x` is `info A ψ x = |A(x)⁻¹ ∇ψ(x)|²`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.InfoDirection

open InfoOracle InfoTilt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_gradient {ψ : E → ℝ} (h : ContDiff ℝ 1 ψ) : Continuous (gradient ψ) :=
  (InnerProductSpace.toDual ℝ E).symm.continuous.comp (h.continuous_fderiv one_ne_zero)

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_inverse {A : E → E →L[ℝ] E} (cA : Continuous A) (iA : ∀ x, IsUnit (A x)) :
    Continuous fun x => Ring.inverse (A x) := by
  haveI := FiniteDimensional.complete ℝ E
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have h := NormedRing.inverse_continuousAt (iA x).unit
  rw [(iA x).unit_spec] at h
  exact ContinuousAt.comp (f := A) h cA.continuousAt

/-- **The oracle for errors of any rank.** For the perturbed target `π_ε ∝ exp (-L - ε ψ)`, the answer to a question `(x, b)` is the mean of `b`
scores at `x`. It is Gaussian with mean `-∇(L + ε ψ)(x)` and covariance `A(x) A(x)ᵀ / b`. The matrix `A(x)` can be singular, and `∇ψ(x) = A(x) u(x)`
lies in its range. -/
noncomputable def oracleOf {L ψ : E → ℝ} {A : E → E →L[ℝ] E} {u : E → E} (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ)
    (mA : Measurable fun p : E × E => A p.1 p.2) (mu : Measurable u) (Au : ∀ x, A x (u x) = gradient ψ x) : Family E where
  s x := -gradient L x
  v := gradient ψ
  A := A
  u := u
  ms := (continuous_gradient cL).neg.measurable
  mv := (continuous_gradient cψ).measurable
  mA := mA
  mu := mu
  Au := Au

/-- **The oracle for errors with an invertible covariance** `A(x) A(x)ᵀ`, where `A` is continuous. -/
noncomputable def oracle {L ψ : E → ℝ} {A : E → E →L[ℝ] E} (cL : ContDiff ℝ 1 L) (cψ : ContDiff ℝ 1 ψ) (cA : Continuous A)
    (iA : ∀ x, IsUnit (A x)) : Family E :=
  oracleOf (A := A) (u := fun x => Ring.inverse (A x) (gradient ψ x)) cL cψ ((cA.comp continuous_fst).clm_apply continuous_snd).measurable
    ((continuous_inverse cA iA).clm_apply (continuous_gradient cψ)).measurable fun x => by
      change (A x * Ring.inverse (A x)) (gradient ψ x) = _
      rw [Ring.mul_inverse_cancel _ (iA x)]; rfl

/-- The information about `ε` in the score of one datum at `x`. With `Σ₁ = A Aᵀ` it is `∇ψ · Σ₁⁻¹ ∇ψ`. -/
noncomputable def info (A : E → E →L[ℝ] E) (ψ : E → ℝ) (x : E) : ℝ := ‖Ring.inverse (A x) (gradient ψ x)‖ ^ 2

end RTS.InfoDirection
