import RTS.Optimality.LowerBound.BoundGaussianLinear

/-!
# The value of the information bound on Gaussian targets for every linear function (paper: `prop:info-general`(iii))

`InfoGauss.V_gauss` assumes that the linear function `f(x) = w · x` is not constant. `V_gauss_all` has no such hypothesis. For `w = 0` both sides
are zero, by the Cauchy-Schwarz bound `InfoGauss.cov_linear_le`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RvCInfo

open InfoDirection InfoCutoff InfoValue InfoMain InfoGauss
open ContinuousLinearMap (adjoint)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {H A : E →L[ℝ] E} {p : E} {m : ℝ}

/-- **The value of the bound** for the target `N(p, H⁻¹)`, errors with the covariance `A Aᵀ` and `f(x) = w · x` with `w = H b`, for every `b`. -/
theorem V_gauss_all (sym : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (m0 : 0 < m) (lo : ∀ x, m * ‖x‖ ^ 2 ≤ ⟪H x, x⟫) (iA : IsUnit A) (b : E) :
    V (fun _ => A) (fun x => ⟪H (x - p), x - p⟫ / 2) (fun x => ⟪H b, x⟫) = ENNReal.ofReal (‖adjoint A b‖ ^ 2) := by
  by_cases b0 : adjoint A b = 0
  · refine le_antisymm (iSup₂_le fun ψ hψ => ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [div_le_iff₀ hψ.2.2]
      exact cov_linear_le sym m0 lo iA b (pos_compact hψ.1 hψ.2.1)
    · rw [b0]; simp
  · exact V_gauss sym m0 lo iA b0

end RTS.RvCInfo
