import RTS.HighDim.ExactGradients.ObservableAutocorrelations
import RTS.Basics.Gaussian.ReferenceSamplerLaws
import RTS.Dynamics.PolarGaussian.SphereMoments

/-!
# Moments of a standard normal momentum (paper: `thm:unadjusted`)

Moments of `⟪e, p⟫` for `p ∼ N(0, I)`, and the integrability of the powers of `⟪e, p⟫` and `‖p‖`.
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusHmc

open CoordPath RadiusPair Reference

section hmc

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem inner_moments (e : E) : ∫ p, ⟪e, p⟫ ∂stdGaussian E = 0 ∧ ∫ p, ⟪e, p⟫ ^ 2 ∂stdGaussian E = ‖e‖ ^ 2 ∧
    ∫ p, ⟪e, p⟫ ^ 4 ∂stdGaussian E = 3 * ‖e‖ ^ 4 := by
  refine ⟨integral_strongDual_stdGaussian (innerSL ℝ e), ?_, ?_⟩
  · simp only [← SphereMoments.gauss_sq e, real_inner_comm]
  · simp only [← SphereMoments.gauss_fourth e, real_inner_comm]

theorem norm_int (k : ℕ) : Integrable (fun p : E => ‖p‖ ^ k) (stdGaussian E) :=
  (IsGaussian.memLp_id (stdGaussian E) k (by simp)).integrable_norm_pow'

theorem inner_int (e : E) (k : ℕ) : Integrable (fun p : E => ⟪e, p⟫ ^ k) (stdGaussian E) := by
  refine ((norm_int (E := E) k).const_mul (‖e‖ ^ k)).mono' (by fun_prop) (.of_forall fun p => ?_)
  rw [norm_pow, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm e p) k

end hmc

end RTS.RadiusHmc
