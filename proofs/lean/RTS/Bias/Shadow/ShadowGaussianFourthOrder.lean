import RTS.Bias.Shadow.ShadowEnergyThirdOrder
import RTS.Dynamics.GaussianEnergy.EnergyIdentity
import RTS.Dynamics.GaussianPlane.RefreshedCosineLaw
import RTS.Dynamics.Flow.FlowReversalGaussian

/-!
# The score, the Hessian and `φ^DKD` on the Gaussian

On `N(0, I_D)` the score is `-x` (`scr_L0`), the Hessian is the identity (`Hess_L0`), and `φ^DKD = -1/24 + c m/12` (`phiD_L0`).
-/

open MeasureTheory Real Set Filter Topology
open scoped RealInnerProductSpace ContDiff
open RTS.ShadowTaylor RTS.ShadowWord RTS.ShadowDensity RTS.ShadowSmooth RTS.ShadowMain RTS.Sampler RTS.FlowSteps
open RTS.KdkGeneral RTS.ShadowThm RTS.ShadowThird RTS.EnergyIdentity RTS.GaussianStart

namespace RTS.ShadowGauss

/-! ### The Gaussian -/

section gauss
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem contDiff_L0 {n : WithTop ℕ∞} : ContDiff ℝ n (L0 : E → ℝ) := by
  unfold L0
  exact ((contDiff_norm_sq ℝ).div_const 2).add contDiff_const

variable [FiniteDimensional ℝ E]

theorem scr_L0 : scr (L0 : E → ℝ) = fun x => -x := by
  funext x
  have := (FlowVarW.score_L0 (E := E)).grad x
  rw [scr, this.gradient, neg_neg]

theorem Hess_L0 (x : E) : Hess (L0 : E → ℝ) x = ContinuousLinearMap.id ℝ E := by
  have : gradient (L0 : E → ℝ) = id := by
    funext x
    have := congrFun (scr_L0 (E := E)) x
    rw [scr, neg_inj] at this
    exact this
  rw [Hess, this]; exact fderiv_id

/-- `φ^DKD = -1/24 + c m/12` on the Gaussian. -/
theorem phiD_L0 (z : Phase E) : phiD (Hess L0) (scr L0) (cod E : ℝ)⁻¹ z.1 z.2 =
    -(1 / 24) + (cod E : ℝ)⁻¹ / 12 * mm z := by
  have h1 : ⟪(z.2 : E), Hess L0 z.1 z.2⟫ = 1 := by
    rw [Hess_L0, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, norm_dir]; norm_num
  rw [phiD, h1, perp_eq, scr_L0, norm_neg, inner_neg_left, neg_sq, mm, qq]; ring

omit [FiniteDimensional ℝ E] in
theorem split_sq (y : E) (a : ℝ) (u : Dir E) : ‖y + a • (u : E)‖ ^ 2 = ‖y‖ ^ 2 + 2 * a * ⟪y, (u : E)⟫ + a ^ 2 ∧
    ⟪y + a • (u : E), (u : E)⟫ = ⟪y, (u : E)⟫ + a := by
  constructor
  · rw [norm_add_sq_real, norm_smul, norm_dir, mul_one, inner_smul_right, Real.norm_eq_abs, sq_abs]; ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_dir]; ring

end gauss

end RTS.ShadowGauss
