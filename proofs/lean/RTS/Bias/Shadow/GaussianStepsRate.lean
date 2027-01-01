import RTS.Bias.Shadow.ShadowGaussianFourthOrder
import RTS.Dynamics.GaussianPlane.RadiusCosineChain

/-!
# Taylor's formula of order three

`taylor3`: if the third derivative is at most `M`, the remainder of the Taylor polynomial of degree two is at most `M |t|³`.
-/

open Real Set Filter Topology
open scoped RealInnerProductSpace
open RTS.ShadowTaylor RTS.ShadowDensity RTS.Sampler RTS.FlowSteps RTS.FlowMap RTS.ShadowThm RTS.GaussianStart
open RTS.ShadowGauss RTS.RadialChain

namespace RTS.ShadowRate

/-- Taylor's formula of order three. -/
theorem taylor3 {f f1 f2 f3 : ℝ → ℝ} {t M : ℝ} (hM : 0 ≤ M) (h0 : ∀ u, |u| ≤ |t| → HasDerivAt f (f1 u) u)
    (h1 : ∀ u, |u| ≤ |t| → HasDerivAt f1 (f2 u) u) (h2 : ∀ u, |u| ≤ |t| → HasDerivAt f2 (f3 u) u)
    (hb : ∀ u, |u| ≤ |t| → |f3 u| ≤ M) : |f t - (f 0 + t * f1 0 + t ^ 2 / 2 * f2 0)| ≤ M * |t| ^ 3 := by
  have a2 : ∀ u, |u| ≤ |t| → |f2 u - f2 0| ≤ M * |u| ^ 1 := fun u hu =>
    gain_abs (p := fun _ => f2 0) (p' := fun _ => 0) 0 hM (fun v hv => h2 v (hv.trans hu))
      (fun v => hasDerivAt_const v _) rfl fun v hv => by simpa using hb v (hv.trans hu)
  have a1 : ∀ u, |u| ≤ |t| → |f1 u - (f1 0 + u * f2 0)| ≤ M * |u| ^ 2 := fun u hu =>
    gain_abs (p := fun u => f1 0 + u * f2 0) (p' := fun _ => f2 0) 1 hM (fun v hv => h1 v (hv.trans hu))
      (fun v => by simpa using ((hasDerivAt_id v).mul_const (f2 0)).const_add (f1 0)) (by simp)
      fun v hv => a2 v (hv.trans hu)
  refine gain_abs (p := fun u => f 0 + u * f1 0 + u ^ 2 / 2 * f2 0) (p' := fun u => f1 0 + u * f2 0) 2 hM h0
    (fun v => ?_) (by simp) a1
  have := (((hasDerivAt_id v).mul_const (f1 0)).const_add (f 0)).fun_add
    ((((hasDerivAt_pow 2 v).div_const 2)).mul_const (f2 0))
  refine this.congr_deriv ?_
  norm_num

end RTS.ShadowRate
