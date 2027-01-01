import RTS.Directional.DirectionalLimit.DirectionalThermostat
import RTS.Langevin.GeneralTargets.LipschitzScoreSize

/-!
# The acceptance rate of the ray tracer on general targets: definitions
(paper: `thm:acceptance`)

The target is `e^{-U}` on a space of dimension `D`, with the score `s = -∇U`. The Hessian is bounded by `M`, and its Frobenius norm has
the Lipschitz constant `N`. No independence and no convexity is assumed. The theorem bounds the rejection rate of a trajectory of `K` DKD
steps of arc `h` in the stationary law by `C (M^{3/2} + N) K h³ / D`, with a numerical constant `C`.

How the modules fit together:
* `AccTele`: `K` steps reject at most `K` times as often as one step.
* `AccMid`: one step as a comparison at its midpoint `y`. Let `w` be the direction after half of the kick. The rejection rate of one step is
  the asymmetry of `exp (-av U s (h/2) y w)` under `w ↦ -w`, integrated over `y` and `w`.
* `AccSphere`: calculus on the unit sphere (Poincaré inequality, divergence theorem).
* `AccPoint`: the asymmetry at a fixed midpoint (`total_sharp`).
* `AccMain`: the moments of the score and the theorem.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.AccDefs

open Sampler GelScore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The squared Frobenius norm of a linear map. -/
noncomputable def fro (A : E →L[ℝ] E) : ℝ := ∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖ ^ 2

theorem fro_nonneg (A : E →L[ℝ] E) : 0 ≤ fro A := Finset.sum_nonneg fun _ _ => sq_nonneg _

variable [MeasurableSpace E] [BorelSpace E]

/-- **The class of targets.** The potential `U` has three continuous derivatives, its gradient `-s` has the Lipschitz constant `M`, its Hessian
has the Lipschitz constant `N` in the Frobenius norm, and `e^{-U}` is integrable. -/
structure Smo (U : E → ℝ) (s : E → E) (M N : ℝ) : Prop extends Tar U s M where
  C2 : ContDiff ℝ 2 s
  N0 : 0 ≤ N
  hes : ∀ x y, fro (fderiv ℝ s x - fderiv ℝ s y) ≤ (N * ‖x - y‖) ^ 2

/-- The kick field `s / (D - 1)`. -/
noncomputable def fld (s : E → E) : Unit → E → E := fun _ x => (cod E : ℝ)⁻¹ • s x

/-- The sub-moves of a trajectory of `K` DKD steps of arc `h`. -/
noncomputable def traj (h : ℝ) (K : ℕ) : List (Sub × Unit) := moves (DKD h) fun _ : Fin K => ()

/-- The energy error `W` of the trajectory from `z`. -/
noncomputable def en (U : E → ℝ) (s : E → E) (h : ℝ) (K : ℕ) : Phase E → ℝ := energy U (fld s) (traj h K)

/-- The stationary law: the target for the position and the uniform law for the direction. -/
noncomputable def stat (U : E → ℝ) : Measure (Phase E) := (law U).prod (unif E)

/-- **The acceptance rate** `E min(1, e^{-W})` of a trajectory in the stationary law. -/
noncomputable def pacc (U : E → ℝ) (s : E → E) (h : ℝ) (K : ℕ) : ℝ := ∫ z, min 1 (exp (-en U s h K z)) ∂stat U

/-- The direction `w` after a kick of arc `r` with the field at `y`. -/
noncomputable def kk (s : E → E) (r : ℝ) (y : E) (w : Dir E) : Dir E := KK (r • fld s () y) w

/-- The potential on the sphere of directions at the midpoint `y`: the potential at the end point `y + r K_r w`, and the logarithm of the
Jacobian of the kick of arc `r`. The energy error of a step of arc `2 r` with the midpoint `y` is `av w - av (-w)`, where `w` is the direction
after half of the kick. -/
noncomputable def av (U : E → ℝ) (s : E → E) (r : ℝ) (y : E) (w : Dir E) : ℝ :=
  U (y + r • (kk s r y w : E)) + (cod E : ℝ) * log (ZK (r • fld s () y) w)

/-- The rapidity `δ` of the kick of arc `r` at `y`. -/
noncomputable def dl (s : E → E) (r : ℝ) (y : E) : ℝ := r * ‖s y‖ / cod E

/-- The bound for the gradient of `av` on the sphere, up to a numerical factor. -/
noncomputable def gz (M : ℝ) (s : E → E) (r : ℝ) (y : E) : ℝ := r ^ 2 * (M + ‖s y‖ ^ 2 / cod E)

end RTS.AccDefs
