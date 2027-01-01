import RTS.Dynamics.GaussianEnergy.MartsEnergyError
import RTS.Dynamics.ProductTargets.CoupledAgainstLeapfrog

/-!
# A product target in the variables of its coordinates (paper: `thm:product`)

`sv` is the score of the product target, `LD` is its potential, and `co` gives the coordinates `(x_i, √D u_i)` of a state `(x, u)`.
-/

open Real Finset
open scoped RealInnerProductSpace

namespace RTS.SamplerRun

open Sampler LeapMap PairLaw KickStep Coarse MartsLimit

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ} {n : ℕ}

/-- The score of the product target. -/
noncomputable def sv (s : ℝ → ℝ) (x : Sp n) : Sp n := WithLp.toLp 2 fun i => s (x i)

theorem sv_apply (x : Sp n) (i : Fin (n + 1)) : sv s x i = s (x i) := rfl

/-- The potential of the product target, with a constant `b` per coordinate. -/
noncomputable def LD (L : ℝ → ℝ) (b : ℝ) (x : Sp n) : ℝ := ∑ i, (L (x i) + b)

/-- The coordinates `(x_i, √D u_i)`. -/
noncomputable def co (z : Phase (Sp n)) (i : Fin (n + 1)) : LeapMap.Z := (z.1 i, √((n : ℝ) + 1) * (z.2 : Sp n) i)

theorem avg_eq (f : Fin (n + 1) → ℝ) : avg f = (∑ i, f i) / ((n : ℝ) + 1) := by
  unfold avg; rw [Fintype.card_fin]; push_cast; rfl

theorem inner_sum (x y : Sp n) : ⟪x, y⟫ = ∑ i, x i * y i := by
  rw [PiLp.inner_apply]; exact sum_congr rfl fun i _ => by simp [mul_comm]

theorem norm_sum (x : Sp n) : ‖x‖ ^ 2 = ∑ i, x i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sum]; exact sum_congr rfl fun i _ => by ring

end RTS.SamplerRun
