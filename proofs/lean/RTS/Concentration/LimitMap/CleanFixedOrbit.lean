import RTS.Concentration.LimitMap.CleanLimitMap
import RTS.Dynamics.Step.ExactKick

/-!
# A function with value zero and slope one at zero
-/

open Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.LimitOrbit

variable {h δ : ℝ}

theorem slope_one {f : ℝ → ℝ} (h0 : f 0 = 0) (hf : HasDerivAt f 1 0) :
    Tendsto (fun x => f x / x) (𝓝[>] 0) (𝓝 1) := by
  have := hf.tendsto_slope_zero_right
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at this
  exact this.congr fun x => by rw [inv_mul_eq_div]

end RTS.LimitOrbit
