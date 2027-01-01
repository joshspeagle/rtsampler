import RTS.Concentration.LimitMap.CleanFixedOrbit

/-!
# The derivative of the limit map at its fixed point (paper: `thm:limit-chain`(i))

The derivative has the trace `2 (1 + κ(δ))`, and `κ(δ) < 0`.
-/

open Real Filter Topology
open scoped RealInnerProductSpace Matrix

namespace RTS.LimitStability

open LimitOrbit

variable {h δ : ℝ}

theorem trace_eq : (J h δ).trace = 2 * (1 + kap δ) := by rw [J, Matrix.trace_fin_two_of]; ring

theorem kap_neg (d0 : 0 < δ) : kap δ < 0 := by
  have ht : 0 < tanh (δ / 2) := tanh_pos (by linarith)
  have h2 : 0 < 1 - tanh (δ / 2) ^ 2 := by linarith [tanh_sq_lt_one (δ / 2)]
  have : 0 < 2 * tanh (δ / 2) ^ 2 + δ * tanh (δ / 2) * (1 - tanh (δ / 2) ^ 2) := by positivity
  rw [kap]; linarith

end RTS.LimitStability
