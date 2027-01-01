import RTS.Dynamics.ProductTargets.LeapfrogCoordinate

/-!
# The stationary law of one coordinate (paper: `thm:product`)

`mu`: the law `Z⁻¹ e^{-L} ⊗ N(0,1)` of a coordinate. `En`: the energy of a coordinate.
-/

open Real MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace RTS.PairLaw

open LeapMap

variable {L s s1 s2 s3 : ℝ → ℝ} {M : ℝ}

/-- The law of a coordinate and its velocity. -/
noncomputable def mu (L : ℝ → ℝ) : Measure Z := ((volume : Measure ℝ).tilted fun x => -L x).prod (gaussianReal 0 1)

/-- The energy of a coordinate. -/
noncomputable def En (L : ℝ → ℝ) (z : Z) : ℝ := L z.1 + z.2 ^ 2 / 2

theorem gauss_pow (k : ℕ) : Integrable (fun v : ℝ => (1 + |v|) ^ k) (gaussianReal 0 1) := by
  have h : MemLp (fun v : ℝ => 1 + |v|) k (gaussianReal 0 1) := by
    refine (memLp_const 1).add ?_
    exact (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ENNReal) (by simp)).norm
  refine (integrable_norm_iff (by fun_prop)).mp (h.integrable_norm_pow'.congr (.of_forall fun x => ?_))
  simp

end RTS.PairLaw
