import RTS.Dynamics.Step.ExactKick

/-!
# Smoothness of the kick (paper: `thm:kick`)
-/

open Real Set MeasureTheory
open scoped RealInnerProductSpace

namespace RTS.KickMore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {e u : E}

/-- `thm:kick`(iii): the kick is smooth near the unit sphere. Its inverse is the kick of opposite
rapidity (`kick_neg_kick`), so it is a diffeomorphism. -/
theorem contDiffAt_kick (δ : ℝ) (he : ‖e‖ = 1) (hu : ‖u‖ = 1) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k (kick δ e) u := by
  have hZ := (Z_pos δ he hu).ne'
  refine ContDiffAt.smul (ContDiffAt.inv ?_ hZ) ?_
  · exact contDiffAt_const.add ((contDiffAt_id.inner ℝ contDiffAt_const).mul contDiffAt_const)
  · exact contDiffAt_id.add ((contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_id.inner ℝ contDiffAt_const))).smul contDiffAt_const)

end RTS.KickMore
