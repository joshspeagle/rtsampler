import RTS.Concentration.UniformStep.UniformStepNearLimit

/-!
# `(R, Q)` at the midpoint of one step (`lem:unif-step`(iii), used for `thm:uniform`)
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.DstarObs

open Sampler NoisyStep DstarSmooth DstarNear DstarMoments DstarKick StepMoments StepDrift LyapunovStep DstarState

theorem norm_mid_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : ℝ) (X : E) (u : Dir E) :
    ‖mid h X u‖ ^ 2 = rr h (obs (X, u)).1 (obs (X, u)).2 := by
  simp only [obs, rr, mid]
  rw [norm_add_sq_real, inner_smul_right, norm_smul, unit_dir, mul_one, norm_eq_abs, sq_abs]; ring

theorem inner_mid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (h : ℝ) (X : E) (u : Dir E) :
    ⟪mid h X u, (u : E)⟫ = pp h (obs (X, u)).2 := by
  simp only [obs, pp, mid]
  rw [inner_add_left, inner_smul_left, real_inner_self_eq_norm_sq, unit_dir]; simp

theorem skel_smul (c l s a b p r : ℝ) : c * skel l s a b p r = skel l s (c * a) (c * b) p r := by simp only [skel]; ring

end RTS.DstarObs
