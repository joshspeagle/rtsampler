import RTS.Bias.EveryLength.VisitOpenSets
import RTS.Bias.EveryLength.TwoTrajectoriesCommonPart

/-!
# Two trajectories from a point of full rank cover an open set (paper: `thm:every-length`, common part)

`full_open`: the map from the two directions to the end of the second trajectory is nearly linear there, so its image contains a ball.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory Metric
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasDoeb

open Sampler ClasReach ClasVisit NoisyStep BiasKernel GapNoiseDoeblin ZigRev ZigNoise ZigSec ClasSlice ClasPair ClasLocal

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Two trajectories from a point of full rank cover an open set. -/
theorem full_open [Nontrivial E] {φ : Phase E → Phase E} {x₀ : E} {e₁ e₂ : Dir E} {P₁ P₂ : E →L[ℝ] E} {Λ : E ≃L[ℝ] E} {ρ κ : ℝ} (H : Full φ x₀ e₁ e₂ P₁ P₂ Λ ρ κ) :
    ∃ W : Set E, IsOpen W ∧ W.Nonempty ∧ ∀ w ∈ W, Two φ x₀ w := by
  obtain ⟨G, hG⟩ : ∃ G : E → E, G = Gm φ φ e₁ e₂ P₁ P₂ x₀ 0 0 := ⟨_, rfl⟩
  have ap : ApproximatesLinearOn G (Λ : E →L[ℝ] E) (closedBall 0 ρ) ⟨κ, H.κ0⟩ := fun a ha a' ha' => by
    rw [hG]; exact H.lin a (mem_closedBall_zero_iff.mp ha) a' (mem_closedBall_zero_iff.mp ha')
  have sj := ap.surjOn_closedBall_of_nonlinearRightInverse Λ.toNonlinearRightInverse H.ρ0.le subset_rfl
  have nn : ((Λ.toNonlinearRightInverse.nnnorm : ℝ≥0) : ℝ) = ‖(Λ.symm : E →L[ℝ] E)‖ := rfl
  rw [nn] at sj
  have n0 : 0 < ‖(Λ.symm : E →L[ℝ] E)‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have : Λ.symm v = 0 := by have := congrArg (fun f : E →L[ℝ] E => f v) h; simpa using this
    exact hv (by simpa using this)
  have κn : κ < ‖(Λ.symm : E →L[ℝ] E)‖⁻¹ := by rw [← one_div, lt_div_iff₀ n0]; exact H.κ1
  have r0 : 0 < (‖(Λ.symm : E →L[ℝ] E)‖⁻¹ - κ) * ρ := mul_pos (by linarith) H.ρ0
  refine ⟨ball (G 0) ((‖(Λ.symm : E →L[ℝ] E)‖⁻¹ - κ) * ρ), isOpen_ball, ⟨G 0, mem_ball_self r0⟩, fun w hw => ?_⟩
  obtain ⟨a, -, ha⟩ := sj (ball_subset_closedBall hw)
  rw [hG] at ha
  exact ⟨_, _, ha⟩

end RTS.ClasDoeb
