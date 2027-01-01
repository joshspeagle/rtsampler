import RTS.Dynamics.Flow.FrequencyLaplacian
import RTS.Bias.ShortTrajectories.ShortLengthsFromOne

/-!
# Functions with at most exponential growth in the position (paper: `thm:clean-general`)

* `Ex G`: `G` is continuous on the phase space and grows at most exponentially in the position. Such functions are square integrable (`Ex.mem`).
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal ContDiff Laplacian

namespace RTS.GapExp

open Sampler FlowMap BiasTame BiasSource BiasKernel BiasMain BiasPot GapSmall ShadowWord
open ShadowDensity (fld)
open ShadowThm (scr Hess)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- Continuous functions on the phase space that grow at most exponentially in the position. -/
def Ex (G : Phase E → ℝ) : Prop := Continuous G ∧ ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z, |G z| ≤ A * exp (B * ‖z.1‖)

variable [Nontrivial E]

theorem Ex.mem (h : Tame L m b M Γ γ) {F : Phase E → ℝ} (hF : Ex F) : MemLp F 2 (rho L) := by
  obtain ⟨k, A, B, A0, B0, H⟩ := hF
  rw [memLp_two_iff_integrable_sq k.aestronglyMeasurable]
  have i : Integrable (fun z : Phase E => A ^ 2 * exp (2 * B * ‖z.1‖)) (rho L) :=
    ((mp_pos (L := L)).integrable_comp (g := fun x : E => exp (2 * B * ‖x‖)) (by fun_prop)).mpr (h.expint (2 * B)) |>.const_mul _
  refine i.mono' (k.pow 2).aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  calc _ ≤ (A * exp (B * ‖z.1‖)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (H z) 2
    _ = _ := by rw [mul_pow, ← exp_nat_mul]; congr 2; push_cast; ring

end RTS.GapExp
