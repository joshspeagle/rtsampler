import RTS.Optimality.StrongBatchNoise.StrongNoiseOneStep
import RTS.Directional.MiniBatchStep.MiniBatchEnergyBound

/-!
# The energy in the regime of strong noise (paper: `thm:strong-general`)

The kick changes the velocity by `r` and is followed by half a drift and a refresh. `change` bounds the change of the energy in such a step
(`nxt`) by a part of second order, a part that is linear in the noise `ξ` of the refresh, and `σ² |ξ|²`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.StrnDrift

open StepLyap GrowWeight GrowAverage GrowEnergy ChainStep RefreshExpansion StrnExpand StepSplitting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {s g : E → E} {W : E → ℝ} {γr γn a κ K L C : ℝ}

/-- The state after a kick that changes the velocity by `r`, between two half drifts, and a refresh. -/
noncomputable def nxt (h c σ : ℝ) (z : E × E) (r ξ : E) : E × E := (z.1 + h • z.2 + (h / 2) • r, c • (z.2 + r) + σ • ξ)

theorem change {γ : ℝ} (H : Conf s g W γ a κ K L C) (h c σ : ℝ) (z : E × E) (r ξ : E) :
    Vq a W (nxt h c σ z r ξ) - Vq a W z ≤
      (2 * (c - 1 + a * h) * ⟪z.2 + a • z.1, z.2⟫ + h * ⟪z.2, g z.1⟫ +
          ⟪r, (2 * (c + a * h / 2)) • (z.2 + a • z.1) + (h / 2) • g z.1⟫ +
          (‖(c - 1 + a * h) • z.2 + (c + a * h / 2) • r‖ ^ 2 + L * ‖h • z.2 + (h / 2) • r‖ ^ 2)) +
        ⟪ξ, (2 * σ) • (z.2 + a • z.1 + ((c - 1 + a * h) • z.2 + (c + a * h / 2) • r))⟫ + σ ^ 2 * ‖ξ‖ ^ 2 := by
  obtain ⟨x, v⟩ := z
  obtain ⟨p, hp⟩ : ∃ p, p = v + a • x := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = (c - 1 + a * h) • v + (c + a * h / 2) • r := ⟨_, rfl⟩
  have e : c • (v + r) + σ • ξ + a • (x + h • v + (h / 2) • r) = p + d + σ • ξ := by rw [hp, hd]; module
  have t := H.tay x (h • v + (h / 2) • r)
  rw [← add_assoc] at t
  simp only [Vq, nxt]
  rw [← hp, ← hd, e, norm_add_sq_real (p + d), norm_add_sq_real p d, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have i1 : ⟪p, d⟫ = (c - 1 + a * h) * ⟪p, v⟫ + (c + a * h / 2) * ⟪r, p⟫ := by
    rw [hd, inner_add_right, inner_smul_right, inner_smul_right, real_inner_comm r p]
  have i2 : ⟪h • v + (h / 2) • r, g x⟫ = h * ⟪v, g x⟫ + h / 2 * ⟪r, g x⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have i3 : ⟪r, (2 * (c + a * h / 2)) • p + (h / 2) • g x⟫ = 2 * (c + a * h / 2) * ⟪r, p⟫ + h / 2 * ⟪r, g x⟫ := by
    rw [inner_add_right, inner_smul_right, inner_smul_right]
  have i4 : ⟪ξ, (2 * σ) • (p + d)⟫ = 2 * ⟪p + d, σ • ξ⟫ := by
    rw [inner_smul_right, inner_smul_right, real_inner_comm]; ring
  rw [i2] at t
  rw [i1, i3, i4]
  linarith

end RTS.StrnDrift
