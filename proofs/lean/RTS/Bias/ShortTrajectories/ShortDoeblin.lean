import RTS.Bias.ShortTrajectories.ShortTwoTrajectories
import RTS.Bias.RadialTargets.DoeblinRadial

/-!
# Conditions on short trajectories for a Doeblin condition (paper: `thm:clean-general`, regular targets)

`Short X S κ r η δ`: near the origin the trajectory of length `S` is close to a straight line, and from every point of the ball of radius `r` a cap of
directions leads inwards by at least `η`, down to the length `5S/4`.

* `step_low`: lower bounds for two blocks of steps give their product as a lower bound for both blocks together.
* `two_dirs`: in dimension at least two a short vector is the sum of two directions.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.GapSteer

open Sampler BiasKernel GapTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The conditions on a trajectory of length `S`. -/
structure Short (X : E → Dir E → E) (S κ r η δ : ℝ) : Prop where
  meas : Measurable fun p : E × Dir E => X p.1 p.2
  pos : ∀ (x : E) (u : Dir E), ‖x‖ ≤ 4 * S → ‖X x u - x - S • (u : E)‖ ≤ κ * S
  dif : ∀ (x x' : E) (u u' : Dir E), ‖x‖ ≤ 4 * S → ‖x'‖ ≤ 4 * S →
    ‖X x u - X x' u' - (x - x') - S • ((u : E) - u')‖ ≤ κ * (‖x - x'‖ + S * ‖(u : E) - u'‖)
  inw : ∀ x : E, ‖x‖ ≤ r → ∃ u₀ : Dir E, ∀ u : Dir E, ‖(u : E) - u₀‖ ≤ δ → ‖X x u‖ ≤ max (5 / 4 * S) (‖x‖ - η)

section chain

variable {T : Kernel E E}

/-- Two blocks of steps. -/
theorem step_low {A B C : Set E} {q P : ℝ≥0∞} {n k : ℕ} (mB : MeasurableSet B) (mC : MeasurableSet C) (h1 : ∀ x ∈ A, q ≤ (T ^ n) x B)
    (h2 : ∀ y ∈ B, P ≤ (T ^ k) y C) : ∀ x ∈ A, q * P ≤ (T ^ (n + k)) x C := fun x hx => by
  rw [Kernel.pow_add_apply_eq_lintegral T n k x mC]
  calc q * P ≤ (T ^ n) x B * P := mul_le_mul' (h1 x hx) le_rfl
    _ = ∫⁻ _ in B, P ∂(T ^ n) x := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ y in B, (T ^ k) y C ∂(T ^ n) x := setLIntegral_mono' mB fun y hy => h2 y hy
    _ ≤ _ := setLIntegral_le_lintegral _ _

end chain

variable [Nontrivial E] {X : E → Dir E → E}

/-- In dimension at least two a short vector is the sum of two directions. -/
theorem two_dirs (hD : 2 ≤ Module.finrank ℝ E) (v : E) (hv : ‖v‖ ≤ 2) : ∃ u u' : Dir E, (u : E) + u' = v := by
  obtain ⟨w, hw, hwv⟩ : ∃ w : E, ‖w‖ = 1 ∧ ⟪v, w⟫ = 0 := by
    have f : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ := by
      have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
      have h2 : Module.finrank ℝ (ℝ ∙ v) ≤ 1 := (finrank_span_le_card ({v} : Set E)).trans (by simp)
      omega
    haveI := Module.nontrivial_of_finrank_pos f
    obtain ⟨w, hw⟩ := exists_ne (0 : (ℝ ∙ v)ᗮ)
    have wn : ‖(w : E)‖ ≠ 0 := by simpa using hw
    refine ⟨‖(w : E)‖⁻¹ • (w : E), by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ wn], ?_⟩
    rw [inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.2, mul_zero]
  obtain ⟨s, s0, hs⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = 1 - ‖v‖ ^ 2 / 4 := ⟨√(1 - ‖v‖ ^ 2 / 4), sqrt_nonneg _, sq_sqrt (by nlinarith [norm_nonneg v])⟩
  have n : ∀ σ : ℝ, σ ^ 2 = 1 → ‖(1 / 2 : ℝ) • v + (σ * s) • w‖ = 1 := fun σ hσ => by
    have : ‖(1 / 2 : ℝ) • v + (σ * s) • w‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right, hwv, hw]
      simp only [Real.norm_eq_abs, mul_one, mul_zero, add_zero, sq_abs]
      rw [mul_pow, sq_abs, mul_pow, hs, hσ]; ring
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  refine ⟨⟨(1 / 2 : ℝ) • v + (1 * s) • w, by simpa using n 1 (by norm_num)⟩, ⟨(1 / 2 : ℝ) • v + (-1 * s) • w, by simpa using n (-1) (by norm_num)⟩, ?_⟩
  change (1 / 2 : ℝ) • v + (1 * s) • w + ((1 / 2 : ℝ) • v + (-1 * s) • w) = v
  module

end RTS.GapSteer
