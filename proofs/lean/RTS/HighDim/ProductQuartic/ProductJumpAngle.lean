import RTS.HighDim.ProductQuartic.QuarticVariancePositive
import RTS.Dynamics.GaussianEnergy.OptimalAcceptance

/-!
# The expected squared jump and the choice of the angle (paper: `res:product-quartic`(iii))

`Jp`: the mean squared displacement `J(θ) = E[(X_θ - X_0)²]` over the orbital angle `θ`, where `X` is the free motion of one
coordinate from the stationary law. `tune`: for a Gaussian
acceptance law
`2 Φ(-ℓ² √G / 2)` the best step at a fixed angle satisfies `ℓ⁴ G = w²` with one number `w`, and the best efficiency is
proportional to
`J / (θ G^{1/4})`.
-/

open Real MeasureTheory Measure ProbabilityTheory Metric Set Filter Topology
open scoped ENNReal

namespace RTS.MeanJump

open Sampler MartsLimit MeanStart MeanResponse MeanDuhamel MeanCorrelation MeanField
open SamplerRun (sv LD co)
open KickStep (avg)
open PairLaw (mu En)
open MeanFree (Po X phi phi_zero)

variable {L l l1 : ℝ → ℝ} {n : ℕ} {ε : ℝ}

/-- The mean squared displacement of the free motion of one coordinate. -/
noncomputable def Jp (L l : ℝ → ℝ) (θ : ℝ) : ℝ := ∫ y, ((phi l θ y).1 - y.1) ^ 2 ∂mu L

/-- The position is an observable if it grows slower than `exp (ε L₁)` for every `ε > 0`. -/
theorem fst_obs (P : Po L l l1) (hx : ∀ ε > 0, ∃ C, ∀ x, |x| ≤ C * exp (ε * L x)) : Obs L fun y => y.1 := by
  have d : ∀ z : LeapMap.Z, fderiv ℝ (fun y : LeapMap.Z => y.1) z = ContinuousLinearMap.fst ℝ ℝ ℝ :=
    fun z => hasFDerivAt_fst.fderiv
  refine ⟨contDiff_fst, ⟨continuous_fst.comp continuous_snd, fun Θ ε hε => ?_⟩, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hx ε hε
    refine ⟨|C|, abs_nonneg _, fun _ _ z => (hC z.1).trans ?_⟩
    have : ε * L z.1 ≤ ε * En L z := by rw [En]; nlinarith [mul_nonneg hε.le (sq_nonneg z.2)]
    calc C * exp (ε * L z.1) ≤ |C| * exp (ε * L z.1) := by gcongr; exact le_abs_self _
      _ ≤ _ := by gcongr
  · simp only [d]; simpa using Fam.one P
  · simp only [d]; simpa using Fam.const P 0

variable {h : LeapMap.Z → ℝ}

/-! ### The choice of the step and of the angle -/

/-- **`res:product-quartic`(iii), the step of the adjusted sampler**: one number `w`, the root of `Φ(-w/2) = w Φ'(w/2)`,
serves every
target. If the acceptance rate at the step `h_⊥ = ℓ D^{-1/4}` is `2 Φ(-ℓ² √G / 2)`, then the expected squared jump per
gradient, proportional to
`ℓ · 2 Φ(-ℓ² √G / 2) · J / θ`, is at most `2 Φ(-w/2) √w · J / (θ G^{1/4})`, with equality only at `ℓ⁴ = w² / G`. -/
theorem tune : ∃ w, 0 < w ∧ Tuning.Phi (-w / 2) = w * Tuning.phi (w / 2) ∧ ∀ G J θ ℓ : ℝ, 0 < G → 0 < J → 0 < θ → 0 < ℓ →
    ℓ * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) * J / θ ≤ 2 * Tuning.Phi (-w / 2) * √w * (J / (θ * √(√G))) ∧
      (ℓ * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) * J / θ = 2 * Tuning.Phi (-w / 2) * √w * (J / (θ * √(√G))) ↔
      ℓ ^ 4 = w ^ 2 / G) := by
  obtain ⟨w, w0, hw, k⟩ := Tuning.optimal_tuning
  refine ⟨w, w0, hw, fun G J θ ℓ hG hJ hθ hℓ => ?_⟩
  obtain ⟨a, b⟩ := k G π ℓ hG pi_pos (by rw [cos_pi]; norm_num) hℓ
  have q0 : 0 < √(√G) := sqrt_pos.mpr (sqrt_pos.mpr hG)
  have p0 := pi_pos
  have e1 : ℓ * (2 * Tuning.Phi (-√(ℓ ^ 4 * G) / 2)) * J / θ = Tuning.eff G π ℓ * (π * J / (4 * θ)) := by
    rw [Tuning.eff, cos_pi]; field_simp; ring
  have e2 : 2 * Tuning.Phi (-w / 2) * √w * (J / (θ * √(√G))) =
      2 * (2 * Tuning.Phi (-w / 2)) * √w * (1 - cos π) / (π * √(√G)) * (π * J / (4 * θ)) := by
    rw [cos_pi]; field_simp; ring
  have c0 : 0 < π * J / (4 * θ) := by positivity
  rw [e1, e2]
  exact ⟨mul_le_mul_of_nonneg_right a c0.le, by rw [← b]; exact ⟨fun h => mul_right_cancel₀ c0.ne' h, fun h => by rw [h]⟩⟩

end RTS.MeanJump
