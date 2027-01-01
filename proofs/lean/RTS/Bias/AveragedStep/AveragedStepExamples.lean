import RTS.Bias.AveragedStep.TemperedOneStep
import RTS.Directional.GaussianNoise.GaussianIntegrationByParts

/-!
# One averaged step on the standard Gaussian (paper: `thm:onestep`)

The target is the standard Gaussian `L0`. All hypotheses hold and `e₄` vanishes, so the remainder of `thm:onestep` is `O((1 + σ²) h⁵)`.
-/

open Real MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace ENNReal Nat ContDiff

namespace RTS.AvgExample

open Sampler AvgStep AvgSource AvgOneStep AvgTemper AvgFriction AvgG4 AvgFourth ShadowThm GaussianStart FlowSteps
open FlowMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "nn" => (cod E : ℝ)

theorem cd_L0 {n : WithTop ℕ∞} : ContDiff ℝ n (L0 : E → ℝ) :=
  ((contDiff_norm_sq ℝ).div_const 2).add contDiff_const

variable [MeasurableSpace E] [BorelSpace E]

theorem int_L0 : Integrable fun x : E => exp (-L0 x) := by
  simpa using (GaussIBP.integrable_gauss (E := E) fun _ => (1 : ℝ)).mp (integrable_const _)

/-- `e₄` vanishes for the standard Gaussian. -/
theorem e4_gauss (hD : 2 ≤ Module.finrank ℝ E) (x : E) (u : Dir E) : e4 L0 x u = 0 := by
  refine (e4_zero_iff cd_L0 hD int_L0).mpr ⟨1, one_pos, 0, Module.finrank ℝ E / 2 * log (2 * π), fun x => ?_⟩ x u
  unfold L0; rw [sub_zero]; ring

/-- **`thm:onestep` for the standard Gaussian.** The remainder is `O(h⁵) + O(σ² h⁵)`. -/
theorem onestep_gauss (hD : 2 ≤ Module.finrank ℝ E) (m : ℝ) {R : ℝ} (R0 : 0 ≤ R) {Sg : ℝ} (S0 : 0 ≤ Sg) :
    ∃ C h₀, 0 ≤ C ∧ 0 < h₀ ∧ ∀ (z : Phase E) (h σ : ℝ), ‖z.1‖ ≤ R → 0 < h → h ≤ h₀ → 0 ≤ σ → σ ≤ Sg →
      ∃ r₀ r₁, |r₀| ≤ C * h ^ 5 ∧ |r₁| ≤ C * h ^ 5 ∧
        dens nn⁻¹ σ (scr L0) (dkd h) (rhoEta L0 m (nn⁻¹ * σ ^ 2 * h ^ 2 / 12) h) z =
          rhoEta L0 m (nn⁻¹ * σ ^ 2 * h ^ 2 / 12) h z * (1 + r₀ + σ ^ 2 * r₁) := by
  obtain ⟨C, h₀, C0, hp, H⟩ := onestep (E := E) cd_L0 hD m R0 S0
  refine ⟨C, h₀, C0, hp, fun z h σ hz h0 h1 s0 s1 => ?_⟩
  obtain ⟨-, b0, r₁, b1, e⟩ := H z h σ hz h0 h1 s0 s1
  refine ⟨rC L0 h z, r₁, b0, b1, ?_⟩
  rw [e, e4_gauss hD, mul_zero, add_zero]

end RTS.AvgExample
