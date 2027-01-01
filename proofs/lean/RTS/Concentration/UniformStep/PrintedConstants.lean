import RTS.Concentration.GeneralCovariance.CovCoreDecrease
import RTS.Concentration.GeneralCovariance.CovLocalPowers
import RTS.Concentration.GeneralCovariance.CovFarDrift

/-!
# The constants of a lemma on the noisy chain, as printed (paper: `lem:unif-far`)

The paper prints the weight `C₂ = 72/γn`. The theorem below inserts the printed values of the free numbers.

* `far_printed`: `StepUFarDrift.far_drift` with `C₃ = min 1 (a₀/16)`, `L = 3 (C₂ + C₃)` and the age term `C₃ τ/2`.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.RevMConst

section drift
open Sampler NoisyStep DstarNear DstarMoments DstarKick DstarState StepMoments CoordDrift
open DstarRadial (ph ph_mono ph_zero ph_of_nonneg cosh_step cosh_add_le cos_le)
open DstarIncr
open DstarFar (unit_of)
open DstarFarDrift (mid_norm)
open StepUNoise StepURadial StepUFar StepUFarDrift

/-- **`lem:unif-far`(i)** with the printed constants. -/
theorem far_printed {γn Γ a₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (ha : 0 < a₀) :
    ∃ l C h₁ : ℝ, 6 + 3 * (72 / γn + min 1 (a₀ / 16)) + min 1 (a₀ / 16) / 2 ≤ l ∧ 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ C', 0 ≤ C' ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ →
    ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ → ∀ s : E × Dir E,
      Integrable (fun ω => fq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h τ' (stepK h σ d κ ν K (s, ω))) (NL E) ∧
      ∫ ω, fq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h τ' (stepK h σ d κ ν K (s, ω)) ∂NL E ≤ fq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h τ s - h / 16 * sinh (yq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h τ s) +
        (C * h ^ 2 + C' * (h / d ^ 2)) * fq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h τ s :=
  far_drift hγ hΓ (by positivity) (by positivity) (by
    rw [div_le_iff₀ ha]; linarith [min_le_right (1 : ℝ) (a₀ / 16)])

end drift

end RTS.RevMConst
