import RTS.Concentration.GeneralCovariance.CovCoreDecrease
import RTS.Concentration.GeneralCovariance.CovLocalPowers
import RTS.Concentration.GeneralCovariance.CovFarDrift

/-!
# The constants of three lemmas on the noisy chain, as printed (paper: `lem:unif-local`, `lem:unif-core`, `lem:unif-far`)

The paper prints the rate `θ/32` and the weight `C₂ = 72/γn`. The theorems below insert the printed values of the free numbers.

* `th_ok`, `local_printed`: the printed `θ` satisfies the conditions of `StepULocal.local_powK`, and the bound holds with it.
* `ep_ok`, `core_printed`: the printed `ε` of `lem:unif-core` satisfies the conditions of `StepUCore.core_drift`.
* `far_printed`: `StepUFarDrift.far_drift` with `C₃ = min 1 (a₀/16)`, `L = 3 (C₂ + C₃)` and the age term `C₃ τ/2`.
* `refresh_printed`: the full refresh with the same constants.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace

namespace RTS.RevMConst

section near
open Sampler NoisyStep DstarNear StepMoments LyapunovStep DstarState DstarObs DstarQuad DstarLocal
open StepUNoise StepUObs StepUQuad CoordDrift StepULocal

/-- The number `θ` of `lem:unif-local`. -/
noncomputable def th (γn Γ a₀ : ℝ) : ℝ := min (γn / (2 + (γn + Γ) ^ 2 / 2)) (a₀ / (2 + 60 * a₀))

theorem th_ok {γn Γ a₀ : ℝ} (hγ : 0 < γn) (ha : 0 < a₀) : 0 < th γn Γ a₀ ∧ th γn Γ a₀ ≤ 1 / 2 ∧
    th γn Γ a₀ * (2 + (γn + Γ) ^ 2 / 2) ≤ γn ∧ th γn Γ a₀ * (1 / a₀ + 30) ≤ 1 / 2 := by
  have a1 : th γn Γ a₀ ≤ γn / (2 + (γn + Γ) ^ 2 / 2) := min_le_left _ _
  have a2 : th γn Γ a₀ ≤ a₀ / (2 + 60 * a₀) := min_le_right _ _
  have a0 : 0 < th γn Γ a₀ := by unfold th; positivity
  rw [le_div_iff₀ (by positivity)] at a1 a2
  refine ⟨a0, by nlinarith, a1, ?_⟩
  have e : th γn Γ a₀ * (1 / a₀ + 30) = th γn Γ a₀ * (2 + 60 * a₀) / (2 * a₀) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]; linarith

/-- **`lem:unif-local`** with the printed `θ` and the printed rate. -/
theorem local_printed {γn Γ a₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (ha : 0 < a₀) :
    ∃ (r h₁ C : ℝ) (Rs : ℝ → ℝ), 0 < r ∧ r ≤ 1 ∧ 0 < h₁ ∧
    h₁ ≤ 1 ∧ (th γn Γ a₀) / 32 * h₁ ≤ 1 ∧ 0 ≤ C ∧ C * h₁ ≤ r ∧ (∀ h, 0 < h → h ≤ h₁ → |Rs h - 1| ≤ C * h ∧
      ∀ σ T, σ ^ 2 * h = 2 * γn → Fl h σ T (Rs h, 0) = (Rs h, 0)) ∧ ∀ (c' : ℝ) (k : ℕ), ∃ Ck, 0 ≤ Ck ∧ ∀ (E : Type)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ →
    ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ →
    ∀ s : E × Dir E, |(obs s).1 - 1| ≤ r → |(obs s).2| ≤ r →
      ∫ ω, qp (1 / 2 + τ' * ((th γn Γ a₀) ^ 2 / 4)) (th γn Γ a₀) ((obs (stepK h σ d κ ν K (s, ω))).1 - Rs h)
          (obs (stepK h σ d κ ν K (s, ω))).2 ^ (k + 1) ∂NL E ≤
        (1 - (th γn Γ a₀) / 32 * h) * qp (1 / 2 + τ * ((th γn Γ a₀) ^ 2 / 4)) (th γn Γ a₀) ((obs s).1 - Rs h) (obs s).2 ^ (k + 1) +
          Ck * (h / (d ^ 2) ^ (k + 1)) :=
  have H := th_ok (Γ := Γ) hγ ha
  local_powK hγ hΓ H.1 H.2.1 H.2.2.1 H.2.2.2

end near

section core
open Sampler NoisyStep DstarNear DstarState DstarObs StepMoments LyapunovStep DstarCore StepUNoise StepUObs StepUCore CoordDrift
open DstarFlow (Db)

/-- The number `ε` of `lem:unif-core`. -/
noncomputable def ep (γn Γ a₀ : ℝ) : ℝ := min (γn / (5 + (γn + Γ) ^ 2 / 2)) (a₀ / (1 + 4 * a₀))

theorem ep_ok {γn Γ a₀ : ℝ} (hγ : 0 < γn) (ha : 0 < a₀) : 0 < ep γn Γ a₀ ∧ ep γn Γ a₀ * (5 + (γn + Γ) ^ 2 / 2) ≤ γn ∧
    ep γn Γ a₀ ^ 2 ≤ γn / 2 ∧ ep γn Γ a₀ * (1 + 1 / (4 * a₀)) ≤ 1 / 4 := by
  have a1 : ep γn Γ a₀ ≤ γn / (5 + (γn + Γ) ^ 2 / 2) := min_le_left _ _
  have a2 : ep γn Γ a₀ ≤ a₀ / (1 + 4 * a₀) := min_le_right _ _
  have a0 : 0 < ep γn Γ a₀ := by unfold ep; positivity
  rw [le_div_iff₀ (by positivity)] at a1 a2
  have a4 : ep γn Γ a₀ ≤ 1 / 4 := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_pos ha (sub_pos.2 hc)]
  refine ⟨a0, a1, by nlinarith [mul_nonneg a0.le (sq_nonneg (γn + Γ)), mul_nonneg a0.le (sub_nonneg.2 a4)], ?_⟩
  have e : ep γn Γ a₀ * (1 + 1 / (4 * a₀)) = ep γn Γ a₀ * (1 + 4 * a₀) / (4 * a₀) := by field_simp; ring
  rw [e, div_le_iff₀ (by positivity)]; linarith

/-- **`lem:unif-core`(ii)** with the printed `ε`. -/
theorem core_printed {γn Γ M₂ a₀ : ℝ} (hγ : 0 < γn) (hΓ : 0 ≤ Γ) (ha : 0 < a₀) (hM₂ : 0 ≤ M₂) :
    ∃ C h₁ : ℝ, 0 ≤ C ∧ 0 < h₁ ∧ h₁ ≤ 1 ∧ ∀ c' : ℝ, ∃ C', 0 ≤ C' ∧
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : E →L[ℝ] E) (h σ d κ ν : ℝ), Reg E γn Γ h σ d κ ν → Ns K c' d → h ≤ h₁ →
    ∀ τ τ' : ℝ, 0 ≤ τ → τ ≤ τ' → τ' ≤ 1 → τ' - τ ≤ h / a₀ → ∀ s : E × Dir E,
      ∫ ω, Vt (ep γn Γ a₀) M₂ τ' (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤ Vt (ep γn Γ a₀) M₂ τ (obs s) + C * h + C' * (h / d ^ 2) ∧
      ((obs s).1 < M₂ - 1 → ∫ ω, Vt (ep γn Γ a₀) M₂ τ' (obs (stepK h σ d κ ν K (s, ω))) ∂NL E ≤
        Vt (ep γn Γ a₀) M₂ τ (obs s) - h / 2 * Db γn (ep γn Γ a₀) (obs s) + C * h ^ 2 + C' * (h / d ^ 2)) :=
  have H := ep_ok (Γ := Γ) hγ ha
  core_drift (e := ep γn Γ a₀) hγ hΓ ha hM₂ H.1 H.2.1 H.2.2.1 H.2.2.2

end core

section drift
open Sampler NoisyStep DstarNear DstarMoments DstarKick DstarState StepMoments CoordDrift
open DstarRadial (ph ph_mono ph_zero ph_of_nonneg cosh_step cosh_add_le cos_le)
open DstarIncr hiding near_incr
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

/-- **`lem:unif-far`(ii)** with the printed constants, for every `ℓ₀` of `far_printed`. -/
theorem refresh_printed {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {γn a₀ l h : ℝ} (hγ : 0 < γn) (ha : 0 < a₀)
    (hl : 6 + 3 * (72 / γn + min 1 (a₀ / 16)) + min 1 (a₀ / 16) / 2 ≤ l) (h0 : 0 < h) (h1 : h ≤ 1 / 8)
    (hB : h ≤ min 1 (a₀ / 16) / 16) (X : E) (u e : Dir E) :
    fq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h 0 (X, e) ≤
      fq (72 / γn) (min 1 (a₀ / 16)) l (min 1 (a₀ / 16) / 2) h 1 (X, u) *
        (1 + exp (1 + 3 * (72 / γn + min 1 (a₀ / 16))) * 1024 * ⟪(e : E), ‖X‖⁻¹ • X⟫ ^ 2) :=
  full_refresh (by positivity) (by positivity) rfl hl h0 h1 hB X u e

end drift

end RTS.RevMConst
