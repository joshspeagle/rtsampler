import RTS.Bias.RandomLength.RandomSchemeEveryTarget
import RTS.Bias.NoisySchemes.ScoreEvaluationMean

/-!
# The noise shift of other splittings for every regular target (paper: `prop:noisy-scheme`)

Every statement holds for every regular target in dimension `D ≥ 2` and every trajectory length `S > 0`.

* `noisy_any`: the chains whose steps are drawn from finitely many palindromic steps, with noisy scores and shared end kicks,
  are uniformly ergodic, the bias of the stationary law is `h² ∑ p_j ⟨a_j, f⟩ + κ̄ η Cov(f, L) + o(h²)`, and the noise shifts
  the means of all records inside a trajectory by the same `κ̄ η Cov(f, L)` up to `o(h²)`. If the target is radial, then the
  stationary laws are invariant under rotations.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace RTS.NanyScheme

open Sampler Existence FlowMap FlowSteps ShadowThm ShadowDensity ShadowWord BiasKernel BiasMain BiasTame BiasSource BiasRun
    BiasDrift MixtWord BiasPot
open BiasErgodic BiasHarris BiasAbstract MixtBias MixtLimit BiasGauss
open NmixWord NmixMerge NmixLocal NmixSum NmixChain NmixScheme NmixConst NmixMain NanyErg NanyMix
open BiasNoise (Pot covL)
open GaussianStart (L0)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L : E → ℝ} {m b M Γ γ S Sg lam : ℝ}

section general

variable [Nontrivial E] {J : Type} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J)
    [IsProbabilityMeasure P] {α : J → ℝ} {T : J → List Sub}

/-- **`prop:noisy-scheme`(i), (ii), (iv)** for every regular target in dimension `D ≥ 2` and every `S > 0`. Every step draws its
scheme with probability `P {j}`, independently of everything else, and end kicks that meet share one evaluation. The last clause
is the invariance under rotations for radial targets. -/
theorem noisy_any (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hT : ∀ j, Stp (α j) (T j)) (S0 : 0 < S) (Sg0 : 0 ≤ Sg)
    (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : J → E → ℝ,
      (∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Erg (Xk L α T S K σ P) (wt lam) C ρ M' (μ K σ)) ∧
      (∀ j, Pot L S lam (src L (fw (α j) (T j)) S) (a j)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L +
          nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2) ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ (n : ℕ) (o : Option J), n + o.toList.length ≤ K → ∀ r,
          0 ≤ r → r ≤ 1 →
        ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, rc L α T P S K σ n o r f x ∂μ K σ - ∫ x, rc L α T P S K 0 n o r f x ∂μ K 0 -
            (S / K) ^ 2 * (nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2) ∧
      ((∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) → ∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ g : E ≃ₗᵢ[ℝ] E, (μ K σ).map g = μ K σ) := by
  obtain ⟨q, K₁, C, ρ, M₁, K₀, H⟩ := erg_any (Sg := Sg) P h hD hT S0 Sg0 l0
  have H' : ∀ K ≥ K₀, ∀ σ, 0 ≤ σ → σ ≤ Sg → Drift (Xk L α T S K σ P) (wt lam) q K₁ ∧
      ∃ μ, Erg (Xk L α T S K σ P) (wt lam) C ρ M₁ μ ∧
        ((∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) → ∀ g : E ≃ₗᵢ[ℝ] E, μ.map g = μ) := fun K hK σ σ0 σ1 =>
    H K hK σ (by rw [abs_of_nonneg σ0]; exact σ1)
  choose! μ hμ using fun K hK σ σ0 σ1 => (H' K hK σ σ0 σ1).2
  choose a ha using fun j => pot_any h hD (stp_scheme h hD (hT j)) S0 l0
  have B : ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ σ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∑ j, P.real {j} * ∫ x, a j x * f x ∂pos L +
        nn⁻¹ * σ ^ 2 / 12 * kb α T P * covL L f)| ≤ ε * (S / K) ^ 2 := fun ε ε0 =>
    bias_x P h hD hT S0 Sg0 l0 (fun K hK σ σ0 σ1 => (H' K hK σ σ0 σ1).1) (fun K hK σ σ0 σ1 => (hμ K hK σ σ0 σ1).1) ha ε0
  exact ⟨C, ρ, M₁, K₀, μ, a, fun K hK σ σ0 σ1 => (hμ K hK σ σ0 σ1).1, ha, fun ε ε0 => eventually_atTop.mp (B ε ε0),
    fun ε ε0 => eventually_atTop.mp (record_shift P h hD hT S0 Sg0 l0 ha B ε0), fun hrot K hK σ σ0 σ1 g =>
      (hμ K hK σ σ0 σ1).2 hrot g⟩

end general

end RTS.NanyScheme
