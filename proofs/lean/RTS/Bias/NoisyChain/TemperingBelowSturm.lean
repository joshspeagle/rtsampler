import RTS.Bias.NoisyChain.NoiseStatements
import RTS.Bias.GaussianRemainder.TemperingRemainderRecords

/-!
# `thm:gauss` and `prop:detemper`(ii) with the remainder below the Sturm bound

`BiasWords.gauss` has the remainder `o(h²)` at every `S > 0`, and `CausticRecord.gauss_record` has the remainder `O(h⁴ + σ² h³)` for `S < S₁ = π √((D-1)/3)`.
The stationary law of the chain and the solution of the Poisson equation are unique, so both theorems are about the same objects. `gauss` puts them together in the form of
the paper: ergodicity, every record with `o(h²)`, the trajectory ends, and the explicit remainder below `S₁` in both formulas. `detemper` does the same for the chain
whose scores are multiplied by `1 + η`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.BiasGaussRate

open Sampler FlowMap FlowSteps ShadowThm ShadowGauss BiasHarris BiasAbstract BiasKernel BiasLimit BiasTame BiasOne BiasRun BiasPath
  BiasSource BiasMain BiasPot BiasErgodic BiasExp BiasGauss BiasDrift BiasRadial GaussianStart BiasNoise

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {S Sg lam : ℝ} [Nontrivial E]

/-- On the Gaussian the Poisson equation has at most one solution in the class `Pot`. -/
theorem sol_unique (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {q a a' : E → ℝ} (ha : Pot (L0 : E → ℝ) S lam q a) (ha' : Pot (L0 : E → ℝ) S lam q a') :
    a = a' := by
  obtain ⟨q₁, K₁, -, -, -, D⟩ := drift_flow (tame_L0 (E := E)) (by omega) S0 l0
  obtain ⟨C, ρ, M', K₀, μ, b, -, Er, -⟩ := gauss_clean (E := E) hD (Or.inl rfl) S0 l0
  rw [← pos_L0] at Er
  exact ha.unique tame_L0 D Er ha'

/-- **`thm:gauss` as printed.** The scores `s(x) + σ ζ` on `N(0, I_D)`, `D ≥ 3`, every `S > 0`, `0 ≤ σ ≤ σ̄`: ergodicity with uniform constants, every record and the
trajectory ends with the remainder `o(h²)`, and for `S < S₁` the remainder `C₁ (h⁴ + σ² h³)` in both formulas. -/
theorem gauss (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → Erg (Nr (L0 : E → ℝ) S K σ 1 K) (wt lam) C ρ M' (μ K σ)) ∧ Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        (∀ k ≤ K, |∫ x, ∫ y, f y ∂Nr (L0 : E → ℝ) S K σ 1 k x ∂μ K σ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ∫ x, rcd L0 a (k * (S / K)) x * f x ∂stdGaussian E - σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 * covL L0 f| ≤ ε * (S / K) ^ 2) ∧
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E - σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 * covL L0 f| ≤
          ε * (S / K) ^ 2) ∧
      (S < π * √(((Module.finrank ℝ E : ℝ) - 1) / 3) → ∃ C₁ : ℝ, 0 ≤ C₁ ∧
        ∀ K ≥ K₀, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        (∀ k ≤ K, |∫ x, ∫ y, f y ∂Nr (L0 : E → ℝ) S K σ 1 k x ∂μ K σ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ∫ x, rcd L0 a (k * (S / K)) x * f x ∂stdGaussian E - σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 * covL L0 f| ≤
            C₁ * ((S / K) ^ 4 + σ ^ 2 * (S / K) ^ 3)) ∧
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E - σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12 * covL L0 f| ≤
          C₁ * ((S / K) ^ 4 + σ ^ 2 * (S / K) ^ 3)) := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, h2⟩ := BiasNoise.gauss (E := E) hD S0 l0 Sg0
  by_cases hS : S < π * √(((Module.finrank ℝ E : ℝ) - 1) / 3)
  · obtain ⟨C', ρ', M'', K₀', μ', a', h1', pa', C₁, C10, h2'⟩ := CausticRecord.gauss_record (E := E) hD ⟨S0, hS⟩ l0 Sg0
    obtain rfl : a = a' := sol_unique hD S0 l0 pa pa'
    refine ⟨C, ρ, M', max (max K₀ K₀') 1, μ, a, fun K hK => h1 K (((le_max_left _ _).trans (le_max_left _ _)).trans hK), pa, h2, fun _ =>
      ⟨C₁, C10, fun K hK σ s0 s1 f mf hf => ?_⟩⟩
    have k1 : K₀ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
    have k2 : K₀' ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
    have k3 : 0 < K := (le_max_right _ _).trans hK
    have as : |σ| ≤ Sg := by rwa [abs_of_nonneg s0]
    have em : μ' K σ = μ K σ := (h1 K k1 σ s0 s1).uniq _ (h1' K k2 σ as).prob (h1' K k2 σ as).stat
    have R := fun k (hk : k ≤ K) => h2' K k2 σ as k hk f mf hf
    rw [em] at R
    haveI := markov_Nr (tame_L0 (E := E)) S K σ 1
    exact ⟨R, at_end (T := fun k => Nr (L0 : E → ℝ) S K σ 1 k) (h1 K k1 σ s0 s1) k3 pa mf hf (R K le_rfl)⟩
  · exact ⟨C, ρ, M', K₀, μ, a, h1, pa, h2, fun h => absurd h hS⟩

/-- **`prop:detemper`(ii) on the Gaussian, as printed.** Every score is multiplied by `1 + η`, `η = σ² c h²/12`. The noise term is absent, the remainder is `o(h²)` at every
`S > 0`, and it is at most `C₁ (h⁴ + σ² h³)` for `S < S₁`. -/
theorem detemper (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → Erg (Nr (L0 : E → ℝ) S K σ (1 + σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12) K) (wt lam) C ρ M' (μ K σ)) ∧
      Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      (∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        (∀ k ≤ K, |∫ x, ∫ y, f y ∂Nr (L0 : E → ℝ) S K σ (1 + σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12) k x ∂μ K σ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ∫ x, rcd L0 a (k * (S / K)) x * f x ∂stdGaussian E| ≤ ε * (S / K) ^ 2) ∧
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E| ≤ ε * (S / K) ^ 2) ∧
      (S < π * √(((Module.finrank ℝ E : ℝ) - 1) / 3) → ∃ C₁ : ℝ, 0 ≤ C₁ ∧
        ∀ K ≥ K₀, ∀ σ : ℝ, 0 ≤ σ → σ ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        (∀ k ≤ K, |∫ x, ∫ y, f y ∂Nr (L0 : E → ℝ) S K σ (1 + σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12) k x ∂μ K σ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ∫ x, rcd L0 a (k * (S / K)) x * f x ∂stdGaussian E| ≤ C₁ * ((S / K) ^ 4 + σ ^ 2 * (S / K) ^ 3)) ∧
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E| ≤ C₁ * ((S / K) ^ 4 + σ ^ 2 * (S / K) ^ 3)) := by
  have U : UE (L0 : E → ℝ) S lam (Cst Sg) := (ue_radial rot_L0 tame_L0 hD S0 Sg0 le_rfl l0).mono fun sg ⟨σ, s0, s1, e⟩ => by
    rw [e]; exact rad_const Sg σ (by rwa [abs_of_nonneg s0])
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, h2⟩ := BiasNoise.detemper (tame_L0 (E := E)) (by omega) S0 l0 Sg0 U
  rw [pos_L0] at h2
  by_cases hS : S < π * √(((Module.finrank ℝ E : ℝ) - 1) / 3)
  · obtain ⟨C', ρ', M'', K₀', μ', a', h1', pa', C₁, C10, h2'⟩ := CausticRecord.detemper_record (E := E) hD ⟨S0, hS⟩ l0 Sg0
    obtain rfl : a = a' := sol_unique hD S0 l0 pa pa'
    refine ⟨C, ρ, M', max (max K₀ K₀') 1, μ, a, fun K hK => h1 K (((le_max_left _ _).trans (le_max_left _ _)).trans hK), pa, h2, fun _ =>
      ⟨C₁, C10, fun K hK σ s0 s1 f mf hf => ?_⟩⟩
    have k1 : K₀ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
    have k2 : K₀' ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
    have k3 : 0 < K := (le_max_right _ _).trans hK
    have as : |σ| ≤ Sg := by rwa [abs_of_nonneg s0]
    have em : μ' K σ = μ K σ := (h1 K k1 σ s0 s1).uniq _ (h1' K k2 σ as).prob (h1' K k2 σ as).stat
    have R := fun k (hk : k ≤ K) => h2' K k2 σ as k hk f mf hf
    rw [em] at R
    haveI := markov_Nr (tame_L0 (E := E)) S K σ (1 + σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12)
    refine ⟨R, ?_⟩
    have r := at_end (T := fun k => Nr (L0 : E → ℝ) S K σ (1 + σ ^ 2 * nn⁻¹ * (S / K) ^ 2 / 12) k) (c := 0) (d := C₁ * ((S / K) ^ 4 + σ ^ 2 * (S / K) ^ 3))
      (h1 K k1 σ s0 s1) k3 pa mf hf (by rw [sub_zero]; exact R K le_rfl)
    rwa [sub_zero] at r
  · exact ⟨C, ρ, M', K₀, μ, a, h1, pa, h2, fun h => absurd h hS⟩

end RTS.BiasGaussRate
