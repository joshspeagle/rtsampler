import RTS.Bias.RandomLength.RandomLengthBiasGeneral
import RTS.Bias.ShortTrajectories.MixturesLogisticRegular
import RTS.Basics.LinearChains.WienerIntegral

/-!
# Random lengths and a constant noise level (paper: `prop:random-length`(iii))

* `const_law`: the statement of `prop:random-length`(iii) for every law of the lengths with uniform geometric ergodicity.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ZigTemper

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasOne BiasSource BiasPath BiasRun BiasDrift
  BiasErgodic BiasGauss BiasPot BiasExp VaryMix VaryErg VaryAvg VaryBias ZigNoise ZigErg ZigBias

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

local notation "nn" => (cod E : ℝ)

variable {L g ψ : E → ℝ} {G : E → E} {m b M Γ γ sb Ls Gs S Sg X lam : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

/-! ### The proposition for every law with uniform geometric ergodicity -/

/-- **Constant noise level, random lengths** (`prop:random-length`(iii)). The noise level `σ` and the factor `1 + χ h²` of the scores add `(c σ²/12 - χ) h² Cov(f, L)` to the
stationary mean of `f`, for every regular target in dimension `D ≥ 2` and every `S > 0`. -/
theorem const_law (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (H : Law S p ν)
    (hE : Ergo L (fun _ => 1) S p ν Sg X lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Vk L (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) (p K) K) (wt lam) C ρ M' (μ K σ χ)) ∧
      Potv L ν lam (srv L ν) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - (nn⁻¹ / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * BiasNoise.covL L f| ≤
          ε * (S / K) ^ 2 := by
  haveI := H.prob
  obtain ⟨q₀, K₂, C₂, ρ₂, M₂, D, Er⟩ := hE.1
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, h2⟩ := law_bias h hD S0 l0 Sg0 X0 zero_le_one le_rfl BiasNoise.lev_one H hE
  have pn' : Potv L ν lam (nsv L ν fun _ => 1) aₙ := by simpa only [one_pow] using pn
  have e : aₙ = fun x => L x - ∫ y, L y ∂pos L := pn'.unique h D Er (potv_L h H.supp l0)
  refine ⟨C, ρ, M', K₀, μ, a, fun K hK σ χ hσ hχ => ?_, pa, fun ε ε0 => ?_⟩
  · have := h1 K hK σ χ hσ hχ
    simpa only [Nv, mul_one] using this
  · obtain ⟨K₁, H1⟩ := h2 ε ε0
    refine ⟨K₁, fun K hK σ χ hσ hχ f mf hf => ?_⟩
    have r := H1 K hK σ χ hσ hχ f mf hf
    rw [e, (BiasNoise.covL_eq h l0 mf (A := 1) fun x => by rw [one_mul]; exact hf x).2] at r
    refine le_trans (le_of_eq ?_) r
    congr 1; ring

end RTS.ZigTemper
