import RTS.Bias.EveryLength.BiasEveryLength
import RTS.Bias.ShortTrajectories.FlowContractsL2
import RTS.Bias.NoisyChain.NoiseStatements

/-!
# The results at every trajectory length in the words of the paper (paper: `thm:every-length`, `prop:noisy-records`)

* `fixed`: `thm:every-length`(i), a fixed number of steps of a composition with nonnegative arcs, and exact trajectories of the length `S`.
* `random`: `thm:every-length`(ii), a random number of steps, for all factors of the scores between `1/2` and `2`, and exact trajectories of a random length.
* `ue_level`: the hypothesis `BiasNoise.UE` of the theorems on the noise bias holds at every trajectory length.
* `records`: `prop:noisy-records` without this hypothesis.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasPaper

open Sampler FlowMap FlowSteps ShadowThm ShadowWord ShadowDensity ShadowGauss GaussianStart BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasOne BiasSource BiasPath BiasRun BiasDrift
  BiasErgodic BiasGauss BiasPot BiasExp BiasClean BiasRadial BiasEqui GapErg GapExp GapNoise VaryMix VaryErg VaryAvg VaryBias ZigNoise ZigErg ZigBias ZigTemper ClasErg ClasUErg ClasMain

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L g ψ : E → ℝ} {G : E → E} {m b M Γ γ sb Ls Gs S Sg X lam : ℝ} {l : List Sub} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

/-! ### `thm:every-length` -/

/-- **`thm:every-length`(i)**: `K` steps of a composition with nonnegative arcs per trajectory, and exact trajectories of the length `S`. -/
theorem fixed (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (l0 : 0 < lam) (hl : Pos l) (hd : dsum l = 1) (hk : ksum l = 1) :
    (∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 →
      ∃ μ, Erg (ker ((unif E).prod (noise E K)) (nF (scr L) sg a l S K)) (wt lam) C ρ M' μ) ∧
    ∃ C ρ M' : ℝ, Erg (Pk L S) (wt lam) C ρ M' (pos L) := by
  obtain ⟨q₁, K₁, C, ρ, M', K₀, HK⟩ := erg_word h hD hl hd hk S0 sb0 Ls0 Gs0 l0
  obtain ⟨q₂, K₂, C', ρ', M'', -, E'⟩ := erg_flow_every h hD S0 l0
  exact ⟨⟨C, ρ, M', K₀, fun K hK sg hsg a a1 a2 => (HK K hK sg hsg a a1 a2).2⟩, C', ρ', M'', E'⟩

/-- A trajectory with the factor `a` of the scores of `L` is one with the factor `a / a₁` of the scores of `a₁ L`. -/
theorem Vk_scale (h : Tame L m b M Γ γ) (sg : E → ℝ) (a C t : ℝ) {a₁ : ℝ} (a10 : a₁ ≠ 0) (q : ℕ → ℝ) (K : ℕ) :
    Vk L sg a t q K = Vk (fun x => a₁ * L x + C) (fun x => a₁ * sg x) (a / a₁) t q K := by
  have e : Xt L sg a t = Xt (fun x => a₁ * L x + C) (fun x => a₁ * sg x) (a / a₁) t := by
    unfold Xt; rw [gn_scale h sg a C a10]
  unfold Vk; rw [e]

/-- **`thm:every-length`(ii)**: a random number of steps per trajectory. The laws of the lengths converge to a law other than the point mass at zero. -/
theorem random (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (l0 : 0 < lam) (H : Law S p ν) (ne : ν ≠ dirac 0) :
    (∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 → ∃ μ, Erg (Vk L sg a (S / K) (p K) K) (wt lam) C ρ M' μ) ∧
    ∃ C ρ M' : ℝ, Erg (Pv L ν) (wt lam) C ρ M' (pos L) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨T, Ts, T0⟩ := pos_len H ne
  refine ⟨?_, by obtain ⟨-, -, C, ρ, M', -, e⟩ := erg_any_flow h hD S0 l0 H Ts T0; exact ⟨C, ρ, M', e⟩⟩
  obtain ⟨_, _, C, ρ, M', K₀, HK⟩ := all_factors h sb0 Ls0 Gs0 (fun L sg a K => Vk L sg a (S / K) (p K) K)
    (fun sg a C _ a10 K => Vk_scale h sg a C _ a10 _ K) fun h₁ s0 t0 u0 => by
    obtain ⟨q, K₁, C, ρ, M', a₀, K₀, a00, -, HK⟩ := erg_any h₁ hD S0 s0 t0 u0 l0 H Ts T0
    exact ⟨q, K₁, C, ρ, M', a₀, K₀, a00, HK⟩
  exact ⟨C, ρ, M', K₀, fun K hK sg hsg a a1 a2 => (HK K hK sg hsg a a1 a2).2⟩

/-! ### Noisy gradients -/

/-- **Uniform ergodicity in the words of the paper** at every trajectory length, for the noise levels `θ g` with `|θ| ≤ Θ`. -/
theorem ue_level (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (hg : Lev2 g sb Ls Gs) {Θ : ℝ} (T0 : 0 ≤ Θ) :
    BiasNoise.UE L S lam fun sg => ∃ θ : ℝ, |θ| ≤ Θ ∧ sg = fun x => θ * g x := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine (BiasNoise.ue_of (uerg_every h hD S0 (sb := Θ * sb) (Ls := Θ * Ls) (Gs := Θ * Gs) (by positivity) (by positivity) (by positivity) l0)).mono ?_
  rintro sg ⟨θ, hθ, rfl⟩
  exact lev2_mul hg hθ

/-- **`prop:noisy-records`** at every trajectory length: its hypothesis holds for the noise levels `θ g`, `|θ| ≤ Θ`. -/
theorem records (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {Θ : ℝ} (T0 : 0 ≤ Θ) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (hg : Lev2 g sb Ls Gs) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a aₙ : E → ℝ,
      (∀ K ≥ K₀, ∀ θ χ : ℝ, |θ| ≤ Θ → |χ| ≤ X → Erg (BiasExp.Nk L g S K θ χ K) (wt lam) C ρ M' (μ K θ χ)) ∧
      BiasNoise.Pot L S lam (src L (DKD 1) S) a ∧ BiasNoise.Pot L S lam (BiasExp.nsrc L S fun x => g x ^ 2) aₙ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ θ χ : ℝ, |θ| ≤ Θ → |χ| ≤ X → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂BiasExp.Nk L g S K θ χ k x ∂μ K θ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, (∫ y, BiasNoise.an L a aₙ (nn⁻¹ / 12 * θ ^ 2) χ y ∂Pk L (k * (S / K)) x +
          BiasExp.qn L (k * (S / K)) g (nn⁻¹ / 12 * θ ^ 2) χ x) * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact BiasNoise.records h hD S0 l0 T0 X0 sb0 Ls0 hg.lev (ue_level h hD S0 l0 sb0 Ls0 Gs0 hg T0)

end RTS.ClasPaper
