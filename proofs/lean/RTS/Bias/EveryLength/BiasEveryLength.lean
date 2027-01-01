import RTS.Bias.EveryLength.UniformErgodicEveryLength
import RTS.Bias.ShortTrajectories.ShortExpansions
import RTS.Bias.NoisyChain.TemperingEveryRecord
import RTS.Bias.RandomLength.UniformIntegerLengths

/-!
# The results on the leading bias at every trajectory length (paper: `res:poisson`, `thm:gauss`, `res:tempering`, `prop:random-length`)

Every statement below holds for every regular target in dimension `D ≥ 2` and every trajectory length `S > 0`.

* `erg_clean`: geometric ergodicity of the chains without noise, for every palindromic composition with nonnegative arcs.
* `clean_every`: the leading bias of the chains without noise and the Poisson equation.
* `const_every`: the leading bias with noise.
* `Lens`: the assumptions on a random number of steps. The limit law of the lengths is not the point mass at zero (`ne_iff`).
* `lens_const`, `lens_temper`: the leading bias with a random number of steps.
* `logistic_every`: logistic regression with a Gaussian prior.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasMain

open Sampler FlowMap FlowSteps ShadowThm ShadowWord ShadowDensity ShadowGauss GaussianStart BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasOne BiasSource BiasPath BiasRun BiasDrift
  BiasErgodic BiasGauss BiasPot BiasExp BiasClean GapErg GapExp GapNoise VaryMix VaryErg VaryAvg VaryBias ZigNoise ZigErg ZigBias ZigTemper ClasErg ClasUErg

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

variable {L g ψ : E → ℝ} {G : E → E} {m b M Γ γ sb Ls Gs S Sg X lam : ℝ} {l : List Sub} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

/-! ### Chains without noise -/

/-- **Geometric ergodicity of the chains without noise** at every trajectory length, with common constants for all numbers of steps and for the chain with exact trajectories. -/
theorem erg_clean (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, Drift (Pk L S) (wt lam) q K₁ ∧ Erg (Pk L S) (wt lam) C ρ M' (pos L) ∧
      ∀ K ≥ K₀, Drift (Tk L l S K) (wt lam) q K₁ ∧ Erg (Tk L l S K) (wt lam) C ρ M' (μ K) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨q₁, K₁, C₁, ρ₁, M₁, D₁, E₁⟩ := erg_flow_every h hD S0 l0
  obtain ⟨q₂, K₂, C₂, ρ₂, M₂, K₀, H⟩ := erg_word h hD hl.pos hl.ds hl.ks (sb := 0) (Ls := 0) (Gs := 0) S0 le_rfl le_rfl le_rfl l0
  have HT : ∀ K ≥ K₀, Drift (Tk L l S K) (wt lam) q₂ K₂ ∧ ∃ μ, Erg (Tk L l S K) (wt lam) C₂ ρ₂ M₂ μ := fun K hK => by
    have := H K hK (fun _ => 0) (lev2_const (by simp)) 1 (by norm_num) (by norm_num)
    rwa [ker_clean h l S K] at this
  choose! μ hμ using fun K => fun hK : K ≥ K₀ => (HT K hK).2
  have ρm : max ρ₁ ρ₂ < 1 := max_lt E₁.r1 (hμ K₀ le_rfl).r1
  have qm : max q₁ q₂ < 1 := max_lt D₁.lam1 (HT K₀ le_rfl).1.lam1
  exact ⟨max q₁ q₂, max K₁ K₂, max C₁ C₂, max ρ₁ ρ₂, max M₁ M₂, K₀, μ, drift_up D₁ (le_max_left _ _) qm (le_max_left _ _),
    erg_up E₁ (le_max_left _ _) (le_max_left _ _) ρm (le_max_left _ _), fun K hK =>
      ⟨drift_up (HT K hK).1 (le_max_right _ _) qm (le_max_right _ _), erg_up (hμ K hK) (le_max_right _ _) (le_max_right _ _) ρm (le_max_right _ _)⟩⟩

/-- **The leading bias of the chains without noise** at every trajectory length, uniformly over the test functions that the weight bounds. -/
theorem clean_every (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) (S0 : 0 < S) (l0 : 0 < lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ, Erg (Pk L S) (wt lam) C ρ M' (pos L) ∧
      (∀ K ≥ K₀, Erg (Tk L l S K) (wt lam) C ρ M' (μ K)) ∧
      Continuous a ∧ (∃ A, ∀ x, |a x| ≤ A * wt lam x) ∧ (∀ x, a x - ∫ y, a y ∂Pk L S x = src L l S x) ∧ ∫ x, a x ∂pos L = 0 ∧
      (∀ x, HasSum (fun n => ∫ y, src L l S y ∂(Pk L S ^ n) x) (a x)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ K : ℕ in atTop, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨q, K₁, C, ρ, M', K₀, μ, D, Er, HK⟩ := erg_clean h hD hl S0 l0
  obtain ⟨a, h1, h2, h3, h4, h5, h6⟩ := clean_bias h hD hl.bd hl.pal hl.ds hl.ks S0 l0 D Er
    (eventually_atTop.mpr ⟨K₀, fun K hK => (HK K hK).1⟩) (eventually_atTop.mpr ⟨K₀, fun K hK => (HK K hK).2⟩)
  exact ⟨C, ρ, M', K₀, μ, a, Er, fun K hK => (HK K hK).2, h1, h2, h3, h4, h5, h6⟩

/-! ### Chains with noise -/

/-- **Weak noise tempers the target at every record** (`thm:gauss`, `res:tempering`(i)). The scores are `(1 + χ h²) (s(x) + σ ζ)`. -/
theorem const_every (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (BiasNoise.Nr L S K σ (1 + χ * (S / K) ^ 2) K) (wt lam) C ρ M' (μ K σ χ)) ∧ BiasNoise.Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂BiasNoise.Nr L S K σ (1 + χ * (S / K) ^ 2) k x ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, BiasNoise.rcd L a (k * (S / K)) x * f x ∂pos L -
          (nn⁻¹ / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * BiasNoise.covL L f| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact BiasNoise.const_step h hD S0 l0 Sg0 X0 (uerg_every h hD S0 Sg0 le_rfl le_rfl l0) fun σ hσ => lev2_const hσ

/-! ### A random number of steps -/

/-- The support of a law of nonnegative lengths contains a positive length if and only if the law is not the point mass at zero. -/
theorem ne_iff [IsProbabilityMeasure ν] (hν : ∀ᵐ T ∂ν, 0 ≤ T) : (∃ T ∈ ν.support, 0 < T) ↔ ν ≠ dirac 0 := by
  constructor
  · rintro ⟨T, Ts, T0⟩ e
    have h1 := (mem_support_iff_forall T).mp Ts _ (Ioi_mem_nhds T0)
    rw [e, dirac_apply' _ measurableSet_Ioi] at h1
    simp at h1
  · intro hne
    by_contra hc
    push Not at hc
    refine hne ?_
    have s0 : ν.support ⊆ Iic 0 := fun T hT => hc T hT
    have a1 : ∀ᵐ T ∂ν, T = 0 := by
      have h2 : ∀ᵐ T ∂ν, T ∈ ν.support := measure_compl_support
      filter_upwards [hν, h2] with T h3 h4
      exact le_antisymm (s0 h4) h3
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    rw [lintegral_dirac, lintegral_congr_ae (g := fun _ => f 0) (a1.mono fun T hT => by rw [hT]), lintegral_const, measure_univ, mul_one]

/-- **The assumptions of `prop:random-length`.** The limit law `ν` of the lengths is not the point mass at zero, and `g` is bounded and Lipschitz. In addition the gradient of `g` is Lipschitz, or
the limit law charges every interval `(0, ε)`. -/
structure Lens (g : E → ℝ) (sb Ls Gs S : ℝ) (p : ℕ → ℕ → ℝ) (ν : Measure ℝ) : Prop where
  law : Law S p ν
  ne : ν ≠ dirac 0
  lev : Lev g sb Ls
  alt : Lev2 g sb Ls Gs ∨ ∀ ε : ℝ, 0 < ε → 0 < ν (Ioo 0 ε)

theorem pos_len (H : Law S p ν) (ne : ν ≠ dirac 0) : ∃ T ∈ ν.support, 0 < T := by
  haveI := H.prob
  exact (ne_iff (H.supp.mono fun T hT => hT.1)).mpr ne

/-- **Uniform geometric ergodicity with a random number of steps** (`prop:random-length`(i)). -/
theorem Lens.ergo (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs)
    (H : Lens g sb Ls Gs S p ν) : Ergo L g S p ν Sg X lam := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rcases H.alt with a | a
  · obtain ⟨T, Ts, T0⟩ := pos_len H.law H.ne
    exact ergo_any h hD S0 l0 Sg0 X0 sb0 Ls0 Gs0 a H.law Ts T0
  · exact ergo_len h hD S0 l0 Sg0 X0 sb0 Ls0 H.lev ⟨H.law.prob, H.law.supp, H.law.wts, H.law.conv, a⟩

/-- A constant noise level satisfies the assumptions for every limit law other than the point mass at zero. -/
theorem lens_one [Nontrivial E] (H : Law S p ν) (ne : ν ≠ dirac 0) : Lens (fun _ : E => (1 : ℝ)) 1 0 0 S p ν := ⟨H, ne, BiasNoise.lev_one, .inl (lev2_const (by simp))⟩

/-- A fixed number of steps satisfies the assumptions. -/
theorem lens_fix (S0 : 0 < S) (hg : Lev2 g sb Ls Gs) : Lens g sb Ls Gs S fixp (dirac S) :=
  ⟨law_fix S0, (ne_iff ((ae_dirac_iff measurableSet_Ici).mpr S0.le)).mp ⟨S, supp_fix S, S0⟩, hg.lev, .inl hg⟩

/-- **`prop:random-length`(iii)**, a constant noise level `σ` and the factor `1 + χ h²` of the scores. -/
theorem lens_const (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (H : Law S p ν) (ne : ν ≠ dirac 0) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Vk L (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) (p K) K) (wt lam) C ρ M' (μ K σ χ)) ∧
      Potv L ν lam (srv L ν) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - (nn⁻¹ / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * BiasNoise.covL L f| ≤
          ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact const_law h hD S0 l0 Sg0 X0 H ((lens_one H ne).ergo h hD S0 l0 Sg0 X0 zero_le_one le_rfl le_rfl)

/-- **Weak noise tempers every regular target with a random number of steps.** -/
theorem lens_temper (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (H : Law S p ν) (ne : ν ≠ dirac 0) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Vk L (fun _ => σ) 1 (S / K) (p K) K) (wt lam) C ρ M' (μ K σ)) ∧ Potv L ν lam (srv L ν) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 * BiasNoise.covL L f| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, h2⟩ := lens_const h hD S0 l0 Sg0 (X := 0) le_rfl H ne
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ 0, a, fun K hK σ hσ => ?_, pa, fun ε ε0 => ?_⟩
  · have := h1 K hK σ 0 hσ (by simp)
    rwa [zero_mul, add_zero] at this
  · obtain ⟨K₁, H1⟩ := h2 ε ε0
    refine ⟨K₁, fun K hK σ hσ f mf hf => ?_⟩
    have r := H1 K hK σ 0 hσ (by simp) f mf hf
    rwa [sub_zero] at r

/-! ### Instances -/

/-- **Logistic regression with a Gaussian prior** is a regular target, so all statements above hold for it. Here: geometric ergodicity and tempering for a fixed number of steps, at every
trajectory length. -/
theorem logistic_every (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (lm0 : 0 < lm)
    (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {ι : Type*} [Fintype ι] (v : ι → E) :
    ∃ L : E → ℝ, (∃ C₀ : ℝ, ∀ x, L x = ⟪x, A x⟫ / 2 + ∑ i, log (1 + exp ⟪v i, x⟫) + C₀) ∧ IsProbabilityMeasure (pos L) ∧
      ∀ S lam Sg : ℝ, 0 < S → 0 < lam → 0 ≤ Sg → ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
        (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ 0 → Erg (BiasNoise.Nr L S K σ (1 + χ * (S / K) ^ 2) K) (wt lam) C ρ M' (μ K σ χ)) ∧ BiasNoise.Pot L S lam (src L (DKD 1) S) a ∧
        ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ 0 → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, ∫ y, f y ∂BiasNoise.Nr L S K σ (1 + χ * (S / K) ^ 2) k x ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, BiasNoise.rcd L a (k * (S / K)) x * f x ∂pos L -
            (nn⁻¹ / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * BiasNoise.covL L f| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C₀, m, b, M, Γ, γ, h⟩ := GapMix.logistic sA lm0 hA v
  refine ⟨_, ⟨C₀, fun x => by simp only [add_zero]⟩, h.prob, fun S lam Sg S0 l0 Sg0 => ?_⟩
  exact const_every h hD S0 l0 Sg0 le_rfl

end RTS.ClasMain
