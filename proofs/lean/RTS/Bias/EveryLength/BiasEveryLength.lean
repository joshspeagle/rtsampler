import RTS.Bias.EveryLength.UniformErgodicEveryLength
import RTS.Bias.ShortTrajectories.PoissonRefreshedChain
import RTS.Bias.NoisyChain.TemperingEveryRecord
import RTS.Bias.RandomLength.UniformIntegerLengths

/-!
# The results on the leading bias at every trajectory length (paper: `res:poisson`, `thm:gauss`, `res:tempering`, `res:state-noise`, `prop:detemper`, `prop:random-length`)

Every statement below holds for every regular target in dimension `D ≥ 2` and every trajectory length `S > 0`.

* `erg_clean`: geometric ergodicity of the chains without noise, for every palindromic composition with nonnegative arcs.
* `clean_every`, `bias_every`, `poisson_every`: the leading bias of the chains without noise and the Poisson equation.
* `const_every`, `detemper_every`, `state_every`, `grad_every`: the leading bias with noise.
* `gauss_every`: the standard Gaussian in every dimension `D ≥ 2`.
* `Lens`: the assumptions on a random number of steps. The limit law of the lengths is not the point mass at zero (`ne_iff`).
* `lens_state`, `lens_split`, `lens_const`, `lens_temper`, `lens_detemper`: the leading bias with a random number of steps.
* `logistic_every`: logistic regression with a Gaussian prior.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ClasMain

open Sampler FlowMap FlowSteps ShadowThm ShadowWord ShadowDensity ShadowGauss GaussianStart BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasOne BiasSource BiasPath BiasRun BiasDrift
  BiasErgodic BiasGauss BiasPot BiasExp BiasClean GapErg GapExp GapFirst GapRecord GapBias GapNoise VaryMix VaryErg VaryAvg VaryBias VaryTemper ZigNoise ZigErg ZigBias ZigTemper ClasErg ClasUErg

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

/-- **The leading bias of every function with at most exponential growth** at every trajectory length (`thm:clean-general`, the formula `β_f(S) = ⟨a, f⟩`). -/
theorem bias_every (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) (S0 : 0 < S) :
    ∃ a, Sol L l S a ∧ (∀ a', Sol L l S a' → a' = a) ∧ ∀ f, Eg f → HasBias L l S f (∫ x, a x * f x ∂pos L) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have H := fun (lam : ℝ) (l0 : 0 < lam) => clean_every h hD hl S0 l0
  obtain ⟨-, -, -, -, -, a, -, -, ca, ⟨A, hA⟩, eqa, ma, sa, -⟩ := H 1 one_pos
  have A0 : 0 ≤ A := by
    have := (abs_nonneg _).trans (hA 0)
    simpa [wt] using this
  have ha : Sol L l S a := ⟨⟨ca, A, 1, A0, zero_le_one, hA⟩, eqa, ma⟩
  refine ⟨a, ha, fun a' ha' => ?_, fun f hf => ?_⟩
  · obtain ⟨ca', A', B', A0', B0', hA'⟩ := ha'.eg
    obtain ⟨q, K₁, C, ρ, M', Dr, Er⟩ := erg_flow_every h hD S0 (lam := max 1 B') (lt_max_of_lt_left one_pos)
    haveI := markov_Pk h S
    exact solve_unique Er Dr ca'.measurable ca.measurable (eg_wt A0' hA' (le_max_right _ _)) (eg_wt (B := 1) A0 hA (le_max_left _ _)) ha'.eq eqa ha'.mean ma
  · obtain ⟨cf, A', B', A0', B0', hA'⟩ := hf
    obtain ⟨C, ρ, M', K₀, μ, a', -, Er, -, -, -, -, sa', lim⟩ := H (B' + 1) (by linarith)
    have e : a' = a := funext fun x => (sa' x).unique (sa x)
    subst e
    have bf : ∀ x, |f x| ≤ A' * wt (B' + 1) x := eg_wt A0' hA' (by linarith)
    have eqμ : ∀ ν : ℕ → Measure E, (∀ᶠ K : ℕ in atTop, IsProbabilityMeasure (ν K) ∧ Tk L l S K ∘ₘ ν K = ν K) → ∀ᶠ K : ℕ in atTop, ν K = μ K := fun ν hν => by
      filter_upwards [hν, eventually_ge_atTop K₀] with K h1 h2
      exact (Er K h2).uniq _ h1.1 h1.2
    refine ⟨?_, fun ν hν => ?_, fun ν hν => ?_⟩
    · filter_upwards [eventually_ge_atTop K₀] with K hK
      exact ⟨μ K, ⟨(Er K hK).prob, (Er K hK).stat⟩, fun ν hν => (Er K hK).uniq _ hν.1 hν.2⟩
    · filter_upwards [eqμ ν hν, eventually_ge_atTop K₀] with K h1 h2
      rw [h1]
      exact ((Er K h2).int.const_mul A').mono' cf.aestronglyMeasurable (.of_forall bf)
    · have AA : 0 < A' + 1 := by linarith
      rw [Metric.tendsto_atTop]
      intro ε ε0
      obtain ⟨N, hN⟩ := eventually_atTop.mp (((lim (ε / (2 * (A' + 1))) (by positivity)).and (eqμ ν hν)).and (eventually_ge_atTop 1))
      refine ⟨N, fun K hK => ?_⟩
      obtain ⟨⟨h1, h2⟩, h3⟩ := hN K hK
      have K0 : (0:ℝ) < K := by exact_mod_cast h3
      have hh : 0 < (S / K) ^ 2 := by positivity
      have e1 := h1 (fun x => (A' + 1)⁻¹ * f x) (cf.measurable.const_mul _) (fun x => by
        rw [abs_mul, abs_of_pos (inv_pos.mpr AA), inv_mul_le_iff₀ AA]
        refine (bf x).trans ?_
        have : 0 ≤ wt (B' + 1) x := (exp_pos _).le
        nlinarith)
      have e2 : ∫ x, a' x * ((A' + 1)⁻¹ * f x) ∂pos L = (A' + 1)⁻¹ * ∫ x, a' x * f x ∂pos L := by
        rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun x => by ring)
      rw [integral_const_mul, integral_const_mul, e2] at e1
      rw [Real.dist_eq, h2]
      set P := ∫ x, f x ∂μ K
      set Q := ∫ x, f x ∂pos L
      set R := ∫ x, a' x * f x ∂pos L
      have q1 : (P - Q) / (S / K) ^ 2 - R = (A' + 1) * ((A' + 1)⁻¹ * P - (A' + 1)⁻¹ * Q - (S / K) ^ 2 * ((A' + 1)⁻¹ * R)) / (S / K) ^ 2 := by
        field_simp
      rw [q1, abs_div, abs_mul, abs_of_pos AA, abs_of_pos hh, div_lt_iff₀ hh]
      calc _ ≤ (A' + 1) * (ε / (2 * (A' + 1)) * (S / K) ^ 2) := by gcongr
        _ = ε / 2 * (S / K) ^ 2 := by field_simp
        _ < ε * (S / K) ^ 2 := by gcongr; linarith

/-- **The Poisson equation of the refreshed chain** (`res:poisson`) at every trajectory length `S > 0`, for every regular target in dimension `D ≥ 2` and every palindromic composition with
nonnegative arcs. The equation `a - P_S a = E_u[φ(z_S) - φ(z_0)]` has exactly one solution of mean zero with at most exponential growth. For stationary laws `μ_K` of the discrete chains the law
after `k` of the `K` steps of a trajectory has the leading bias `P_{kh} a + E_u[φ(z_{kh}) - φ(z_0)]`, uniformly in `k ≤ K` and over `|f| ≤ e^{lam |x|}`. -/
theorem poisson_every (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (hl : Scheme L l) (S0 : 0 < S) :
    ∃ a, Sol L l S a ∧ (∀ a', Sol L l S a' → a' = a) ∧
      (∀ᶠ K : ℕ in atTop, ∃! μ : Measure E, IsProbabilityMeasure μ ∧ Tk L l S K ∘ₘ μ = μ) ∧
      ∀ μ : ℕ → Measure E, (∀ᶠ K : ℕ in atTop, IsProbabilityMeasure (μ K) ∧ Tk L l S K ∘ₘ μ K = μ K) → ∀ lam, 0 < lam → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ K : ℕ in atTop, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ x, ∫ y, f y ∂Tk L l (k * (S / K)) k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rl L l a (k * (S / K)) x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨a, ha, ua, B⟩ := bias_every h hD hl S0
  refine ⟨a, ha, ua, (B (fun _ => 0) ⟨continuous_const, 0, 0, le_rfl, le_rfl, by simp⟩).law, fun ν hν lam l0 ε ε0 => ?_⟩
  obtain ⟨C, ρ, M', K₀, μ, a', -, Er, ca, ⟨A, hA⟩, eqa, ma, -, lim⟩ := clean_every h hD hl S0 l0
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA 0)) (wt_pos lam _)
  have e : a' = a := ua a' ⟨⟨ca, A, lam, A0, l0.le, hA⟩, eqa, ma⟩
  subst e
  filter_upwards [record h hD hl S0 l0 ca hA lim ε0, hν, eventually_ge_atTop K₀] with K h1 h2 h3
  rw [(Er K h3).uniq _ h2.1 h2.2]
  exact h1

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

/-- **The factor `1 + c σ² h²/12` of the scores removes the leading noise term at every record** (`prop:detemper`(ii)). -/
theorem detemper_every (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (BiasNoise.Nr L S K σ (1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12) K) (wt lam) C ρ M' (μ K σ)) ∧ BiasNoise.Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂BiasNoise.Nr L S K σ (1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12) k x ∂μ K σ - ∫ y, f y ∂pos L -
          (S / K) ^ 2 * ∫ x, BiasNoise.rcd L a (k * (S / K)) x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact BiasNoise.detemper_step h hD S0 l0 Sg0 (uerg_every h hD S0 Sg0 le_rfl le_rfl l0) fun σ hσ => lev2_const hσ

/-- **A noise level that depends on the position, at every record** (`res:state-noise`(ii)), for a bounded level with a bounded and Lipschitz gradient. Here `g² ∇L = ∇ψ + w`. -/
theorem state_every (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (hg : Lev2 g sb Ls Gs)
    (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G) {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a aw : E → ℝ,
      (∀ K ≥ K₀, Erg (BiasNoise.Nsk L g S K K) (wt lam) C ρ M' (μ K)) ∧
      BiasNoise.Pot L S lam (src L (DKD 1) S) a ∧ BiasNoise.Pot L S lam (BiasNoise.wsrc L S (BiasNoise.rest L g G)) aw ∧
      (∃ C' : ℝ, ∀ B : ℝ, 0 < B → (∀ x, |BiasNoise.wsrc L S (BiasNoise.rest L g G) x| ≤ B * wt lam x) → ∀ x, |aw x| ≤ B * C' * wt lam x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂BiasNoise.Nsk L g S K k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, BiasNoise.rcd L a (k * (S / K)) x * f x ∂pos L -
          nn⁻¹ / 12 * (S / K) ^ 2 * (BiasNoise.cv L f ψ + ∫ x, BiasNoise.rcw L (BiasNoise.rest L g G) aw (k * (S / K)) x * f x ∂pos L)| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact BiasNoise.state_step h hD S0 l0 sb0 Ls0 hg.lev (uerg_every h hD S0 (sb := 1 * sb) (Ls := 1 * Ls) (Gs := 1 * Gs) (by positivity) (by positivity) (by positivity) l0)
    (fun σ hσ => lev2_mul hg hσ) hψ cG bψ

/-- **If `g² ∇L` is a gradient `∇ψ`, the noise adds `(c h²/12) Cov(f, ψ)` to every record.** -/
theorem grad_every (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (hg : Lev2 g sb Ls Gs)
    (hψ : ∀ x, HasGradientAt ψ (g x ^ 2 • gradient L x) x) {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (BiasNoise.Nsk L g S K K) (wt lam) C ρ M' (μ K)) ∧ BiasNoise.Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂BiasNoise.Nsk L g S K k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, BiasNoise.rcd L a (k * (S / K)) x * f x ∂pos L -
          nn⁻¹ / 12 * (S / K) ^ 2 * BiasNoise.cv L f ψ| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact BiasNoise.grad_step h hD S0 l0 sb0 Ls0 hg.lev (uerg_every h hD S0 (sb := 1 * sb) (Ls := 1 * Ls) (Gs := 1 * Gs) (by positivity) (by positivity) (by positivity) l0)
    (fun σ hσ => lev2_mul hg hσ) hψ bψ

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

/-- **`prop:random-length`(i), (ii).** -/
theorem lens_state (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {Θ : ℝ} (Θ0 : 0 ≤ Θ) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (Gs0 : 0 ≤ Gs) (H : Lens g sb Ls Gs S p ν) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a aₙ : E → ℝ,
      (∀ K ≥ K₀, ∀ θ : ℝ, |θ| ≤ Θ → Erg (Vk L (fun x => θ * g x) 1 (S / K) (p K) K) (wt lam) C ρ M' (μ K θ)) ∧
      Potv L ν lam (srv L ν) a ∧ Potv L ν lam (nsv L ν fun x => g x ^ 2) aₙ ∧
      (∃ C' : ℝ, ∀ (ψ : E → ℝ) (G : E → E) (A : ℝ), (∀ x, HasGradientAt ψ (G x) x) → Continuous G → (∀ x, |ψ x| ≤ A * wt lam x) →
        Potv L ν lam (wsv L ν (BiasNoise.rest L g G)) (fun x => aₙ x - (ψ x - ∫ y, ψ y ∂pos L)) ∧
          ∀ B : ℝ, 0 < B → (∀ x, |wsv L ν (BiasNoise.rest L g G) x| ≤ B * wt lam x) → ∀ x, |aₙ x - (ψ x - ∫ y, ψ y ∂pos L)| ≤ B * C' * wt lam x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ θ : ℝ, |θ| ≤ Θ → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K θ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * θ ^ 2 * (S / K) ^ 2 * ∫ x, aₙ x * f x ∂pos L| ≤
          ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact state_law h hD S0 l0 Θ0 sb0 Ls0 H.lev H.law (H.ergo h hD S0 l0 Θ0 le_rfl sb0 Ls0 Gs0)

/-- **`prop:random-length`(iii)**, the decomposition `g² ∇L = ∇ψ + w`. -/
theorem lens_split (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {Θ : ℝ} (Θ0 : 0 ≤ Θ) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (Gs0 : 0 ≤ Gs) (H : Lens g sb Ls Gs S p ν) (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G) {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a aw : E → ℝ,
      (∀ K ≥ K₀, ∀ θ : ℝ, |θ| ≤ Θ → Erg (Vk L (fun x => θ * g x) 1 (S / K) (p K) K) (wt lam) C ρ M' (μ K θ)) ∧
      Potv L ν lam (srv L ν) a ∧ Potv L ν lam (wsv L ν (BiasNoise.rest L g G)) aw ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ θ : ℝ, |θ| ≤ Θ → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K θ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L -
          nn⁻¹ / 12 * θ ^ 2 * (S / K) ^ 2 * (BiasNoise.cv L f ψ + ∫ x, aw x * f x ∂pos L)| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  exact split_law h hD S0 l0 Θ0 sb0 Ls0 H.lev H.law (H.ergo h hD S0 l0 Θ0 le_rfl sb0 Ls0 Gs0) hψ cG bψ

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

/-- **The factor `1 + c σ² h²/12` of the scores removes the leading noise term with a random number of steps.** -/
theorem lens_detemper (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (H : Law S p ν) (ne : ν ≠ dirac 0) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Vk L (fun _ => σ) (1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12) (S / K) (p K) K) (wt lam) C ρ M' (μ K σ)) ∧
      Potv L ν lam (srv L ν) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, h2⟩ := lens_const h hD S0 l0 Sg0 (X := nn⁻¹ / 12 * Sg ^ 2) (by positivity) H ne
  have e : ∀ (K : ℕ) (σ : ℝ), 1 + nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 = 1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12 := fun K σ => by ring
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ (nn⁻¹ / 12 * σ ^ 2), a, fun K hK σ hσ => ?_, pa, fun ε ε0 => ?_⟩
  · have := h1 K hK σ _ hσ (BiasNoise.theta_bd hσ)
    rwa [e] at this
  · obtain ⟨K₁, H1⟩ := h2 ε ε0
    refine ⟨K₁, fun K hK σ hσ f mf hf => ?_⟩
    have r := H1 K hK σ _ hσ (BiasNoise.theta_bd hσ) f mf hf
    rwa [sub_self, zero_mul, zero_mul, sub_zero] at r

/-! ### Instances -/

/-- **The standard Gaussian** in every dimension `D ≥ 2` at every trajectory length (`thm:gauss`, `prop:detemper`(ii)). -/
theorem gauss_every (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (BiasNoise.Nr (L0 : E → ℝ) S K σ (1 + χ * (S / K) ^ 2) K) (wt lam) C ρ M' (μ K σ χ)) ∧
      BiasNoise.Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂BiasNoise.Nr (L0 : E → ℝ) S K σ (1 + χ * (S / K) ^ 2) k x ∂μ K σ χ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ∫ x, BiasNoise.rcd L0 a (k * (S / K)) x * f x ∂stdGaussian E - (nn⁻¹ / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * BiasNoise.covL L0 f| ≤ ε * (S / K) ^ 2 := by
  have := const_every (E := E) tame_L0 hD S0 l0 Sg0 X0
  simpa only [pos_L0] using this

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
