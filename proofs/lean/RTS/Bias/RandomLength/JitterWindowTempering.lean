import RTS.Bias.RandomLength.RandomLengthBiasGeneral
import RTS.Bias.RandomLength.RandomLengthTempering

/-!
# Random lengths whose limit law has an infinite support, and the jitter window (paper: `prop:random-length`)

* `state_law`, `split_law`, `const_law`: the statements of `prop:random-length` for every law of the lengths with uniform geometric ergodicity.
* `Adm`: the assumptions of the proposition. The support of the limit law `ν` is infinite and the function `g` in the noise level is bounded and Lipschitz. In addition the gradient of `g` is
  bounded and Lipschitz, or `ν` charges every interval `(0, ε)`. `inf_iff`: the support is infinite if and only if `ν` is not concentrated on a finite set. `short_inf`: this holds if `ν` charges
  every interval `(0, ε)`.
* `random_state`, `random_split`, `random_const`, `random_temper`, `random_detemper`: the proposition under these assumptions.
* `law_jit`: the uniform law on the numbers `k` of steps with `(1 - j) n ≤ k ≤ (1 + j) n`, for `0 < j ≤ 1`. The mean number of steps is `n`, the mean length is `Sb`, and the limit is the
  uniform law on `[(1 - j) Sb, (1 + j) Sb]`. `jitter_state`, `jitter_temper`: the proposition for this law. `logistic_jitter`: a logistic posterior with a Gaussian prior and the window of
  `±75%`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ZigTemper

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasOne BiasSource BiasPath BiasRun BiasDrift
  BiasErgodic BiasGauss BiasPot BiasExp VaryMix VaryErg VaryAvg VaryBias VaryTemper ZigNoise ZigErg ZigBias

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

local notation "nn" => (cod E : ℝ)

variable {L g ψ : E → ℝ} {G : E → E} {m b M Γ γ sb Ls Gs S Sg X lam : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

/-! ### The proposition for every law with uniform geometric ergodicity -/

/-- **A noise level that depends on the position, random lengths** (`prop:random-length`(i), (ii)), for every law of the lengths with uniform geometric ergodicity. The noise
level is `θ g(x)`. The constants and the error are uniform in `|θ| ≤ Θ`. If `g² ∇L = ∇ψ + w`, then `aₙ - (ψ - π ψ)` solves the equation for the mean source of `w`,
and it is bounded by a constant times the bound of this source. -/
theorem state_law (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {Θ : ℝ} (Θ0 : 0 ≤ Θ) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (hg : Lev g sb Ls) (H : Law S p ν) (hE : Ergo L g S p ν Θ 0 lam) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a aₙ : E → ℝ,
      (∀ K ≥ K₀, ∀ θ : ℝ, |θ| ≤ Θ → Erg (Vk L (fun x => θ * g x) 1 (S / K) (p K) K) (wt lam) C ρ M' (μ K θ)) ∧
      Potv L ν lam (srv L ν) a ∧ Potv L ν lam (nsv L ν fun x => g x ^ 2) aₙ ∧
      (∃ C' : ℝ, ∀ (ψ : E → ℝ) (G : E → E) (A : ℝ), (∀ x, HasGradientAt ψ (G x) x) → Continuous G → (∀ x, |ψ x| ≤ A * wt lam x) →
        Potv L ν lam (wsv L ν (BiasNoise.rest L g G)) (fun x => aₙ x - (ψ x - ∫ y, ψ y ∂pos L)) ∧
          ∀ B : ℝ, 0 < B → (∀ x, |wsv L ν (BiasNoise.rest L g G) x| ≤ B * wt lam x) → ∀ x, |aₙ x - (ψ x - ∫ y, ψ y ∂pos L)| ≤ B * C' * wt lam x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ θ : ℝ, |θ| ≤ Θ → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K θ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * θ ^ 2 * (S / K) ^ 2 * ∫ x, aₙ x * f x ∂pos L| ≤
          ε * (S / K) ^ 2 := by
  haveI := H.prob
  have cg := lev_cont hg Ls0
  obtain ⟨q₀, K₂, C₂, ρ₂, M₂, D, Er⟩ := hE.1
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, h2⟩ := law_bias h hD S0 l0 Θ0 (X := 0) le_rfl sb0 Ls0 hg H hE
  refine ⟨C, ρ, M', K₀, fun K θ => μ K θ 0, a, aₙ, fun K hK θ hθ => ?_, pa, pn, ⟨C₂ / (1 - ρ₂), fun ψ G A hψ cG bψ => ?_⟩, fun ε ε0 => ?_⟩
  · have := h1 K hK θ 0 hθ (by simp)
    rwa [Nv, zero_mul, add_zero] at this
  · have ps := pot_split h H.supp pn cg hψ cG l0 bψ
    exact ⟨ps, fun B B0 hB x => pot_bound h H.supp D Er ps (wsv_cont h H.supp (rest_cont h cg cG)) B0 hB x⟩
  · obtain ⟨K₁, H1⟩ := h2 ε ε0
    refine ⟨K₁, fun K hK θ hθ f mf hf => ?_⟩
    have r := H1 K hK θ 0 hθ (by simp) f mf hf
    refine le_trans (le_of_eq ?_) r
    congr 1; ring

/-- **The decomposition `g² ∇L = ∇ψ + w`, random lengths** (`prop:random-length`(iii)). The noise level `θ g(x)` adds
`(c θ² h²/12) (Cov(f, ψ) + ⟨a_w, f⟩)` to the stationary mean of `f`, where `a_w` solves the equation for the mean source of `w`. -/
theorem split_law (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {Θ : ℝ} (Θ0 : 0 ≤ Θ) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (hg : Lev g sb Ls) (H : Law S p ν) (hE : Ergo L g S p ν Θ 0 lam) (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G) {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a aw : E → ℝ,
      (∀ K ≥ K₀, ∀ θ : ℝ, |θ| ≤ Θ → Erg (Vk L (fun x => θ * g x) 1 (S / K) (p K) K) (wt lam) C ρ M' (μ K θ)) ∧
      Potv L ν lam (srv L ν) a ∧ Potv L ν lam (wsv L ν (BiasNoise.rest L g G)) aw ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ θ : ℝ, |θ| ≤ Θ → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K θ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L -
          nn⁻¹ / 12 * θ ^ 2 * (S / K) ^ 2 * (BiasNoise.cv L f ψ + ∫ x, aw x * f x ∂pos L)| ≤ ε * (S / K) ^ 2 := by
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).differentiableAt.continuousAt
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, ⟨C', h3⟩, h2⟩ := state_law h hD S0 l0 Θ0 sb0 Ls0 hg H hE
  refine ⟨C, ρ, M', K₀, μ, a, _, h1, pa, (h3 ψ G A hψ cG bψ).1, fun ε ε0 => ?_⟩
  obtain ⟨K₁, H1⟩ := h2 ε ε0
  refine ⟨K₁, fun K hK θ hθ f mf hf => ?_⟩
  rw [← split_int h l0 pn cψ.measurable bψ mf hf]
  exact H1 K hK θ hθ f mf hf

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

/-! ### The assumptions on the law of the lengths and on the noise level -/

/-- The support of a law on the line is infinite if and only if the law is not concentrated on a finite set. -/
theorem inf_iff : ν.support.Infinite ↔ ∀ F : Set ℝ, F.Finite → ν Fᶜ ≠ 0 :=
  ⟨fun h F hF h0 => h (hF.subset (support_subset_of_isClosed hF.isClosed h0)), fun h hF => h _ hF measure_compl_support⟩

/-- A law that charges every interval `(0, ε)` has an infinite support. -/
theorem short_inf (h : ∀ ε : ℝ, 0 < ε → 0 < ν (Ioo 0 ε)) : ν.support.Infinite := fun hF => by
  have hF' : (Ioi 0 ∩ ν.support).Finite := hF.subset inter_subset_right
  obtain ⟨x, hx, hx'⟩ := nonempty_inter_support_of_pos (h 1 one_pos)
  obtain ⟨y, ⟨y0, -⟩, hy⟩ := exists_min_image _ id hF' ⟨x, hx.1, hx'⟩
  obtain ⟨z, hz, hz'⟩ := nonempty_inter_support_of_pos (h y y0)
  exact absurd (hy z ⟨hz.1, hz'⟩) (not_le.mpr hz.2)

/-- A law without point masses has an infinite support. -/
theorem noatoms_inf [IsProbabilityMeasure ν] [NullSingletonClass ν] : ν.support.Infinite := inf_iff.mpr fun F hF h0 => by
  have h1 := measure_add_measure_compl (μ := ν) hF.measurableSet
  rw [hF.measure_zero, h0, add_zero, measure_univ] at h1
  exact zero_ne_one h1

/-- **The assumptions of `prop:random-length`** on the law of the lengths and on the function `g` in the noise level. The support of the limit law is infinite, and `g` is bounded and Lipschitz.
In addition the gradient of `g` is Lipschitz, or the limit law charges every interval `(0, ε)`. -/
structure Adm (g : E → ℝ) (sb Ls Gs S : ℝ) (p : ℕ → ℕ → ℝ) (ν : Measure ℝ) : Prop where
  law : Law S p ν
  inf : ν.support.Infinite
  lev : Lev g sb Ls
  alt : Lev2 g sb Ls Gs ∨ ∀ ε : ℝ, 0 < ε → 0 < ν (Ioo 0 ε)

theorem Adm.ergo (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs)
    (H : Adm g sb Ls Gs S p ν) : Ergo L g S p ν Sg X lam := by
  rcases H.alt with a | a
  · exact ergo_two h hD S0 l0 Sg0 X0 sb0 Ls0 Gs0 a H.law H.inf
  · exact ergo_len h hD S0 l0 Sg0 X0 sb0 Ls0 H.lev ⟨H.law.prob, H.law.supp, H.law.wts, H.law.conv, a⟩

/-- **`prop:random-length`(i), (ii)** for every regular target in dimension `D ≥ 2` and every `S > 0`. -/
theorem random_state (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {Θ : ℝ} (Θ0 : 0 ≤ Θ) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (Gs0 : 0 ≤ Gs) (H : Adm g sb Ls Gs S p ν) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a aₙ : E → ℝ,
      (∀ K ≥ K₀, ∀ θ : ℝ, |θ| ≤ Θ → Erg (Vk L (fun x => θ * g x) 1 (S / K) (p K) K) (wt lam) C ρ M' (μ K θ)) ∧
      Potv L ν lam (srv L ν) a ∧ Potv L ν lam (nsv L ν fun x => g x ^ 2) aₙ ∧
      (∃ C' : ℝ, ∀ (ψ : E → ℝ) (G : E → E) (A : ℝ), (∀ x, HasGradientAt ψ (G x) x) → Continuous G → (∀ x, |ψ x| ≤ A * wt lam x) →
        Potv L ν lam (wsv L ν (BiasNoise.rest L g G)) (fun x => aₙ x - (ψ x - ∫ y, ψ y ∂pos L)) ∧
          ∀ B : ℝ, 0 < B → (∀ x, |wsv L ν (BiasNoise.rest L g G) x| ≤ B * wt lam x) → ∀ x, |aₙ x - (ψ x - ∫ y, ψ y ∂pos L)| ≤ B * C' * wt lam x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ θ : ℝ, |θ| ≤ Θ → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K θ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * θ ^ 2 * (S / K) ^ 2 * ∫ x, aₙ x * f x ∂pos L| ≤
          ε * (S / K) ^ 2 :=
  state_law h hD S0 l0 Θ0 sb0 Ls0 H.lev H.law (H.ergo h hD S0 l0 Θ0 le_rfl sb0 Ls0 Gs0)

/-- **`prop:random-length`(iii)**, the decomposition `g² ∇L = ∇ψ + w`. -/
theorem random_split (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {Θ : ℝ} (Θ0 : 0 ≤ Θ) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (Gs0 : 0 ≤ Gs) (H : Adm g sb Ls Gs S p ν) (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G) {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a aw : E → ℝ,
      (∀ K ≥ K₀, ∀ θ : ℝ, |θ| ≤ Θ → Erg (Vk L (fun x => θ * g x) 1 (S / K) (p K) K) (wt lam) C ρ M' (μ K θ)) ∧
      Potv L ν lam (srv L ν) a ∧ Potv L ν lam (wsv L ν (BiasNoise.rest L g G)) aw ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ θ : ℝ, |θ| ≤ Θ → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K θ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L -
          nn⁻¹ / 12 * θ ^ 2 * (S / K) ^ 2 * (BiasNoise.cv L f ψ + ∫ x, aw x * f x ∂pos L)| ≤ ε * (S / K) ^ 2 :=
  split_law h hD S0 l0 Θ0 sb0 Ls0 H.lev H.law (H.ergo h hD S0 l0 Θ0 le_rfl sb0 Ls0 Gs0) hψ cG bψ

/-- **`prop:random-length`(iii)**, a constant noise level `σ` and the factor `1 + χ h²` of the scores. -/
theorem random_const (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (H : Law S p ν)
    (inf : ν.support.Infinite) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Vk L (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) (p K) K) (wt lam) C ρ M' (μ K σ χ)) ∧
      Potv L ν lam (srv L ν) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - (nn⁻¹ / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * BiasNoise.covL L f| ≤
          ε * (S / K) ^ 2 :=
  const_law h hD S0 l0 Sg0 X0 H (ergo_two h hD S0 l0 Sg0 X0 zero_le_one le_rfl le_rfl (lev2_const (by simp)) H inf)

/-- **Weak noise tempers every regular target at every `S > 0` when the limit law of the lengths has an infinite support.** -/
theorem random_temper (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (H : Law S p ν)
    (inf : ν.support.Infinite) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Vk L (fun _ => σ) 1 (S / K) (p K) K) (wt lam) C ρ M' (μ K σ)) ∧ Potv L ν lam (srv L ν) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 * BiasNoise.covL L f| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, h2⟩ := random_const h hD S0 l0 Sg0 (X := 0) le_rfl H inf
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ 0, a, fun K hK σ hσ => ?_, pa, fun ε ε0 => ?_⟩
  · have := h1 K hK σ 0 hσ (by simp)
    rwa [zero_mul, add_zero] at this
  · obtain ⟨K₁, H1⟩ := h2 ε ε0
    refine ⟨K₁, fun K hK σ hσ f mf hf => ?_⟩
    have r := H1 K hK σ 0 hσ (by simp) f mf hf
    rwa [sub_zero] at r

/-- **The factor `1 + c σ² h²/12` of the scores removes the leading noise term**, for lengths with an infinite support, every regular target and every `S > 0`. -/
theorem random_detemper (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (H : Law S p ν)
    (inf : ν.support.Infinite) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Vk L (fun _ => σ) (1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12) (S / K) (p K) K) (wt lam) C ρ M' (μ K σ)) ∧
      Potv L ν lam (srv L ν) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, h2⟩ := random_const h hD S0 l0 Sg0 (X := nn⁻¹ / 12 * Sg ^ 2) (by positivity) H inf
  have e : ∀ (K : ℕ) (σ : ℝ), 1 + nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 = 1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12 := fun K σ => by ring
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ (nn⁻¹ / 12 * σ ^ 2), a, fun K hK σ hσ => ?_, pa, fun ε ε0 => ?_⟩
  · have := h1 K hK σ _ hσ (BiasNoise.theta_bd hσ)
    rwa [e] at this
  · obtain ⟨K₁, H1⟩ := h2 ε ε0
    refine ⟨K₁, fun K hK σ hσ f mf hf => ?_⟩
    have r := H1 K hK σ _ hσ (BiasNoise.theta_bd hσ) f mf hf
    rwa [sub_self, zero_mul, zero_mul, sub_zero] at r

/-! ### The jitter window -/

section window

variable {j Sb : ℝ}

/-- The numbers of steps `k ≤ K` with `(1 - j) K / 2 ≤ k ≤ (1 + j) K / 2`. -/
noncomputable def win (j : ℝ) (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter fun k => (1 - j) / 2 * K ≤ k ∧ (k : ℝ) ≤ (1 + j) / 2 * K

/-- The uniform law on the window `win j K`. For odd `K` the window can be empty, and then the number of steps is `0`. -/
noncomputable def jit (j : ℝ) (K k : ℕ) : ℝ := if k ∈ win j K then ((win j K).card : ℝ)⁻¹ else if win j K = ∅ ∧ k = 0 then 1 else 0

/-- The uniform law on `[(1 - j) Sb, (1 + j) Sb]`. -/
noncomputable def jnu (j Sb : ℝ) : Measure ℝ := ENNReal.ofReal (2 * j * Sb)⁻¹ • volume.restrict (Ioc ((1 - j) * Sb) ((1 + j) * Sb))

theorem int_jnu (S0 : 0 < Sb) (j0 : 0 < j) (F : ℝ → ℝ) : ∫ T, F T ∂jnu j Sb = (2 * j * Sb)⁻¹ * ∫ T in ((1 - j) * Sb)..((1 + j) * Sb), F T := by
  rw [jnu, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_right (by linarith) S0.le)]

theorem win_eq (j1 : j ≤ 1) (j0 : 0 < j) (K : ℕ) : win j K = Finset.Ico ⌈(1 - j) / 2 * K⌉₊ (⌊(1 + j) / 2 * K⌋₊ + 1) := by
  have K0 : (0 : ℝ) ≤ K := K.cast_nonneg
  ext k
  rw [win, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, Nat.ceil_le, Nat.lt_succ_iff, Nat.lt_succ_iff, Nat.le_floor_iff (by positivity)]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have : (k : ℝ) ≤ K := h.2.trans (mul_le_of_le_one_left K0 (by linarith))
  exact_mod_cast this

/-- Riemann sums over the window. -/
theorem win_sum (j0 : 0 < j) (j1 : j ≤ 1) {g : ℝ → ℝ} (cg : Continuous g) :
    Tendsto (fun K : ℕ => ∑ k ∈ win j K, g (k / K) * (1 / K)) atTop (𝓝 (∫ s in ((1 - j) / 2)..((1 + j) / 2), g s)) := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn cg.continuousOn
  have a0 : 0 ≤ (1 - j) / 2 := by linarith
  have b0 : 0 ≤ (1 + j) / 2 := by linarith
  have r := (WienerIntegral.riemann cg b0).sub (WienerIntegral.riemann cg a0)
  rw [intervalIntegral.integral_interval_sub_left (cg.intervalIntegrable _ _) (cg.intervalIntegrable _ _)] at r
  have z : Tendsto (fun K : ℕ => 2 * B * (1 / (K : ℝ))) atTop (𝓝 0) := by simpa using tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul (2 * B)
  have d : Tendsto (fun K : ℕ => ∑ k ∈ win j K, g (k / K) * (1 / K) -
      (∑ k ∈ Finset.range ⌊(1 + j) / 2 * (K : ℝ)⌋₊, g (k / K) * (1 / K) - ∑ k ∈ Finset.range ⌊(1 - j) / 2 * (K : ℝ)⌋₊, g (k / K) * (1 / K))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ z
    filter_upwards [eventually_gt_atTop 0] with K hK
    have K0 : (0 : ℝ) < K := by exact_mod_cast hK
    have bd : ∀ k : ℕ, (k : ℝ) ≤ K → ‖g (k / K) * (1 / K)‖ ≤ B * (1 / K) := fun k hk => by
      rw [norm_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / K)]
      exact mul_le_mul_of_nonneg_right (hB _ ⟨by positivity, (div_le_one K0).mpr hk⟩) (by positivity)
    have B0 : 0 ≤ B * (1 / K) := (norm_nonneg _).trans (bd 0 (by simp))
    have n1 : ((⌊(1 + j) / 2 * (K : ℝ)⌋₊ : ℕ) : ℝ) ≤ K := (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left K0.le (by linarith))
    have n2 : ((⌊(1 - j) / 2 * (K : ℝ)⌋₊ : ℕ) : ℝ) ≤ K := (Nat.floor_le (by positivity)).trans (mul_le_of_le_one_left K0.le (by linarith))
    have le : ⌈(1 - j) / 2 * (K : ℝ)⌉₊ ≤ ⌊(1 + j) / 2 * (K : ℝ)⌋₊ + 1 :=
      (Nat.ceil_mono (mul_le_mul_of_nonneg_right (by linarith) K0.le)).trans (Nat.ceil_le_floor_add_one _)
    rw [win_eq j1 j0, Finset.sum_Ico_eq_sub _ le, Finset.sum_range_succ]
    have c1 := Nat.floor_le_ceil ((1 - j) / 2 * (K : ℝ))
    have c2 := Nat.ceil_le_floor_add_one ((1 - j) / 2 * (K : ℝ))
    rcases Nat.lt_or_ge ⌊(1 - j) / 2 * (K : ℝ)⌋₊ ⌈(1 - j) / 2 * (K : ℝ)⌉₊ with c | c
    · have e : ⌈(1 - j) / 2 * (K : ℝ)⌉₊ = ⌊(1 - j) / 2 * (K : ℝ)⌋₊ + 1 := le_antisymm c2 c
      rw [e, Finset.sum_range_succ]
      refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (le_trans (add_le_add (bd _ n1) (bd _ n2)) (le_of_eq (by ring))))
      congr 1; ring
    · rw [le_antisymm c c1]
      refine le_trans (le_of_eq ?_) ((bd _ n1).trans (by linarith))
      congr 1; ring
  have s := d.add r
  rw [zero_add] at s
  exact s.congr fun K => by ring

theorem win_card (j0 : 0 < j) (j1 : j ≤ 1) : Tendsto (fun K : ℕ => ((win j K).card : ℝ) * (1 / K)) atTop (𝓝 j) := by
  have h := win_sum j0 j1 (g := fun _ => 1) continuous_const
  have e : ∫ _ in ((1 - j) / 2)..((1 + j) / 2), (1 : ℝ) = j := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [e] at h
  exact h.congr fun K => by rw [Finset.sum_const, nsmul_eq_mul, one_mul]

theorem jit_sum {K : ℕ} (hK : (win j K).Nonempty) (F : ℕ → ℝ) : ∑ k ∈ Finset.range (K + 1), jit j K k * F k = ((win j K).card : ℝ)⁻¹ * ∑ k ∈ win j K, F k := by
  have sub : win j K ⊆ Finset.range (K + 1) := Finset.filter_subset _ _
  rw [Finset.mul_sum, ← Finset.sum_subset sub fun k _ hk => by rw [jit, if_neg hk, if_neg fun h => hK.ne_empty h.1, zero_mul]]
  exact Finset.sum_congr rfl fun k hk => by rw [jit, if_pos hk]

/-- **The uniform law on the window** belongs to the class `Law`, and the lengths converge to the uniform law on `[(1 - j) Sb, (1 + j) Sb]`. -/
theorem law_jit (S0 : 0 < Sb) (j0 : 0 < j) (j1 : j ≤ 1) : Law (2 * Sb) (jit j) (jnu j Sb) := by
  refine ⟨⟨?_⟩, ?_, fun K hK => ⟨fun k => ?_, ?_⟩, fun G cG => ?_⟩
  · have e : (1 + j) * Sb - (1 - j) * Sb = 2 * j * Sb := by ring
    rw [jnu, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, e, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  · refine Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioc).mono fun T hT => ⟨?_, hT.2.trans (mul_le_mul_of_nonneg_right (by linarith) S0.le)⟩) _
    exact (mul_nonneg (by linarith) S0.le).trans hT.1.le
  · unfold jit; split_ifs <;> positivity
  · rcases (win j K).eq_empty_or_nonempty with h | h
    · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun k _ hk => by rw [jit, if_neg (by simp [h]), if_neg fun hh => hk hh.2]]
      rw [jit, if_neg (by simp [h]), if_pos ⟨h, rfl⟩]
    · have := jit_sum h fun _ => 1
      simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
      rw [this, inv_mul_cancel₀ (by exact_mod_cast h.card_pos.ne')]
  · have r := (win_sum j0 j1 (g := fun s => G (2 * Sb * s)) (cG.comp (by fun_prop))).div (win_card j0 j1) j0.ne'
    have i := intervalIntegral.integral_comp_mul_left (a := (1 - j) / 2) (b := (1 + j) / 2) G (show 2 * Sb ≠ 0 by positivity)
    have e1 : 2 * Sb * ((1 - j) / 2) = (1 - j) * Sb := by ring
    have e2 : 2 * Sb * ((1 + j) / 2) = (1 + j) * Sb := by ring
    rw [e1, e2, smul_eq_mul] at i
    have e3 : (∫ s in ((1 - j) / 2)..((1 + j) / 2), G (2 * Sb * s)) / j = ∫ T, G T ∂jnu j Sb := by
      rw [i, int_jnu S0 j0]; field_simp
    rw [e3] at r
    refine r.congr' ?_
    filter_upwards [eventually_gt_atTop 0, (win_card j0 j1).eventually (lt_mem_nhds j0)] with K hK hc
    have K0 : (0 : ℝ) < K := by exact_mod_cast hK
    have ne : (win j K).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; rintro h
      rw [h, Finset.card_empty, Nat.cast_zero, zero_mul] at hc; exact lt_irrefl _ hc
    have c0 : (0 : ℝ) < (win j K).card := by exact_mod_cast ne.card_pos
    rw [jit_sum ne fun k => G (k * (2 * Sb / K)), Pi.div_apply, ← Finset.sum_mul, mul_div_mul_right _ _ (by positivity : (1 : ℝ) / K ≠ 0), div_eq_inv_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; ring

theorem jit_inf (S0 : 0 < Sb) (j0 : 0 < j) (j1 : j ≤ 1) : (jnu j Sb).support.Infinite := by
  haveI := (law_jit S0 j0 j1).prob
  haveI : NullSingletonClass (jnu j Sb) := ⟨fun x => by rw [jnu, Measure.smul_apply, measure_singleton, smul_zero]⟩
  exact noatoms_inf

/-- The window for the mean number `n` of steps. -/
theorem win_two (n : ℕ) : win j (2 * n) = (Finset.range (2 * n + 1)).filter fun k : ℕ => (1 - j) * n ≤ k ∧ (k : ℝ) ≤ (1 + j) * n := by
  unfold win
  refine Finset.filter_congr fun k _ => ?_
  have e1 : (1 - j) / 2 * ((2 * n : ℕ) : ℝ) = (1 - j) * n := by push_cast; ring
  have e2 : (1 + j) / 2 * ((2 * n : ℕ) : ℝ) = (1 + j) * n := by push_cast; ring
  rw [e1, e2]

/-- The uniform law on the numbers `k` of steps with `(1 - j) n ≤ k ≤ (1 + j) n`. -/
noncomputable def jw (j : ℝ) (n k : ℕ) : ℝ :=
  if (1 - j) * n ≤ k ∧ (k : ℝ) ≤ (1 + j) * n then (((Finset.range (2 * n + 1)).filter fun i : ℕ => (1 - j) * n ≤ i ∧ (i : ℝ) ≤ (1 + j) * n).card : ℝ)⁻¹ else 0

theorem jit_two (j0 : 0 < j) (j1 : j ≤ 1) (n : ℕ) : jit j (2 * n) = jw j n := by
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have mem : ∀ k : ℕ, k ∈ win j (2 * n) ↔ (1 - j) * n ≤ k ∧ (k : ℝ) ≤ (1 + j) * n := fun k => by
    rw [win_two, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    have : (k : ℝ) ≤ 2 * n := h.2.trans (mul_le_mul_of_nonneg_right (by linarith) n0)
    have : k ≤ 2 * n := by exact_mod_cast this
    omega
  have ne : win j (2 * n) ≠ ∅ := Finset.ne_empty_of_mem ((mem n).mpr ⟨mul_le_of_le_one_left n0 (by linarith), le_mul_of_one_le_left n0 (by linarith)⟩)
  funext k
  unfold jit jw
  by_cases hk : k ∈ win j (2 * n)
  · rw [if_pos hk, if_pos ((mem k).mp hk), win_two]
  · rw [if_neg hk, if_neg fun h => ne h.1, if_neg fun h => hk ((mem k).mpr h)]

theorem step_two (Sb : ℝ) (n : ℕ) : 2 * Sb / ((2 * n : ℕ) : ℝ) = Sb / n := by push_cast; exact mul_div_mul_left _ _ two_ne_zero

/-- The averaged kernel and the averaged sources for the window are means over `[(1 - j) Sb, (1 + j) Sb]`. -/
theorem jnu_means (h : Tame L m b M Γ γ) (S0 : 0 < Sb) (j0 : 0 < j) (j1 : j ≤ 1) (x : E) :
    (∀ f : E → ℝ, Continuous f → ∫ y, f y ∂Pv L (jnu j Sb) x = (2 * j * Sb)⁻¹ * ∫ T in ((1 - j) * Sb)..((1 + j) * Sb), ∫ y, f y ∂Pk L T x) ∧
      srv L (jnu j Sb) x = (2 * j * Sb)⁻¹ * ∫ T in ((1 - j) * Sb)..((1 + j) * Sb), src L (DKD 1) T x ∧
        ∀ g : E → ℝ, nsv L (jnu j Sb) g x = (2 * j * Sb)⁻¹ * ∫ T in ((1 - j) * Sb)..((1 + j) * Sb), nsrc L T g x := by
  have H := law_jit S0 j0 j1
  haveI := H.prob
  exact ⟨fun f cf => by rw [int_Pv h H.supp cf, int_jnu S0 j0], int_jnu S0 j0 _, fun g => int_jnu S0 j0 _⟩

/-- **`prop:random-length` for the jitter window**, a noise level that depends on the position. The number of steps is uniform on the integers in `[(1 - j) n, (1 + j) n]` and the step size is
`Sb / n`. The function `g` is bounded with a bounded and Lipschitz gradient. -/
theorem jitter_state (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < Sb) (j0 : 0 < j) (j1 : j ≤ 1) (l0 : 0 < lam) {Θ : ℝ} (Θ0 : 0 ≤ Θ) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (hg : Lev2 g sb Ls Gs) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a aₙ : E → ℝ,
      (∀ n ≥ K₀, ∀ θ : ℝ, |θ| ≤ Θ → Erg (Vk L (fun x => θ * g x) 1 (Sb / n) (jw j n) (2 * n)) (wt lam) C ρ M' (μ n θ)) ∧
      (Continuous a ∧ (∃ A, ∀ x, |a x| ≤ A * wt lam x) ∧ ∫ x, a x ∂pos L = 0 ∧
        ∀ x, a x - (2 * j * Sb)⁻¹ * ∫ T in ((1 - j) * Sb)..((1 + j) * Sb), ∫ y, a y ∂Pk L T x = (2 * j * Sb)⁻¹ * ∫ T in ((1 - j) * Sb)..((1 + j) * Sb), src L (DKD 1) T x) ∧
      (Continuous aₙ ∧ (∃ A, ∀ x, |aₙ x| ≤ A * wt lam x) ∧ ∫ x, aₙ x ∂pos L = 0 ∧
        ∀ x, aₙ x - (2 * j * Sb)⁻¹ * ∫ T in ((1 - j) * Sb)..((1 + j) * Sb), ∫ y, aₙ y ∂Pk L T x =
          (2 * j * Sb)⁻¹ * ∫ T in ((1 - j) * Sb)..((1 + j) * Sb), nsrc L T (fun x => g x ^ 2) x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ n ≥ K₁, ∀ θ : ℝ, |θ| ≤ Θ → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ n θ - ∫ y, f y ∂pos L - (Sb / n) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * θ ^ 2 * (Sb / n) ^ 2 * ∫ x, aₙ x * f x ∂pos L| ≤
          ε * (Sb / n) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, -, h2⟩ :=
    random_state h hD (show 0 < 2 * Sb by positivity) l0 Θ0 sb0 Ls0 Gs0 ⟨law_jit S0 j0 j1, jit_inf S0 j0 j1, hg.lev, .inl hg⟩
  refine ⟨C, ρ, M', K₀, fun n => μ (2 * n), a, aₙ, fun n hn θ hθ => ?_, ⟨pa.cont, pa.bd, pa.mean, fun x => ?_⟩, ⟨pn.cont, pn.bd, pn.mean, fun x => ?_⟩, fun ε ε0 => ?_⟩
  · have := h1 (2 * n) (by omega) θ hθ
    rwa [step_two, jit_two j0 j1] at this
  · obtain ⟨u1, u2, -⟩ := jnu_means h S0 j0 j1 x
    rw [← u1 a pa.cont, ← u2]; exact pa.eq x
  · obtain ⟨u1, -, u3⟩ := jnu_means h S0 j0 j1 x
    rw [← u1 aₙ pn.cont, ← u3]; exact pn.eq x
  · obtain ⟨K₁, H1⟩ := h2 ε ε0
    refine ⟨K₁, fun n hn θ hθ f mf hf => ?_⟩
    have := H1 (2 * n) (by omega) θ hθ f mf hf
    rwa [step_two] at this

/-- **`prop:random-length`(iii) for the jitter window**: a constant noise level tempers every regular target at every mean length `Sb > 0`. -/
theorem jitter_temper (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < Sb) (j0 : 0 < j) (j1 : j ≤ 1) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ n ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Vk L (fun _ => σ) 1 (Sb / n) (jw j n) (2 * n)) (wt lam) C ρ M' (μ n σ)) ∧
      Potv L (jnu j Sb) lam (srv L (jnu j Sb)) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ n ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ n σ - ∫ y, f y ∂pos L - (Sb / n) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * σ ^ 2 * (Sb / n) ^ 2 * BiasNoise.covL L f| ≤ ε * (Sb / n) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, h2⟩ := random_temper h hD (show 0 < 2 * Sb by positivity) l0 Sg0 (law_jit S0 j0 j1) (jit_inf S0 j0 j1)
  refine ⟨C, ρ, M', K₀, fun n => μ (2 * n), a, fun n hn σ hσ => ?_, pa, fun ε ε0 => ?_⟩
  · have := h1 (2 * n) (by omega) σ hσ
    rwa [step_two, jit_two j0 j1] at this
  · obtain ⟨K₁, H1⟩ := h2 ε ε0
    refine ⟨K₁, fun n hn σ hσ f mf hf => ?_⟩
    have := H1 (2 * n) (by omega) σ hσ f mf hf
    rwa [step_two] at this

end window

/-- **Instance: the posterior law of logistic regression with a Gaussian prior**, the jitter window of `±75%`, every mean length `Sb > 0`. The vector `v i` is the predictor of observation `i`
times its sign. -/
theorem logistic_jitter (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (lm0 : 0 < lm)
    (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {ι : Type*} [Fintype ι] (v : ι → E) :
    ∃ L : E → ℝ, (∃ C₀ : ℝ, ∀ x, L x = ⟪x, A x⟫ / 2 + ∑ i, log (1 + exp ⟪v i, x⟫) + C₀) ∧ IsProbabilityMeasure (pos L) ∧
      ∀ Sb lam Sg : ℝ, 0 < Sb → 0 < lam → 0 ≤ Sg → ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
        (∀ n ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Vk L (fun _ => σ) 1 (Sb / n) (jw (3 / 4) n) (2 * n)) (wt lam) C ρ M' (μ n σ)) ∧
        Potv L (jnu (3 / 4) Sb) lam (srv L (jnu (3 / 4) Sb)) a ∧
        ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ n ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ y, f y ∂μ n σ - ∫ y, f y ∂pos L - (Sb / n) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * σ ^ 2 * (Sb / n) ^ 2 * BiasNoise.covL L f| ≤ ε * (Sb / n) ^ 2 := by
  obtain ⟨C₀, m, b, M, Γ, γ, h⟩ := GapMix.logistic sA lm0 hA v
  exact ⟨_, ⟨C₀, fun x => by simp only [add_zero]⟩, h.prob, fun Sb lam Sg S0 l0 Sg0 => jitter_temper h hD S0 (by norm_num) (by norm_num) l0 Sg0⟩

end RTS.ZigTemper
