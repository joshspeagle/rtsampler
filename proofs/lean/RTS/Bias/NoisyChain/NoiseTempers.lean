import RTS.Bias.NoisyChain.NoisyChainBias

/-!
# Weak score noise tempers the target (paper: `thm:gauss`, `res:tempering`(i), `res:state-noise`, `prop:detemper`)

* `UErgN`: uniform geometric ergodicity of the chain with exact trajectories and of the discrete chains. This is the form in which the drift condition and
  the Doeblin condition enter. `uerg_radial` proves it for radial targets in dimension `D ≥ 3` and every trajectory length.
* `noisy_bias`: the expansion of the stationary law for a noise level that depends on the position and a score factor `1 + χ h²`.
* `const_noise`: for the constant noise level `σ` the law is `π (1 + h² a + η (L - π L)) + o(h²)` with `η = c σ² h²/12`.
* `radial_noise`, `gauss_noise`: radial targets of the class and the Gaussian, every `S > 0`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

set_option linter.unusedSectionVars false

namespace RTS.BiasNoise

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity ShadowGauss BiasHarris BiasAbstract BiasKernel BiasLimit BiasTame BiasOne BiasRun BiasPath
  BiasSource BiasMain BiasPot BiasErgodic BiasExp BiasGauss BiasDrift GaussianStart

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)

/-- Uniform geometric ergodicity of the chain with exact trajectories and of the discrete chains with noise levels in the class `G`. -/
def UErgN (L : E → ℝ) (S lam : ℝ) (G : (E → ℝ) → Prop) : Prop :=
  (∃ q K₁ C ρ M' : ℝ, Drift (Pk L S) (wt lam) q K₁ ∧ Erg (Pk L S) (wt lam) C ρ M' (pos L)) ∧
    ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, G sg → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 →
      Drift (ker ((unif E).prod (noise E K)) (nF (scr L) sg a (DKD 1) S K)) (wt lam) q K₁ ∧
        ∃ μ, Erg (ker ((unif E).prod (noise E K)) (nF (scr L) sg a (DKD 1) S K)) (wt lam) C ρ M' μ

/-- The covariance of `f` and the energy under the target. -/
noncomputable def covL (L f : E → ℝ) : ℝ := ∫ x, f x * L x ∂pos L - (∫ x, f x ∂pos L) * ∫ x, L x ∂pos L

/-- A solution of `a - P a = q` with the properties that the paper uses. -/
structure Pot (L : E → ℝ) (S lam : ℝ) (q a : E → ℝ) : Prop where
  cont : Continuous a
  bd : ∃ A, ∀ x, |a x| ≤ A * wt lam x
  eq : ∀ x, a x - ∫ y, a y ∂Pk L S x = q x
  mean : ∫ x, a x ∂pos L = 0

variable {L : E → ℝ} {g : E → ℝ} {m b M Γ γ sb Ls S Sg X lam : ℝ}

theorem Nk_nF (L g : E → ℝ) (S : ℝ) (K : ℕ) (σ χ : ℝ) : Nk L g S K σ χ K =
    ker ((unif E).prod (noise E K)) (nF (scr L) (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (DKD 1) S K) := by
  rw [Nk, Fk, nF, DKD_scale (S / K)]

variable [Nontrivial E]

theorem Pot.unique (h : Tame L m b M Γ γ) {q K₁ C ρ M' : ℝ} (D : Drift (Pk L S) (wt lam) q K₁) (Er : Erg (Pk L S) (wt lam) C ρ M' (pos L))
    {r a a' : E → ℝ} (ha : Pot L S lam r a) (ha' : Pot L S lam r a') : a = a' := by
  haveI := markov_Pk h S
  obtain ⟨A, hA⟩ := ha.bd
  obtain ⟨A', hA'⟩ := ha'.bd
  exact solve_unique Er D ha.cont.measurable ha'.cont.measurable hA hA' ha.eq ha'.eq ha.mean ha'.mean

/-- The centred energy solves the equation for a constant noise level. -/
theorem pot_L (h : Tame L m b M Γ γ) (l0 : 0 < lam) (S : ℝ) : Pot L S lam (nsrc L S fun _ => 1) fun x => L x - ∫ y, L y ∂pos L := by
  haveI := h.prob
  haveI := markov_Pk h S
  obtain ⟨B, B0, hB⟩ := L0_growth h l0
  obtain ⟨B', B0', hB'⟩ := L_growth h l0
  have cL := h.smooth.continuous
  have iL := pos_int h cL.measurable hB'
  refine ⟨cL.sub continuous_const, ⟨B, hB⟩, fun x => ?_, ?_⟩
  · have i : Integrable (fun u : Dir E => L (fl L S (x, u)).1) (unif E) :=
      int_cont (f := fun z => L (fl L S z).1) (cL.comp (continuous_fst.comp (cont_fl h S))) x
    have cL' : Continuous fun x => L x - ∫ y, L y ∂pos L := cL.sub continuous_const
    rw [nsrc_one h S x, int_Pk h S cL'.measurable, int_Pk h S cL.measurable, integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]
    ring
  · rw [integral_sub iL (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

theorem covL_eq (h : Tame L m b M Γ γ) (l0 : 0 < lam) {f : E → ℝ} (mf : Measurable f) {A : ℝ} (hf : ∀ x, |f x| ≤ A * wt lam x) :
    Integrable (fun x => (L x - ∫ y, L y ∂pos L) * f x) (pos L) ∧ ∫ x, (L x - ∫ y, L y ∂pos L) * f x ∂pos L = covL L f := by
  haveI := h.prob
  obtain ⟨B, B0, hB⟩ := L_growth h l0
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hf 0)) (wt_pos _ _)
  have i1 : Integrable (fun x => f x * L x) (pos L) := by
    refine ((h.expint (lam + lam)).const_mul (A * B)).mono' (mf.mul h.smooth.continuous.measurable).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, exp_add]
    calc |f x| * |L x| ≤ (A * wt lam x) * (B * wt lam x) := mul_le_mul (hf x) (hB x) (abs_nonneg _) (mul_nonneg A0 (wt_pos _ _).le)
      _ = _ := by unfold wt; ring
  have i2 := (pos_int h mf hf).const_mul (∫ y, L y ∂pos L)
  have e : (fun x => (L x - ∫ y, L y ∂pos L) * f x) = fun x => f x * L x - (∫ y, L y ∂pos L) * f x := by funext x; ring
  rw [e]
  refine ⟨i1.sub i2, ?_⟩
  rw [integral_sub i1 i2, integral_const_mul, covL]; ring

/-- The pairing with the density correction. -/
theorem an_pair (h : Tame L m b M Γ γ) (l0 : 0 < lam) {q q' a aₙ : E → ℝ} (ha : Pot L S lam q a) (hn : Pot L S lam q' aₙ) (θ χ : ℝ) {f : E → ℝ}
    (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) :
    ∫ x, an L a aₙ θ χ x * f x ∂pos L = ∫ x, a x * f x ∂pos L + θ * ∫ x, aₙ x * f x ∂pos L - χ * covL L f := by
  have key : ∀ {q a : E → ℝ}, Pot L S lam q a → Integrable (fun x => a x * f x) (pos L) := fun {q a} ha => by
    obtain ⟨A, hA⟩ := ha.bd
    have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA 0)) (wt_pos _ _)
    refine ((h.expint (lam + lam)).const_mul A).mono' (ha.cont.measurable.mul mf).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, exp_add]
    calc |a x| * |f x| ≤ (A * wt lam x) * wt lam x := mul_le_mul (hA x) (hf x) (abs_nonneg _) (mul_nonneg A0 (wt_pos _ _).le)
      _ = _ := by unfold wt; ring
  obtain ⟨i3, e3⟩ := covL_eq h l0 mf (A := 1) fun x => by rw [one_mul]; exact hf x
  have i1 := key ha
  have i2 := (key hn).const_mul θ
  have i12 : Integrable (fun x => a x * f x + θ * (aₙ x * f x)) (pos L) := i1.add i2
  rw [← e3, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← integral_sub i12 (i3.const_mul χ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [an]; ring

/-- **The expansion of the stationary law** for the noise level `σ g(x)` and the score factor `1 + χ h²`. -/
theorem noisy_bias (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls) {G : (E → ℝ) → Prop} (U : UErgN L S lam G) (hG : ∀ σ : ℝ, |σ| ≤ Sg → G fun x => σ * g x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a aₙ : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Nk L g S K σ χ K) (wt lam) C ρ M' (μ K σ χ)) ∧
      Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (nsrc L S fun x => g x ^ 2) aₙ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * (∫ x, a x * f x ∂pos L + nn⁻¹ / 12 * σ ^ 2 * ∫ x, aₙ x * f x ∂pos L - χ * covL L f)| ≤
          ε * (S / K) ^ 2 := by
  classical
  haveI := h.prob
  obtain ⟨⟨q₀, K₁, C, ρ, M', D, Er⟩, q₁, K₂, C₁, ρ₁, M₁, K₀, hE⟩ := U
  have cg := lev_cont hg Ls0
  have cg2 : Continuous fun x => g x ^ 2 := cg.pow 2
  have hg2 : ∀ x, |g x ^ 2| ≤ sb ^ 2 := fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg.bd x) 2
  obtain ⟨A, A0, hA⟩ := src_growth h (DKD 1) S0.le l0
  obtain ⟨a, ca, ba, ea, a0, -⟩ := potential h D Er (src_cont h (DKD 1) S) A0 hA (src_mean h hD (DKD 1) S)
  obtain ⟨B, B0, hB⟩ := nsrc_growth h S0.le l0 cg2 hg2
  obtain ⟨aₙ, cn, bn, en, n0, -⟩ := potential h D Er (nsrc_cont h S cg2) B0 hB (nsrc_mean h hD S0.le cg2 hg2)
  obtain ⟨K₃, k3, H3⟩ := large (Sg := Sg) S0 X0 sb0 Ls0 hg
  have hE' : ∀ K ≥ max K₀ K₃, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Drift (Nk L g S K σ χ K) (wt lam) q₁ K₂ ∧ ∃ μ, Erg (Nk L g S K σ χ K) (wt lam) C₁ ρ₁ M₁ μ :=
    fun K hK σ χ hσ hχ => by
      obtain ⟨-, -, c⟩ := (H3 K ((le_max_right _ _).trans hK)).2.2 σ χ hσ hχ
      have c' := abs_le.mp c
      rw [Nk_nF]
      exact hE K ((le_max_left _ _).trans hK) _ (hG σ hσ) _ (by linarith [c'.1]) (by linarith [c'.2])
  let μ : ℕ → ℝ → ℝ → Measure E := fun K σ χ => if hK : ∃ μ, Erg (Nk L g S K σ χ K) (wt lam) C₁ ρ₁ M₁ μ then hK.choose else pos L
  have hμ : ∀ K ≥ max K₀ K₃, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Drift (Nk L g S K σ χ K) (wt lam) q₁ K₂ ∧ Erg (Nk L g S K σ χ K) (wt lam) C₁ ρ₁ M₁ (μ K σ χ) :=
    fun K hK σ χ hσ hχ => by
      obtain ⟨d, e⟩ := hE' K hK σ χ hσ hχ
      refine ⟨d, ?_⟩
      simp only [μ]; rw [dif_pos e]; exact e.choose_spec
  have pa : Pot L S lam (src L (DKD 1) S) a := ⟨ca, ⟨_, ba⟩, ea, a0⟩
  have pn : Pot L S lam (nsrc L S fun x => g x ^ 2) aₙ := ⟨cn, ⟨_, bn⟩, en, n0⟩
  refine ⟨C₁, ρ₁, M₁, max K₀ K₃, μ, a, aₙ, fun K hK σ χ hσ hχ => (hμ K hK σ χ hσ hχ).2, pa, pn, fun ε ε0 => ?_⟩
  have mx : ∀ {c c' : ℝ} (x : E), c * wt lam x ≤ max c c' * wt lam x := fun x => mul_le_mul_of_nonneg_right (le_max_left _ _) (wt_pos _ _).le
  have mx' : ∀ {c c' : ℝ} (x : E), c' * wt lam x ≤ max c c' * wt lam x := fun x => mul_le_mul_of_nonneg_right (le_max_right _ _) (wt_pos _ _).le
  obtain ⟨K₄, -, H4⟩ := noise_end h hD S0 l0 Sg0 X0 sb0 Ls0 hg hμ ca cn (fun x => (ba x).trans (mx x)) (fun x => (bn x).trans (mx' x)) ea en a0 n0 ε0
  refine ⟨K₄, fun K hK σ χ hσ hχ f mf hf => ?_⟩
  have r := H4 K hK σ χ hσ hχ f mf hf
  rwa [an_pair h l0 pa pn _ _ mf hf] at r

/-- The refreshed chain with `K` DKD steps of size `S/K` and the scores `s(x) + σ ζ`, with an independent standard Gaussian vector `ζ` in each step. -/
noncomputable def Nc (L : E → ℝ) (S : ℝ) (K : ℕ) (σ : ℝ) : Kernel E E :=
  ker ((unif E).prod (noise E K)) (endp (fun ζ x => nn⁻¹ • (scr L x + σ • ζ)) (DKD (S / K)) K)

theorem Nk_one (L : E → ℝ) (S : ℝ) (K : ℕ) (σ : ℝ) : Nk L (fun _ => 1) S K σ 0 K = Nc L S K σ := by
  rw [Nk, Fk, Nc]
  congr 2
  funext ζ x
  rw [gn, zero_mul, add_zero, one_mul, mul_one]

theorem lev_one : Lev (fun _ : E => (1 : ℝ)) 1 0 := ⟨measurable_const, fun _ => by simp, fun _ _ => by simp⟩

/-- **A constant noise level tempers the target** (`thm:gauss`, `res:tempering`(i)), for every target of the class whose chains are uniformly ergodic. -/
theorem const_noise (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) {G : (E → ℝ) → Prop}
    (U : UErgN L S lam G) (hG : ∀ σ : ℝ, |σ| ≤ Sg → G fun _ => σ) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Nc L S K σ) (wt lam) C ρ M' (μ K σ)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 * covL L f| ≤ ε * (S / K) ^ 2 := by
  have hG' : ∀ σ : ℝ, |σ| ≤ Sg → G fun x => σ * (fun _ : E => (1 : ℝ)) x := fun σ hσ => by simpa only [mul_one] using hG σ hσ
  obtain ⟨⟨q₀, K₁, C', ρ', N', D, Er⟩, -⟩ := id U
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, h2⟩ := noisy_bias h hD S0 l0 Sg0 le_rfl zero_le_one le_rfl lev_one U hG' (X := 0)
  have pn' : Pot L S lam (nsrc L S fun _ => 1) aₙ := by simpa only [one_pow] using pn
  have e : aₙ = fun x => L x - ∫ y, L y ∂pos L := pn'.unique h D Er (pot_L h l0 S)
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ 0, a, fun K hK σ hσ => ?_, pa, fun ε ε0 => ?_⟩
  · have := h1 K hK σ 0 hσ (by simp)
    rwa [Nk_one] at this
  · obtain ⟨K₁, H⟩ := h2 ε ε0
    refine ⟨K₁, fun K hK σ hσ f mf hf => ?_⟩
    have r := H K hK σ 0 hσ (by simp) f mf hf
    rw [e, (covL_eq h l0 mf (A := 1) fun x => by rw [one_mul]; exact hf x).2] at r
    refine le_trans (le_of_eq ?_) r
    congr 1; ring

/-- Radial targets in dimension `D ≥ 3` satisfy `UErgN` for every length `S > 0` and every class of bounded Lipschitz radial noise levels. -/
theorem uerg_radial (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (l0 : 0 < lam) : UErgN L S lam fun sg => Lev sg sb Ls ∧ ∀ (g : E ≃ₗᵢ[ℝ] E) x, sg (g x) = sg x := by
  refine ⟨erg_flow hrot h hD S0 l0, ?_⟩
  obtain ⟨q, K₁, C, ρ, M', K₀, H⟩ := erg_radial hrot h hD pos_DKD rfl DKD_sums.1 DKD_sums.2 S0 sb0 Ls0 l0
  refine ⟨q, K₁, C, ρ, M', K₀, fun K hK sg hG a a1 a2 => ?_⟩
  obtain ⟨d, μ, e, -⟩ := H K hK sg hG.1 hG.2 a a1 a2
  exact ⟨d, μ, e⟩

/-- **`thm:gauss` for radial targets of the class**, every `S > 0`. -/
theorem radial_noise (hrot : ∀ (g : E ≃ₗᵢ[ℝ] E) x, L (g x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam)
    (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Nc L S K σ) (wt lam) C ρ M' (μ K σ)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 * covL L f| ≤ ε * (S / K) ^ 2 :=
  const_noise h (by omega) S0 l0 Sg0 (uerg_radial hrot h hD S0 Sg0 le_rfl l0) fun σ hσ =>
    ⟨⟨measurable_const, fun _ => hσ, fun _ _ => by simp⟩, fun _ _ => rfl⟩

/-- **`thm:gauss`**: the standard Gaussian, every `S > 0`. -/
theorem gauss_noise (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Nc (L0 : E → ℝ) S K σ) (wt lam) C ρ M' (μ K σ)) ∧ Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂stdGaussian E - (S / K) ^ 2 * ∫ x, a x * f x ∂stdGaussian E - nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 * covL L0 f| ≤
          ε * (S / K) ^ 2 := by
  have := radial_noise rot_L0 tame_L0 hD S0 l0 Sg0
  rwa [pos_L0] at this

end RTS.BiasNoise
