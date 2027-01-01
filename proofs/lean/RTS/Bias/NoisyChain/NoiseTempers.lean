import RTS.Bias.NoisyChain.NoisyChainBias

/-!
# The leading bias with weak score noise (paper: `thm:gauss`, `res:tempering`(i), `res:state-noise`, `prop:detemper`)

* `UErgN`: uniform geometric ergodicity of the chain with exact trajectories and of the discrete chains. This is the form in which the drift condition and
  the Doeblin condition enter.
* `noisy_bias`: the expansion of the stationary law for a noise level that depends on the position and a score factor `1 + χ h²`.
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

theorem lev_one : Lev (fun _ : E => (1 : ℝ)) 1 0 := ⟨measurable_const, fun _ => by simp, fun _ _ => by simp⟩

end RTS.BiasNoise
