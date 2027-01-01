import RTS.Bias.NoisyChain.EveryStepRecords

/-!
# Weak score noise tempers the target at every record (paper: `thm:gauss`, `res:tempering`(i), `prop:detemper`, `res:poisson`)

`Nr L S K σ r k` is the kernel of `k` DKD steps of size `h = S/K` with the scores `r (s(x) + σ ζ)` and a uniform initial direction, and `Nr L S K σ r K` is the
refreshed chain.

* `const_step`: for `r = 1 + χ h²` the stationary chain satisfies, uniformly in `k ≤ K`, `|σ| ≤ σ̄`, `|χ| ≤ X`, `|f| ≤ e^{λ|x|}`,
  `E f(x_k) = π f + h² ⟨a_T, f⟩ + (c σ²/12 - χ) h² Cov(f, L) + o(h²)` with `T = k h` and `a_T = P_T a + E_u[φ(z_T) - φ(z_0)]`.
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

/-- `k` DKD steps of size `S/K` with the scores `r (s(x) + σ ζ)`, an independent standard Gaussian vector `ζ` in each step, and a uniform initial direction. -/
noncomputable def Nr (L : E → ℝ) (S : ℝ) (K : ℕ) (σ r : ℝ) (k : ℕ) : Kernel E E :=
  ker ((unif E).prod (noise E k)) (endp (fun ζ x => nn⁻¹ • (r • (scr L x + σ • ζ))) (DKD (S / K)) k)

theorem Nk_Nr (L : E → ℝ) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) : Nk L (fun _ => 1) S K σ χ k = Nr L S K σ (1 + χ * (S / K) ^ 2) k := by
  rw [Nk, Fk, Nr]
  congr 2
  funext ζ x
  rw [gn, mul_one, smul_smul, mul_comm]

/-- The density correction of the record at the time `T`: `P_T a + E_u[φ(z_T) - φ(z_0)]`. -/
noncomputable def rcd (L a : E → ℝ) (T : ℝ) (x : E) : ℝ := ∫ y, a y ∂Pk L T x + src L (DKD 1) T x

variable {L : E → ℝ} {g ψ : E → ℝ} {G : E → E} {m b M Γ γ sb Ls S Sg X lam : ℝ}

variable [Nontrivial E]

/-- At the end of the trajectory the correction is `a`. -/
theorem rcd_end {a : E → ℝ} (pa : Pot L S lam (src L (DKD 1) S) a) : rcd L a S = a := funext fun x => by
  rw [rcd, ← pa.eq x]; ring

theorem mul_int (h : Tame L m b M Γ γ) {φ f : E → ℝ} (cφ : Continuous φ) {A : ℝ} (hφ : ∀ x, |φ x| ≤ A * wt lam x) (mf : Measurable f)
    (hf : ∀ x, |f x| ≤ wt lam x) : Integrable (fun x => φ x * f x) (pos L) := by
  have A0' : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hφ 0)) (wt_pos _ _)
  refine ((h.expint (lam + lam)).const_mul A).mono' (cφ.measurable.mul mf).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, exp_add]
  calc |φ x| * |f x| ≤ (A * wt lam x) * wt lam x := mul_le_mul (hφ x) (hf x) (abs_nonneg _) (mul_nonneg A0' (wt_pos _ _).le)
    _ = _ := by unfold wt; ring

theorem rcd_int (h : Tame L m b M Γ γ) (l0 : 0 < lam) {q a : E → ℝ} (pa : Pot L S lam q a) {T : ℝ} (T0 : 0 ≤ T) {f : E → ℝ} (mf : Measurable f)
    (hf : ∀ x, |f x| ≤ wt lam x) : Integrable (fun x => rcd L a T x * f x) (pos L) := by
  obtain ⟨A, hA⟩ := pa.bd
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA 0)) (wt_pos _ _)
  obtain ⟨B, -, hB⟩ := src_growth h (DKD 1) T0 l0
  refine mul_int h (A := A * exp (lam * T) + B) ((feller h T pa.cont).add (src_cont h (DKD 1) T)) (fun x => ?_) mf hf
  refine (abs_add_le _ _).trans ?_
  rw [add_mul, mul_assoc]
  exact add_le_add (Pk_bd h T0 le_rfl l0.le pa.cont.measurable A0 hA x) (hB x)

/-- The mean of the centred energy over the trajectory up to `T`, with its source, is the centred energy. -/
theorem noise_rcd (h : Tame L m b M Γ γ) {a aₙ : E → ℝ} (ca : Continuous a) (e : aₙ = fun x => L x - ∫ y, L y ∂pos L) (T θ χ : ℝ) (x : E) :
    ∫ y, an L a aₙ θ χ y ∂Pk L T x + qn L T (fun _ => 1) θ χ x = rcd L a T x + (θ - χ) * (L x - ∫ y, L y ∂pos L) := by
  have cL := h.smooth.continuous
  have cL' : Continuous fun x => L x - ∫ y, L y ∂pos L := cL.sub continuous_const
  have e1 : ∫ y, an L a aₙ θ χ y ∂Pk L T x = _ := P_lin h T ca (by rw [e]; exact cL') cL' θ χ x
  have i : Integrable (fun u : Dir E => L (fl L T (x, u)).1) (unif E) :=
    int_cont (f := fun z => L (fl L T z).1) (cL.comp (continuous_fst.comp (cont_fl h T))) x
  have e2 : ∫ y, (L y - ∫ y, L y ∂pos L) ∂Pk L T x = ∫ y, L y ∂Pk L T x - ∫ y, L y ∂pos L := by
    rw [int_Pk h T cL'.measurable, int_Pk h T cL.measurable, integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [e1, e, e2, qn]
  simp only [one_pow]
  rw [nsrc_one h T x, rcd]; ring

/-- **Weak noise tempers the target at every record** (`res:tempering`(i), `prop:detemper`(ii) in the form `o(h²)`), for every target of the class whose chains
are uniformly ergodic. The scores are `(1 + χ h²) (s(x) + σ ζ)`. -/
theorem const_step (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) {Q : (E → ℝ) → Prop}
    (U : UErgN L S lam Q) (hQ : ∀ σ : ℝ, |σ| ≤ Sg → Q fun _ => σ) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Nr L S K σ (1 + χ * (S / K) ^ 2) K) (wt lam) C ρ M' (μ K σ χ)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nr L S K σ (1 + χ * (S / K) ^ 2) k x ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L -
          (nn⁻¹ / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * covL L f| ≤ ε * (S / K) ^ 2 := by
  have hQ' : ∀ σ : ℝ, |σ| ≤ Sg → Q fun x => σ * (fun _ : E => (1 : ℝ)) x := fun σ hσ => by simpa only [mul_one] using hQ σ hσ
  obtain ⟨⟨q₀, K₁, C', ρ', N', D, Er⟩, -⟩ := id U
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, h2⟩ := noisy_bias h hD S0 l0 Sg0 X0 zero_le_one le_rfl lev_one U hQ'
  have pn' : Pot L S lam (nsrc L S fun _ => 1) aₙ := by simpa only [one_pow] using pn
  have e : aₙ = fun x => L x - ∫ y, L y ∂pos L := pn'.unique h D Er (pot_L h l0 S)
  refine ⟨C, ρ, M', K₀, μ, a, fun K hK σ χ hσ hχ => ?_, pa, fun ε ε0 => ?_⟩
  · have := h1 K hK σ χ hσ hχ
    rwa [Nk_Nr] at this
  · obtain ⟨K₁, H⟩ := step_bias h hD S0 l0 Sg0 X0 zero_le_one le_rfl lev_one pa pn h2 ε0
    refine ⟨K₁, fun K hK σ χ hσ hχ k hk f mf hf => ?_⟩
    have r := H K hK σ χ hσ hχ k hk f mf hf
    have hf1 : ∀ x, |f x| ≤ 1 * wt lam x := fun x => by rw [one_mul]; exact hf x
    obtain ⟨j1, j2⟩ := covL_eq h l0 mf hf1
    have T0 : 0 ≤ (k : ℝ) * (S / K) := by positivity
    have j3 := rcd_int h l0 pa T0 mf hf
    simp only [Nk_Nr, noise_rcd h pa.cont e] at r
    have e3 : ∫ x, (rcd L a (k * (S / K)) x + (nn⁻¹ / 12 * σ ^ 2 - χ) * (L x - ∫ y, L y ∂pos L)) * f x ∂pos L =
        ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L + (nn⁻¹ / 12 * σ ^ 2 - χ) * covL L f := by
      rw [← j2, ← integral_const_mul, ← integral_add j3 (j1.const_mul _)]
      exact integral_congr_ae (.of_forall fun x => by simp only []; ring)
    rw [e3] at r
    refine le_trans (le_of_eq ?_) r
    congr 1; ring

end RTS.BiasNoise
