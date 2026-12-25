import RTS.Bias.NoisyChain.EveryStepRecords

/-!
# Weak score noise tempers the target at every record (paper: `thm:gauss`, `res:tempering`(i), `prop:detemper`, `res:poisson`, `res:state-noise`(ii))

`Nr L S K σ r k` is the kernel of `k` DKD steps of size `h = S/K` with the scores `r (s(x) + σ ζ)` and a uniform initial direction, and `Nr L S K σ r K` is the
refreshed chain.

* `const_step`: for `r = 1 + χ h²` the stationary chain satisfies, uniformly in `k ≤ K`, `|σ| ≤ σ̄`, `|χ| ≤ X`, `|f| ≤ e^{λ|x|}`,
  `E f(x_k) = π f + h² ⟨a_T, f⟩ + (c σ²/12 - χ) h² Cov(f, L) + o(h²)` with `T = k h` and `a_T = P_T a + E_u[φ(z_T) - φ(z_0)]`.
* `radial_step`, `gauss_step`: radial targets of the class in dimension `D ≥ 3` and the Gaussian, every `S > 0`.
* `detemper_step`: the factor `r = 1 + c σ² h²/12` removes the noise term.
* `state_step`: the noise level `g(x)`, where `g² ∇L = ∇ψ + w`.
* `radial_state_step`: radial targets with a radial noise level.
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

/-- `k` DKD steps of size `S/K` with the scores `s(x) + g(x) ζ`. -/
noncomputable def Nsk (L g : E → ℝ) (S : ℝ) (K k : ℕ) : Kernel E E :=
  ker ((unif E).prod (noise E k)) (endp (fun ζ x => nn⁻¹ • (scr L x + g x • ζ)) (DKD (S / K)) k)

theorem Nk_Nr (L : E → ℝ) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) : Nk L (fun _ => 1) S K σ χ k = Nr L S K σ (1 + χ * (S / K) ^ 2) k := by
  rw [Nk, Fk, Nr]
  congr 2
  funext ζ x
  rw [gn, mul_one, smul_smul, mul_comm]

theorem Nk_Nsk (L g : E → ℝ) (S : ℝ) (K k : ℕ) : Nk L g S K 1 0 k = Nsk L g S K k := by
  rw [Nk, Fk, Nsk]
  congr 2
  funext ζ x
  rw [gn, zero_mul, add_zero, one_mul, one_mul]

/-- The density correction of the record at the time `T`: `P_T a + E_u[φ(z_T) - φ(z_0)]`. -/
noncomputable def rcd (L a : E → ℝ) (T : ℝ) (x : E) : ℝ := ∫ y, a y ∂Pk L T x + src L (DKD 1) T x

/-- The density correction at the time `T` that belongs to a vector field `w`: `P_T a_w - E_u ∫₀^T w·u`. -/
noncomputable def rcw (L : E → ℝ) (w : E → E) (a : E → ℝ) (T : ℝ) (x : E) : ℝ := ∫ y, a y ∂Pk L T x + wsrc L T w x

variable {L : E → ℝ} {g ψ : E → ℝ} {G : E → E} {m b M Γ γ sb Ls S Sg X lam : ℝ}

variable [Nontrivial E]

/-- At the end of the trajectory the correction is `a`. -/
theorem rcd_end {a : E → ℝ} (pa : Pot L S lam (src L (DKD 1) S) a) : rcd L a S = a := funext fun x => by
  rw [rcd, ← pa.eq x]; ring

theorem rcw_end {w : E → E} {a : E → ℝ} (pa : Pot L S lam (wsrc L S w) a) : rcw L w a S = a := funext fun x => by
  rw [rcw, ← pa.eq x]; ring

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

/-- **The factor `1 + c σ² h²/12` removes the leading noise term at every record** (`prop:detemper`(ii) in the form `o(h²)`). -/
theorem detemper_step (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) {Q : (E → ℝ) → Prop}
    (U : UErgN L S lam Q) (hQ : ∀ σ : ℝ, |σ| ≤ Sg → Q fun _ => σ) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Nr L S K σ (1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12) K) (wt lam) C ρ M' (μ K σ)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nr L S K σ (1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12) k x ∂μ K σ - ∫ y, f y ∂pos L -
          (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, h2⟩ := const_step h hD S0 l0 Sg0 (X := nn⁻¹ / 12 * Sg ^ 2) (by positivity) U hQ
  have e : ∀ (K : ℕ) (σ : ℝ), 1 + nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 = 1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12 := fun K σ => by ring
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ (nn⁻¹ / 12 * σ ^ 2), a, fun K hK σ hσ => ?_, pa, fun ε ε0 => ?_⟩
  · have := h1 K hK σ _ hσ (theta_bd hσ)
    rwa [e] at this
  · obtain ⟨K₁, H⟩ := h2 ε ε0
    refine ⟨K₁, fun K hK σ hσ k hk f mf hf => ?_⟩
    have r := H K hK σ _ hσ (theta_bd hσ) k hk f mf hf
    rwa [e, sub_self, zero_mul, zero_mul, sub_zero] at r

theorem rad_const (Sg : ℝ) : ∀ σ : ℝ, |σ| ≤ Sg → (fun sg : E → ℝ => Lev sg Sg 0 ∧ ∀ (j : E ≃ₗᵢ[ℝ] E) x, sg (j x) = sg x) fun _ => σ := fun _ hσ =>
  ⟨⟨measurable_const, fun _ => hσ, fun _ _ => by simp⟩, fun _ _ => rfl⟩

/-- **`thm:gauss` and `res:tempering`(i) for radial targets**: dimension `D ≥ 3`, every `S > 0`, every record `k ≤ K`. -/
theorem radial_step (hrot : ∀ (j : E ≃ₗᵢ[ℝ] E) x, L (j x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam)
    (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Nr L S K σ (1 + χ * (S / K) ^ 2) K) (wt lam) C ρ M' (μ K σ χ)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nr L S K σ (1 + χ * (S / K) ^ 2) k x ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L -
          (nn⁻¹ / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * covL L f| ≤ ε * (S / K) ^ 2 :=
  const_step h (by omega) S0 l0 Sg0 X0 (uerg_radial hrot h hD S0 Sg0 le_rfl l0) (rad_const Sg)

/-- **`thm:gauss`, `prop:detemper`(ii) in the form `o(h²)`**: the standard Gaussian, every `S > 0`, every record. -/
theorem gauss_step (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Nr (L0 : E → ℝ) S K σ (1 + χ * (S / K) ^ 2) K) (wt lam) C ρ M' (μ K σ χ)) ∧
      Pot (L0 : E → ℝ) S lam (src L0 (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nr (L0 : E → ℝ) S K σ (1 + χ * (S / K) ^ 2) k x ∂μ K σ χ - ∫ y, f y ∂stdGaussian E -
          (S / K) ^ 2 * ∫ x, rcd L0 a (k * (S / K)) x * f x ∂stdGaussian E - (nn⁻¹ / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * covL L0 f| ≤ ε * (S / K) ^ 2 := by
  have := radial_step rot_L0 tame_L0 hD S0 l0 Sg0 X0
  rwa [pos_L0] at this

/-- The record at the time `T` for `g² ∇L = ∇ψ + w`. -/
theorem state_rcd (h : Tame L m b M Γ γ) {a aₙ : E → ℝ} (ca : Continuous a) (cn : Continuous aₙ) (cg : Continuous g) (hψ : ∀ x, HasGradientAt ψ (G x) x)
    (cG : Continuous G) (T θ : ℝ) (x : E) : ∫ y, an L a aₙ θ 0 y ∂Pk L T x + qn L T g θ 0 x =
      rcd L a T x + θ * ((ψ x - ∫ y, ψ y ∂pos L) + rcw L (rest L g G) (fun x => aₙ x - (ψ x - ∫ y, ψ y ∂pos L)) T x) := by
  have cL' : Continuous fun x => L x - ∫ y, L y ∂pos L := h.smooth.continuous.sub continuous_const
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).differentiableAt.continuousAt
  have c1 : Continuous fun x => aₙ x - (ψ x - ∫ y, ψ y ∂pos L) := cn.sub (cψ.sub continuous_const)
  have e1 : ∫ y, an L a aₙ θ 0 y ∂Pk L T x = _ := P_lin h T ca cn cL' θ 0 x
  have i1 : Integrable (fun u : Dir E => aₙ (fl L T (x, u)).1) (unif E) := int_cont (f := fun z => aₙ (fl L T z).1) (cn.comp (continuous_fst.comp (cont_fl h T))) x
  have i2 : Integrable (fun u : Dir E => ψ (fl L T (x, u)).1) (unif E) := int_cont (f := fun z => ψ (fl L T z).1) (cψ.comp (continuous_fst.comp (cont_fl h T))) x
  have i3 : Integrable (fun u : Dir E => ψ (fl L T (x, u)).1 - ∫ y, ψ y ∂pos L) (unif E) := i2.sub (integrable_const _)
  have e2 : ∫ y, (aₙ y - (ψ y - ∫ y, ψ y ∂pos L)) ∂Pk L T x = ∫ y, aₙ y ∂Pk L T x - (∫ y, ψ y ∂Pk L T x - ∫ y, ψ y ∂pos L) := by
    rw [int_Pk h T c1.measurable, int_Pk h T cn.measurable, int_Pk h T cψ.measurable, integral_sub i1 i3, integral_sub i2 (integrable_const _), integral_const,
      probReal_univ, one_smul]
  rw [e1, qn, nsrc_split h T cg hψ cG x, rcd, rcw, e2]; ring

theorem rcw_int (h : Tame L m b M Γ γ) (l0 : 0 < lam) (cg : Continuous g) (hg : ∀ x, |g x| ≤ sb) (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G) {A : ℝ}
    (bψ : ∀ x, |ψ x| ≤ A * wt lam x) {q a : E → ℝ} (pa : Pot L S lam q a) {T : ℝ} (T0 : 0 ≤ T) {f : E → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) :
    Integrable (fun x => rcw L (rest L g G) a T x * f x) (pos L) := by
  have cg2 : Continuous fun x => g x ^ 2 := cg.pow 2
  have hg2 : ∀ x, |g x ^ 2| ≤ sb ^ 2 := fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hg x) 2
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).differentiableAt.continuousAt
  have cw : Continuous (rest L g G) := (cg2.smul (grad_cont h)).sub cG
  obtain ⟨A₁, hA⟩ := pa.bd
  have A10 : 0 ≤ A₁ := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA 0)) (wt_pos _ _)
  have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (bψ 0)) (wt_pos _ _)
  obtain ⟨B, -, hB⟩ := nsrc_growth h T0 l0 cg2 hg2
  refine mul_int h (A := A₁ * exp (lam * T) + (B + (A + A * exp (lam * T)))) ((feller h T pa.cont).add (wsrc_cont h T cw)) (fun x => ?_) mf hf
  refine (abs_add_le _ _).trans ?_
  rw [add_mul, mul_assoc]
  refine add_le_add (Pk_bd h T0 le_rfl l0.le pa.cont.measurable A10 hA x) ?_
  have e : wsrc L T (rest L g G) x = nsrc L T (fun x => g x ^ 2) x - (ψ x - ∫ y, ψ y ∂Pk L T x) := by rw [nsrc_split h T cg hψ cG x]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [add_mul, add_mul, mul_assoc]
  exact add_le_add (hB x) ((abs_sub _ _).trans (add_le_add (bψ x) (Pk_bd h T0 le_rfl l0.le cψ.measurable A0 bψ x)))

/-- **A noise level that depends on the position, at every record** (`res:state-noise`(ii)). Here `g² ∇L = ∇ψ + w` with `w = rest L g ∇ψ`. -/
theorem state_step (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls)
    {Q : (E → ℝ) → Prop} (U : UErgN L S lam Q) (hQ : ∀ σ : ℝ, |σ| ≤ 1 → Q fun x => σ * g x) (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G)
    {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a aw : E → ℝ,
      (∀ K ≥ K₀, Erg (Nsk L g S K K) (wt lam) C ρ M' (μ K)) ∧
      Pot L S lam (src L (DKD 1) S) a ∧ Pot L S lam (wsrc L S (rest L g G)) aw ∧
      (∃ C' : ℝ, ∀ B : ℝ, 0 < B → (∀ x, |wsrc L S (rest L g G) x| ≤ B * wt lam x) → ∀ x, |aw x| ≤ B * C' * wt lam x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nsk L g S K k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L -
          nn⁻¹ / 12 * (S / K) ^ 2 * (cv L f ψ + ∫ x, rcw L (rest L g G) aw (k * (S / K)) x * f x ∂pos L)| ≤ ε * (S / K) ^ 2 := by
  haveI := h.prob
  obtain ⟨⟨q₀, K₁, C', ρ', N', D, Er⟩, -⟩ := id U
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, h2⟩ := noisy_bias h hD S0 l0 zero_le_one le_rfl sb0 Ls0 hg U hQ (X := 0)
  have cg := lev_cont hg Ls0
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).differentiableAt.continuousAt
  have pw' := pn.split h cg hψ cG l0 bψ
  have cw : Continuous (rest L g G) := ((cg.pow 2).smul (grad_cont h)).sub cG
  refine ⟨C, ρ, M', K₀, fun K => μ K 1 0, a, _, fun K hK => ?_, pa, pw', ⟨C' / (1 - ρ'), fun B B0 hB x => ?_⟩, fun ε ε0 => ?_⟩
  · have := h1 K hK 1 0 (by simp) (by simp)
    rwa [Nk_Nsk] at this
  · exact pw'.bound h D Er (wsrc_cont h S cw) B0 hB x
  · obtain ⟨K₁, H⟩ := step_bias h hD S0 l0 zero_le_one le_rfl sb0 Ls0 hg pa pn h2 ε0
    refine ⟨K₁, fun K hK k hk f mf hf => ?_⟩
    have r := H K hK 1 0 (by simp) (by simp) k hk f mf hf
    obtain ⟨j1, j2⟩ := cv_eq h cψ.measurable bψ mf hf
    have T0 : 0 ≤ (k : ℝ) * (S / K) := by positivity
    have j3 := rcd_int h l0 pa T0 mf hf
    have j4 := rcw_int h l0 cg hg.bd hψ cG bψ pw' T0 mf hf
    simp only [Nk_Nsk, state_rcd h pa.cont pn.cont cg hψ cG] at r
    have e3 : ∫ x, (rcd L a (k * (S / K)) x + nn⁻¹ / 12 * 1 ^ 2 * ((ψ x - ∫ y, ψ y ∂pos L) +
        rcw L (rest L g G) (fun x => aₙ x - (ψ x - ∫ y, ψ y ∂pos L)) (k * (S / K)) x)) * f x ∂pos L =
        ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L + nn⁻¹ / 12 * (cv L f ψ +
          ∫ x, rcw L (rest L g G) (fun x => aₙ x - (ψ x - ∫ y, ψ y ∂pos L)) (k * (S / K)) x * f x ∂pos L) := by
      have j5 : Integrable (fun x => (ψ x - ∫ y, ψ y ∂pos L) * f x +
        rcw L (rest L g G) (fun x => aₙ x - (ψ x - ∫ y, ψ y ∂pos L)) (k * (S / K)) x * f x) (pos L) := j1.add j4
      rw [← j2, ← integral_add j1 j4, ← integral_const_mul, ← integral_add j3 (j5.const_mul _)]
      exact integral_congr_ae (.of_forall fun x => by simp only []; ring)
    rw [e3] at r
    refine le_trans (le_of_eq ?_) r
    congr 1; ring

/-- If `g² ∇L = ∇ψ`, the noise adds `(c h²/12) Cov(f, ψ)` to every record. -/
theorem grad_step (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls)
    {Q : (E → ℝ) → Prop} (U : UErgN L S lam Q) (hQ : ∀ σ : ℝ, |σ| ≤ 1 → Q fun x => σ * g x) (hψ : ∀ x, HasGradientAt ψ (g x ^ 2 • gradient L x) x)
    {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Nsk L g S K K) (wt lam) C ρ M' (μ K)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nsk L g S K k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L -
          nn⁻¹ / 12 * (S / K) ^ 2 * cv L f ψ| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, aw, h1, pa, pw', ⟨C', hC⟩, h2⟩ :=
    state_step h hD S0 l0 sb0 Ls0 hg U hQ hψ (((lev_cont hg Ls0).pow 2).smul (grad_cont h)) bψ
  have w0 : rest L g (fun x => g x ^ 2 • gradient L x) = fun _ => 0 := funext fun x => sub_self _
  have s0 : ∀ T x, wsrc L T (rest L g fun x => g x ^ 2 • gradient L x) x = 0 := fun T x => by
    rw [w0, wsrc]; simp only [inner_zero_left, along, intervalIntegral.integral_zero, MeasureTheory.integral_zero, neg_zero]
  have a0 : ∀ x, aw x = 0 := fun x => by
    have w1 := wt_pos lam x
    refine abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun δ δ0 => ?_) (abs_nonneg _))
    have p0 : 0 < |C'| * wt lam x + 1 := by positivity
    have r := hC (δ / (|C'| * wt lam x + 1)) (by positivity) (fun y => by rw [s0, abs_zero]; exact (mul_pos (by positivity) (wt_pos _ _)).le) x
    refine r.trans ?_
    rw [zero_add, mul_assoc, div_mul_eq_mul_div, div_le_iff₀ p0]
    have : C' * wt lam x ≤ |C'| * wt lam x := mul_le_mul_of_nonneg_right (le_abs_self _) w1.le
    nlinarith
  refine ⟨C, ρ, M', K₀, μ, a, h1, pa, fun ε ε0 => ?_⟩
  obtain ⟨K₁, H⟩ := h2 ε ε0
  refine ⟨K₁, fun K hK k hk f mf hf => ?_⟩
  have r := H K hK k hk f mf hf
  simpa only [rcw, a0, s0, MeasureTheory.integral_zero, add_zero, zero_mul] using r

/-- **Radial targets with a radial noise level** (`res:state-noise`(ii)): dimension `D ≥ 3`, every `S > 0`, every record. The noise adds `(c h²/12) Cov(f, ψ)`
with `ψ(x) = ∫₀^{|x|} g(r e)² ∂_e L(r e) dr`. -/
theorem radial_state_step (hrot : ∀ (j : E ≃ₗᵢ[ℝ] E) x, L (j x) = L x) (h : Tame L m b M Γ γ) (hD : 3 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam)
    (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls) (hgr : ∀ (j : E ≃ₗᵢ[ℝ] E) x, g (j x) = g x) {e : E} (he : ‖e‖ = 1) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, Erg (Nsk L g S K K) (wt lam) C ρ M' (μ K)) ∧ Pot L S lam (src L (DKD 1) S) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ k ≤ K, ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ x, ∫ y, f y ∂Nsk L g S K k x ∂μ K - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, rcd L a (k * (S / K)) x * f x ∂pos L -
          nn⁻¹ / 12 * (S / K) ^ 2 * cv L f (rpot L g e)| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨A, hA⟩ := rpot_growth h l0 hg.bd he
  have hQ : ∀ σ : ℝ, |σ| ≤ 1 → (fun sg : E → ℝ => Lev sg sb Ls ∧ ∀ (j : E ≃ₗᵢ[ℝ] E) x, sg (j x) = sg x) fun x => σ * g x := fun σ hσ => by
    refine ⟨?_, fun j x => by simp only [hgr]⟩
    have := lev_smul hg hσ sb0 Ls0
    simpa only [one_mul] using this
  exact grad_step h (by omega) S0 l0 sb0 Ls0 hg (uerg_radial hrot h hD S0 sb0 Ls0 l0) hQ (rpot_grad hrot h hgr (lev_cont hg Ls0) he) hA

/-- The last record has the stationary law of the chain, so the case `k = K` of the theorems above is the statement for the end points (with `rcd_end`). -/
theorem last_record {T : Kernel E E} [IsMarkovKernel T] {C ρ M' : ℝ} {μ : Measure E} (e : Erg T (wt lam) C ρ M' μ) {f : E → ℝ} (mf : Measurable f)
    (hf : ∀ x, |f x| ≤ wt lam x) : ∫ x, ∫ y, f y ∂T x ∂μ = ∫ y, f y ∂μ := by
  haveI := e.prob
  have i : Integrable f μ := e.int.mono' mf.aestronglyMeasurable (.of_forall hf)
  have k := (StepBias.comp_int (k := T) (μ := μ) (f := f) (by rw [e.stat]; exact i)).2
  rw [e.stat] at k; exact k.symm

end RTS.BiasNoise
