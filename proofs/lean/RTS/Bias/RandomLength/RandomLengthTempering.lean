import RTS.Bias.RandomLength.RandomLengthBias
import RTS.Bias.NoisyChain.StateDependentNoise
import RTS.Bias.ShortTrajectories.MixturesLogisticRegular
import RTS.Basics.LinearChains.WienerIntegral

/-!
# Random trajectory lengths: tempering, noise levels that depend on the position, the uniform law (paper: `prop:random-length`)

* `state_vary`: the noise level `θ g(x)` with a bounded Lipschitz function `g`, uniformly in `|θ| ≤ Θ`. If `g² ∇L = ∇ψ + w`, the solution for the noise is
  `ψ - π ψ + a_w`, where `a_w` solves the equation for the mean source of `w`.
* `const_vary`: a constant noise level `σ` and the factor `1 + χ h²` of the scores add `(c σ²/12 - χ) h² Cov(f, L)`. So the noise tempers every regular target at every
  `S > 0` (`temper_vary`), and the factor `1 + c σ² h²/12` removes this term (`detemper_vary`).
* `len_uni`: the uniform law on `{1, …, K}` belongs to the class `Len`, and its limit is the uniform law on `[0, S]`. `uniform_state` and `uniform_temper` are the statements
  for this law, with the means `S⁻¹ ∫₀^S` in place of the integrals with respect to `ν`.
* `logistic_uniform`: a logistic posterior with a Gaussian prior, every `S > 0`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.VaryTemper

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasOne BiasSource BiasPath BiasRun BiasDrift
  BiasErgodic BiasGauss BiasPot BiasExp VaryMix VaryErg VaryAvg VaryBias

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

local notation "nn" => (cod E : ℝ)

variable {L g ψ : E → ℝ} {G : E → E} {m b M Γ γ sb Ls S Sg X lam : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

/-! ### The equation for a noise level that depends on the position -/

/-- The mean over the length of the source of a vector field. -/
noncomputable def wsv (L : E → ℝ) (ν : Measure ℝ) (w : E → E) (x : E) : ℝ := ∫ T, BiasNoise.wsrc L T w x ∂ν

theorem wsrc_jc (h : Tame L m b M Γ γ) {w : E → E} (cw : Continuous w) : Continuous fun q : E × ℝ => BiasNoise.wsrc L q.2 w q.1 := by
  refine (mean_jc (f := fun q => along L q.1.2 (fun z => ⟪w z.1, (z.2 : E)⟫) (q.1.1, q.2)) ?_).neg
  have c : Continuous (Function.uncurry fun (q : (E × ℝ) × Dir E) (r : ℝ) => (fun z : Phase E => ⟪w z.1, (z.2 : E)⟫) (fl L r (q.1.1, q.2))) :=
    (BiasNoise.inner_cont h cw).comp ((continuous_flow (fld_lip h)).comp (f := fun q : ((E × ℝ) × Dir E) × ℝ => (q.2, ((q.1.1.1, q.1.2) : Phase E))) (by fun_prop))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous c (continuous_snd.comp continuous_fst)

theorem wsv_cont (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {w : E → E} (cw : Continuous w) : Continuous (wsv L ν w) :=
  avg_cont supp (wsrc_jc h cw)

theorem rest_cont (h : Tame L m b M Γ γ) (cg : Continuous g) (cG : Continuous G) : Continuous (BiasNoise.rest L g G) :=
  ((cg.pow 2).smul (BiasNoise.grad_cont h)).sub cG

/-- The mean source of the noise for `g² ∇L = ∇ψ + w`. -/
theorem nsv_split (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) (cg : Continuous g) (hψ : ∀ x, HasGradientAt ψ (G x) x)
    (cG : Continuous G) (x : E) :
    nsv L ν (fun x => g x ^ 2) x = ψ x - ∫ y, ψ y ∂Pv L ν x + wsv L ν (BiasNoise.rest L g G) x := by
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).differentiableAt.continuousAt
  have i1 : Integrable (fun T => ∫ y, ψ y ∂Pk L T x) ν := avg_int supp (sec_cont (Pk_jc h cψ) x)
  have i2 : Integrable (fun T => BiasNoise.wsrc L T (BiasNoise.rest L g G) x) ν := avg_int supp (sec_cont (wsrc_jc h (rest_cont h cg cG)) x)
  have i3 : Integrable (fun T => ψ x - ∫ y, ψ y ∂Pk L T x) ν := (integrable_const _).sub i1
  rw [nsv]
  simp only [BiasNoise.nsrc_split h _ cg hψ cG x]
  rw [integral_add i3 i2, integral_sub (integrable_const _) i1, integral_const, probReal_univ, one_smul, ← int_Pv h supp cψ]
  rfl

/-- The solution of the equation is bounded by `C/(1-ρ)` times the bound of the source. -/
theorem pot_bound (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {q₀ K₁ C ρ M' : ℝ}
    (D : Drift (Pv L ν) (wt lam) q₀ K₁) (Er : Erg (Pv L ν) (wt lam) C ρ M' (pos L)) {q a : E → ℝ} (ha : Potv L ν lam q a) (cq : Continuous q) {A : ℝ}
    (A0 : 0 < A) (hq : ∀ x, |q x| ≤ A * wt lam x) (x : E) : |a x| ≤ A * (C / (1 - ρ)) * wt lam x := by
  haveI := markov_Pv h ν
  haveI := h.prob
  obtain ⟨A₁, hA₁⟩ := ha.bd
  have ia := BiasNoise.pos_int h ha.cont.measurable hA₁
  have iq : ∫ x, q x ∂pos L = 0 := by
    have ip : Integrable (fun x => ∫ y, a y ∂Pv L ν x) (pos L) := by
      have e : (fun x => ∫ y, a y ∂Pv L ν x) = fun x => a x - q x := funext fun x => by rw [← ha.eq x]; ring
      rw [e]; exact ia.sub (BiasNoise.pos_int h cq.measurable hq)
    have st : ∫ x, ∫ y, a y ∂Pv L ν x ∂pos L = ∫ y, a y ∂pos L := by
      have k := (StepBias.comp_int (k := Pv L ν) (μ := pos L) (f := a) (by rw [Er.stat]; exact ia)).2
      rw [Er.stat] at k; exact k.symm
    simp only [← ha.eq]
    rw [integral_sub ia ip, st, sub_self]
  obtain ⟨a', pa', ba, -⟩ := potv h supp D Er cq A0 hq iq
  rw [ha.unique h D Er pa']
  exact ba x

/-- The solution for the noise splits in the same way as the source. -/
theorem pot_split (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {aₙ : E → ℝ}
    (ha : Potv L ν lam (nsv L ν fun x => g x ^ 2) aₙ) (cg : Continuous g) (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G) (l0 : 0 < lam) {A : ℝ}
    (bψ : ∀ x, |ψ x| ≤ A * wt lam x) : Potv L ν lam (wsv L ν (BiasNoise.rest L g G)) fun x => aₙ x - (ψ x - ∫ y, ψ y ∂pos L) := by
  haveI := h.prob
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).differentiableAt.continuousAt
  obtain ⟨A₁, hA₁⟩ := ha.bd
  have iψ := BiasNoise.pos_int h cψ.measurable bψ
  have ia := BiasNoise.pos_int h ha.cont.measurable hA₁
  refine ⟨ha.cont.sub (cψ.sub continuous_const), ⟨A₁ + (A + |∫ y, ψ y ∂pos L|), fun x => ?_⟩, fun x => ?_, ?_⟩
  · have w1 := one_le_wt l0.le x
    refine (abs_sub _ _).trans ?_
    have k : |ψ x - ∫ y, ψ y ∂pos L| ≤ (A + |∫ y, ψ y ∂pos L|) * wt lam x := by
      refine (abs_sub _ _).trans ?_
      rw [add_mul]
      exact add_le_add (bψ x) (le_mul_of_one_le_right (abs_nonneg _) w1)
    rw [add_mul]
    exact add_le_add (hA₁ x) k
  · have e := Pv_lin h supp ha.cont cψ (continuous_const (y := (1 : ℝ))) (-1) (-∫ y, ψ y ∂pos L) x
    have e1 : ∀ T, ∫ _y, (1 : ℝ) ∂Pk L T x = 1 := fun T => by
      haveI := markov_Pk h T
      rw [integral_const, probReal_univ, one_smul]
    simp only [e1, integral_const, probReal_univ, one_smul] at e
    rw [← int_Pv h supp ha.cont, ← int_Pv h supp cψ] at e
    have e2 : ∀ y, aₙ y - (ψ y - ∫ y, ψ y ∂pos L) = aₙ y + -1 * ψ y - (-∫ y, ψ y ∂pos L) * 1 := fun y => by ring
    simp only [e2]
    rw [e]
    have e3 := ha.eq x
    have e4 := nsv_split h supp cg hψ cG x
    linarith
  · have i3 : Integrable (fun x => ψ x - ∫ y, ψ y ∂pos L) (pos L) := iψ.sub (integrable_const _)
    rw [integral_sub ia i3, ha.mean, integral_sub iψ (integrable_const _), integral_const, probReal_univ, one_smul]; ring

/-- The pairing of the solution with a test function: the covariance with `ψ` and the pairing with the solution for the rest `w`. -/
theorem split_int (h : Tame L m b M Γ γ) (l0 : 0 < lam) {q aₙ : E → ℝ} (hn : Potv L ν lam q aₙ) (mψ : Measurable ψ) {A : ℝ}
    (bψ : ∀ x, |ψ x| ≤ A * wt lam x) {f : E → ℝ} (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) :
    ∫ x, aₙ x * f x ∂pos L = BiasNoise.cv L f ψ + ∫ x, (aₙ x - (ψ x - ∫ y, ψ y ∂pos L)) * f x ∂pos L := by
  haveI := h.prob
  obtain ⟨A₁, hA₁⟩ := hn.bd
  obtain ⟨-, i1⟩ := BiasNoise.cv_eq h hn.cont.measurable hA₁ mf hf
  obtain ⟨j0, j1⟩ := BiasNoise.cv_eq h mψ bψ mf hf
  obtain ⟨i0, -⟩ := BiasNoise.cv_eq h hn.cont.measurable hA₁ mf hf
  simp only [hn.mean, sub_zero] at i0 i1
  have e : ∀ x, (aₙ x - (ψ x - ∫ y, ψ y ∂pos L)) * f x = aₙ x * f x - (ψ x - ∫ y, ψ y ∂pos L) * f x := fun x => by ring
  simp only [e]
  rw [integral_sub i0 j0, j1]; ring

/-! ### The theorems for a general law of the lengths -/

/-- **A noise level that depends on the position, random lengths** (`prop:random-length`(i), (ii)), for every regular target in dimension `D ≥ 2` and every `S > 0`. The noise
level is `θ g(x)`. The constants and the error are uniform in `|θ| ≤ Θ`. If `g² ∇L = ∇ψ + w`, then `aₙ - (ψ - π ψ)` solves the equation for the mean source of `w`,
and it is bounded by a constant times the bound of this source. -/
theorem state_vary (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {Θ : ℝ} (Θ0 : 0 ≤ Θ) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (hg : Lev g sb Ls) (H : Len S p ν) :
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
  obtain ⟨q₀, K₂, C₂, ρ₂, M₂, D, Er⟩ := erg_Pv h hD S0 l0 H
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, h2⟩ := vary_bias h hD S0 l0 Θ0 (X := 0) le_rfl sb0 Ls0 hg H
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
theorem split_vary (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {Θ : ℝ} (Θ0 : 0 ≤ Θ) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (hg : Lev g sb Ls) (H : Len S p ν) (hψ : ∀ x, HasGradientAt ψ (G x) x) (cG : Continuous G) {A : ℝ} (bψ : ∀ x, |ψ x| ≤ A * wt lam x) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a aw : E → ℝ,
      (∀ K ≥ K₀, ∀ θ : ℝ, |θ| ≤ Θ → Erg (Vk L (fun x => θ * g x) 1 (S / K) (p K) K) (wt lam) C ρ M' (μ K θ)) ∧
      Potv L ν lam (srv L ν) a ∧ Potv L ν lam (wsv L ν (BiasNoise.rest L g G)) aw ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ θ : ℝ, |θ| ≤ Θ → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K θ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L -
          nn⁻¹ / 12 * θ ^ 2 * (S / K) ^ 2 * (BiasNoise.cv L f ψ + ∫ x, aw x * f x ∂pos L)| ≤ ε * (S / K) ^ 2 := by
  have cψ : Continuous ψ := continuous_iff_continuousAt.mpr fun x => (hψ x).differentiableAt.continuousAt
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, ⟨C', h3⟩, h2⟩ := state_vary h hD S0 l0 Θ0 sb0 Ls0 hg H
  refine ⟨C, ρ, M', K₀, μ, a, _, h1, pa, (h3 ψ G A hψ cG bψ).1, fun ε ε0 => ?_⟩
  obtain ⟨K₁, H1⟩ := h2 ε ε0
  refine ⟨K₁, fun K hK θ hθ f mf hf => ?_⟩
  rw [← split_int h l0 pn cψ.measurable bψ mf hf]
  exact H1 K hK θ hθ f mf hf

/-- **Constant noise level, random lengths** (`prop:random-length`(iii)). The noise level `σ` and the factor `1 + χ h²` of the scores add `(c σ²/12 - χ) h² Cov(f, L)` to the
stationary mean of `f`, for every regular target in dimension `D ≥ 2` and every `S > 0`. -/
theorem const_vary (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (H : Len S p ν) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Vk L (fun _ => σ) (1 + χ * (S / K) ^ 2) (S / K) (p K) K) (wt lam) C ρ M' (μ K σ χ)) ∧
      Potv L ν lam (srv L ν) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - (nn⁻¹ / 12 * σ ^ 2 - χ) * (S / K) ^ 2 * BiasNoise.covL L f| ≤
          ε * (S / K) ^ 2 := by
  haveI := H.prob
  obtain ⟨q₀, K₂, C₂, ρ₂, M₂, D, Er⟩ := erg_Pv h hD S0 l0 H
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, h2⟩ := vary_bias h hD S0 l0 Sg0 X0 zero_le_one le_rfl BiasNoise.lev_one H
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

/-- **Weak noise tempers every regular target at every `S > 0` when the lengths are random.** -/
theorem temper_vary (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (H : Len S p ν) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Vk L (fun _ => σ) 1 (S / K) (p K) K) (wt lam) C ρ M' (μ K σ)) ∧ Potv L ν lam (srv L ν) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 * BiasNoise.covL L f| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, h2⟩ := const_vary h hD S0 l0 Sg0 (X := 0) le_rfl H
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ 0, a, fun K hK σ hσ => ?_, pa, fun ε ε0 => ?_⟩
  · have := h1 K hK σ 0 hσ (by simp)
    rwa [zero_mul, add_zero] at this
  · obtain ⟨K₁, H1⟩ := h2 ε ε0
    refine ⟨K₁, fun K hK σ hσ f mf hf => ?_⟩
    have r := H1 K hK σ 0 hσ (by simp) f mf hf
    rwa [sub_zero] at r

/-- **The factor `1 + c σ² h²/12` of the scores removes the leading noise term**, for random lengths, every regular target and every `S > 0`. -/
theorem detemper_vary (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (H : Len S p ν) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Vk L (fun _ => σ) (1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12) (S / K) (p K) K) (wt lam) C ρ M' (μ K σ)) ∧
      Potv L ν lam (srv L ν) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, h1, pa, h2⟩ := const_vary h hD S0 l0 Sg0 (X := nn⁻¹ / 12 * Sg ^ 2) (by positivity) H
  have e : ∀ (K : ℕ) (σ : ℝ), 1 + nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 = 1 + nn⁻¹ * σ ^ 2 * (S / K) ^ 2 / 12 := fun K σ => by ring
  refine ⟨C, ρ, M', K₀, fun K σ => μ K σ (nn⁻¹ / 12 * σ ^ 2), a, fun K hK σ hσ => ?_, pa, fun ε ε0 => ?_⟩
  · have := h1 K hK σ _ hσ (BiasNoise.theta_bd hσ)
    rwa [e] at this
  · obtain ⟨K₁, H1⟩ := h2 ε ε0
    refine ⟨K₁, fun K hK σ hσ f mf hf => ?_⟩
    have r := H1 K hK σ _ hσ (BiasNoise.theta_bd hσ) f mf hf
    rwa [sub_self, zero_mul, zero_mul, sub_zero] at r

/-! ### The uniform law of the number of steps -/

/-- The uniform law on `{1, …, K}`. -/
noncomputable def uni (K k : ℕ) : ℝ := if 1 ≤ k ∧ k ≤ K then (K : ℝ)⁻¹ else 0

/-- The uniform law on `[0, S]`. -/
noncomputable def unu (S : ℝ) : Measure ℝ := ENNReal.ofReal S⁻¹ • volume.restrict (Ioc 0 S)

theorem int_unu (S0 : 0 < S) (F : ℝ → ℝ) : ∫ T, F T ∂unu S = S⁻¹ * ∫ T in (0 : ℝ)..S, F T := by
  rw [unu, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, intervalIntegral.integral_of_le S0.le]

theorem uni_succ {K k : ℕ} (hk : k < K) : uni K (k + 1) = (K : ℝ)⁻¹ := by rw [uni, if_pos ⟨by omega, by omega⟩]

theorem uni_sum (K : ℕ) (F : ℕ → ℝ) : ∑ k ∈ Finset.range (K + 1), uni K k * F k = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, F (k + 1) := by
  rw [Finset.sum_range_succ', uni, if_neg (by omega), zero_mul, add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => by rw [uni_succ (Finset.mem_range.mp hk)]

theorem wts_uni {K : ℕ} (hK : 1 ≤ K) : Wts (uni K) K := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨fun k => by unfold uni; split_ifs <;> positivity, ?_⟩
  have := uni_sum K fun _ => 1
  simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
  rw [this, inv_mul_cancel₀ K0.ne']

/-- **The uniform law on `{1, …, K}`** belongs to the class `Len`, and the lengths converge to the uniform law on `[0, S]`. -/
theorem len_uni (S0 : 0 < S) : Len S uni (unu S) := by
  refine ⟨⟨?_⟩, ?_, fun K hK => wts_uni hK, fun G cG => ?_, fun ε ε0 => ?_⟩
  · rw [unu, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc, sub_zero, smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ S0.ne', ENNReal.ofReal_one]
  · exact Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioc).mono fun T hT => Ioc_subset_Icc_self hT) _
  · have r := WienerIntegral.riemann (g := fun s => G (S * s)) (cG.comp (by fun_prop)) zero_le_one
    simp only [one_mul, Nat.floor_natCast] at r
    have i := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) G S0.ne'
    rw [mul_zero, mul_one, smul_eq_mul] at i
    rw [i] at r
    rw [int_unu S0]
    have t : Tendsto (fun K : ℕ => (K : ℝ)⁻¹ * (G S - G 0)) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (G S - G 0)
    have s := r.add t
    rw [add_zero] at s
    refine s.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have K0 : (0 : ℝ) < K := by exact_mod_cast hK
    rw [uni_sum]
    have e1 := Finset.sum_range_succ' (fun k : ℕ => G (k * (S / K))) K
    rw [Finset.sum_range_succ, Nat.cast_zero, zero_mul, mul_div_cancel₀ _ K0.ne'] at e1
    have e2 : ∑ k ∈ Finset.range K, G (S * (k / K)) * (1 / K) = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, G (k * (S / K)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have : S * ((k : ℝ) / K) = k * (S / K) := by ring
      rw [this]; ring
    rw [e2, ← mul_add]
    congr 1
    linarith
  · have h1 : Ioo (0 : ℝ) (min ε S) ⊆ Ioo 0 ε ∩ Ioc 0 S := fun T hT => ⟨⟨hT.1, hT.2.trans_le (min_le_left _ _)⟩, hT.1, hT.2.le.trans (min_le_right _ _)⟩
    rw [unu, Measure.smul_apply, Measure.restrict_apply measurableSet_Ioo, smul_eq_mul]
    refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ((lt_of_lt_of_le ?_ (measure_mono h1)).ne')
    rw [Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr (lt_min ε0 S0)

/-- The averaged kernel for the uniform law is `S⁻¹ ∫₀^S P_T dT`, and the averaged sources are the same means. -/
theorem unu_means (h : Tame L m b M Γ γ) (S0 : 0 < S) (x : E) :
    (∀ f : E → ℝ, Continuous f → ∫ y, f y ∂Pv L (unu S) x = S⁻¹ * ∫ T in (0 : ℝ)..S, ∫ y, f y ∂Pk L T x) ∧
      srv L (unu S) x = S⁻¹ * ∫ T in (0 : ℝ)..S, src L (DKD 1) T x ∧
        (∀ g : E → ℝ, nsv L (unu S) g x = S⁻¹ * ∫ T in (0 : ℝ)..S, nsrc L T g x) ∧
          ∀ w : E → E, wsv L (unu S) w x = S⁻¹ * ∫ T in (0 : ℝ)..S, BiasNoise.wsrc L T w x := by
  have H := len_uni S0
  haveI := H.prob
  exact ⟨fun f cf => by rw [int_Pv h H.supp cf, int_unu S0], int_unu S0 _, fun g => int_unu S0 _, fun w => int_unu S0 _⟩

/-- **`prop:random-length` for the uniform law on `{1, …, K}`**, a noise level that depends on the position. -/
theorem uniform_state (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) {Θ : ℝ} (Θ0 : 0 ≤ Θ) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (hg : Lev g sb Ls) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a aₙ : E → ℝ,
      (∀ K ≥ K₀, ∀ θ : ℝ, |θ| ≤ Θ → Erg (Vk L (fun x => θ * g x) 1 (S / K) (uni K) K) (wt lam) C ρ M' (μ K θ)) ∧
      (Continuous a ∧ (∃ A, ∀ x, |a x| ≤ A * wt lam x) ∧ ∫ x, a x ∂pos L = 0 ∧
        ∀ x, a x - S⁻¹ * ∫ T in (0 : ℝ)..S, ∫ y, a y ∂Pk L T x = S⁻¹ * ∫ T in (0 : ℝ)..S, src L (DKD 1) T x) ∧
      (Continuous aₙ ∧ (∃ A, ∀ x, |aₙ x| ≤ A * wt lam x) ∧ ∫ x, aₙ x ∂pos L = 0 ∧
        ∀ x, aₙ x - S⁻¹ * ∫ T in (0 : ℝ)..S, ∫ y, aₙ y ∂Pk L T x = S⁻¹ * ∫ T in (0 : ℝ)..S, nsrc L T (fun x => g x ^ 2) x) ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ θ : ℝ, |θ| ≤ Θ → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K θ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * θ ^ 2 * (S / K) ^ 2 * ∫ x, aₙ x * f x ∂pos L| ≤
          ε * (S / K) ^ 2 := by
  obtain ⟨C, ρ, M', K₀, μ, a, aₙ, h1, pa, pn, -, h2⟩ := state_vary h hD S0 l0 Θ0 sb0 Ls0 hg (len_uni S0)
  refine ⟨C, ρ, M', K₀, μ, a, aₙ, h1, ⟨pa.cont, pa.bd, pa.mean, fun x => ?_⟩, ⟨pn.cont, pn.bd, pn.mean, fun x => ?_⟩, h2⟩
  · obtain ⟨u1, u2, -, -⟩ := unu_means h S0 x
    rw [← u1 a pa.cont, ← u2]; exact pa.eq x
  · obtain ⟨u1, -, u3, -⟩ := unu_means h S0 x
    rw [← u1 aₙ pn.cont, ← u3]; exact pn.eq x

/-- **`prop:random-length`(iii) for the uniform law on `{1, …, K}`**: a constant noise level tempers every regular target at every `S > 0`. -/
theorem uniform_temper (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
      (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Vk L (fun _ => σ) 1 (S / K) (uni K) K) (wt lam) C ρ M' (μ K σ)) ∧ Potv L (unu S) lam (srv L (unu S)) a ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 * BiasNoise.covL L f| ≤ ε * (S / K) ^ 2 :=
  temper_vary h hD S0 l0 Sg0 (len_uni S0)

/-- **Instance: the posterior law of logistic regression with a Gaussian prior**, the uniform law of the number of steps, every `S > 0`. The vector `v i` is the predictor of
observation `i` times its sign. -/
theorem logistic_uniform (hD : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] E} (sA : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) {lm : ℝ} (lm0 : 0 < lm)
    (hA : ∀ x, lm * ‖x‖ ^ 2 ≤ ⟪x, A x⟫) {ι : Type*} [Fintype ι] (v : ι → E) :
    ∃ L : E → ℝ, (∃ C₀ : ℝ, ∀ x, L x = ⟪x, A x⟫ / 2 + ∑ i, log (1 + exp ⟪v i, x⟫) + C₀) ∧ IsProbabilityMeasure (pos L) ∧
      ∀ S lam Sg : ℝ, 0 < S → 0 < lam → 0 ≤ Sg → ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → Measure E, ∃ a : E → ℝ,
        (∀ K ≥ K₀, ∀ σ : ℝ, |σ| ≤ Sg → Erg (Vk L (fun _ => σ) 1 (S / K) (uni K) K) (wt lam) C ρ M' (μ K σ)) ∧ Potv L (unu S) lam (srv L (unu S)) a ∧
        ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ : ℝ, |σ| ≤ Sg → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
          |∫ y, f y ∂μ K σ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, a x * f x ∂pos L - nn⁻¹ / 12 * σ ^ 2 * (S / K) ^ 2 * BiasNoise.covL L f| ≤ ε * (S / K) ^ 2 := by
  obtain ⟨C₀, m, b, M, Γ, γ, h⟩ := GapMix.logistic sA lm0 hA v
  exact ⟨_, ⟨C₀, fun x => by simp only [add_zero]⟩, h.prob, fun S lam Sg S0 l0 Sg0 => uniform_temper h hD S0 l0 Sg0⟩

end RTS.VaryTemper
