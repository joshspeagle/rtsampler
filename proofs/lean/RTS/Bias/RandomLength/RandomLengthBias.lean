import RTS.Bias.RandomLength.LengthMeans
import RTS.Bias.ShortTrajectories.ShortNoisyChains

/-!
# The bias of the chain with a random number of steps (paper: `prop:random-length`(ii))

The density of `k` steps of size `h = S/K` and its adjoint have expansions that are uniform in `k ≤ K`. Their means over the law of `k` converge to the means over the
length `T` of the limits, because the laws of the lengths `k h` converge weakly and the limits are continuous in `T` (`lin_conv`). So the first-order theorem
`BiasMain.main` applies to the mixture (`vary_end`), with the Poisson equation of the averaged kernel. `vary_bias` is the final statement for every regular target in dimension
`D ≥ 2` and every `S > 0`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.VaryBias

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasOne BiasSource BiasPath BiasRun BiasDrift
  BiasErgodic BiasGauss BiasPot BiasExp VaryMix VaryErg VaryAvg

universe u

/-! ### Weighted means -/

theorem wavg {p : ℕ → ℝ} {K : ℕ} (hp : Wts p K) {F G : ℕ → ℝ} {ε : ℝ} (H : ∀ k ≤ K, |F k - G k| ≤ ε) :
    |∑ k ∈ Finset.range (K + 1), p k * F k - ∑ k ∈ Finset.range (K + 1), p k * G k| ≤ ε := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range (K + 1), |p k * F k - p k * G k| ≤ ∑ k ∈ Finset.range (K + 1), p k * ε := Finset.sum_le_sum fun k hk => by
        rw [← mul_sub, abs_mul, abs_of_nonneg (hp.nn k)]
        exact mul_le_mul_of_nonneg_left (H k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (hp.nn k)
    _ = ε := by rw [← Finset.sum_mul, hp.one, one_mul]

theorem wavg_bd {p : ℕ → ℝ} {K : ℕ} (hp : Wts p K) {F : ℕ → ℝ} {A : ℝ} (H : ∀ k ≤ K, |F k| ≤ A) : |∑ k ∈ Finset.range (K + 1), p k * F k| ≤ A := by
  simpa using wavg hp (G := fun _ => 0) fun k hk => by rw [sub_zero]; exact H k hk

/-- The means over the number of steps converge to the means over the length, uniformly in the coefficients of a linear combination. -/
theorem lin_conv {S : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ} (H : Len S p ν) {G₁ G₂ G₃ : ℝ → ℝ} (c₁ : Continuous G₁) (c₂ : Continuous G₂) (c₃ : Continuous G₃)
    {T₂ X : ℝ} (T20 : 0 ≤ T₂) (X0 : 0 ≤ X) {ε : ℝ} (ε0 : 0 < ε) : ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, ∀ θ χ : ℝ, |θ| ≤ T₂ → |χ| ≤ X →
      |∑ k ∈ Finset.range (K + 1), p K k * (G₁ (k * (S / K)) + θ * G₂ (k * (S / K)) - χ * G₃ (k * (S / K))) -
        (∫ T, G₁ T ∂ν + θ * ∫ T, G₂ T ∂ν - χ * ∫ T, G₃ T ∂ν)| ≤ ε := by
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁, ε₁ = ε / (1 + T₂ + X) := ⟨_, rfl⟩
  have ε10 : 0 < ε₁ := by rw [hε₁]; positivity
  have key : ∀ {G : ℝ → ℝ}, Continuous G → ∃ K₀ : ℕ, ∀ K ≥ K₀, |∑ k ∈ Finset.range (K + 1), p K k * G (k * (S / K)) - ∫ T, G T ∂ν| ≤ ε₁ := fun {G} cG => by
    obtain ⟨K₀, hK⟩ := (Metric.tendsto_atTop.mp (H.conv G cG)) ε₁ ε10
    exact ⟨K₀, fun K h => (hK K h).le⟩
  obtain ⟨K₁, h1⟩ := key c₁
  obtain ⟨K₂, h2⟩ := key c₂
  obtain ⟨K₃, h3⟩ := key c₃
  refine ⟨max 1 (max K₁ (max K₂ K₃)), le_max_left _ _, fun K hK θ χ hθ hχ => ?_⟩
  have k1 := h1 K (((le_max_left _ _).trans (le_max_right _ _)).trans hK)
  have k2 := h2 K ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hK)
  have k3 := h3 K ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hK)
  have e : ∑ k ∈ Finset.range (K + 1), p K k * (G₁ (k * (S / K)) + θ * G₂ (k * (S / K)) - χ * G₃ (k * (S / K))) -
      (∫ T, G₁ T ∂ν + θ * ∫ T, G₂ T ∂ν - χ * ∫ T, G₃ T ∂ν) =
      (∑ k ∈ Finset.range (K + 1), p K k * G₁ (k * (S / K)) - ∫ T, G₁ T ∂ν) + θ * (∑ k ∈ Finset.range (K + 1), p K k * G₂ (k * (S / K)) - ∫ T, G₂ T ∂ν) -
        χ * (∑ k ∈ Finset.range (K + 1), p K k * G₃ (k * (S / K)) - ∫ T, G₃ T ∂ν) := by
    have e1 : ∀ k : ℕ, p K k * (G₁ (k * (S / K)) + θ * G₂ (k * (S / K)) - χ * G₃ (k * (S / K))) =
        p K k * G₁ (k * (S / K)) + θ * (p K k * G₂ (k * (S / K))) - χ * (p K k * G₃ (k * (S / K))) := fun k => by ring
    simp only [e1]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [e]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul]
  have c2 := mul_le_mul hθ k2 (abs_nonneg _) T20
  have c3 := mul_le_mul hχ k3 (abs_nonneg _) X0
  have e3 : ε₁ + T₂ * ε₁ + X * ε₁ = ε := by rw [hε₁]; field_simp
  linarith

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

local notation "nn" => (cod E : ℝ)

variable {L g : E → ℝ} {m b M Γ γ sb Ls S Sg X lam : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

/-- The refreshed chain with a random number of DKD steps of size `h = S/K`: `k ≤ K` steps with the probability `p K k`, and in each step the score
`(1 + χ h²) (s(x) + σ g(x) ζ)` with an independent standard Gaussian vector `ζ`. -/
noncomputable def Nv (L g : E → ℝ) (S : ℝ) (p : ℕ → ℕ → ℝ) (K : ℕ) (σ χ : ℝ) : Kernel E E :=
  Vk L (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) (p K) K

/-- **The chain is the mixture** of the chains with a fixed number `k` of steps. -/
theorem Nv_apply (h : Tame L m b M Γ γ) (mg : Measurable g) (S : ℝ) {K : ℕ} (hp : Wts (p K) K) (σ χ : ℝ) (x : E) :
    Nv L g S p K σ χ x = ∑ k ∈ Finset.range (K + 1), ENNReal.ofReal (p K k) • Nk L g S K σ χ k x :=
  Vk_apply h.contScr.continuous.measurable (mg.const_mul σ) _ _ hp x

/-! ### The family of the first-order theorem -/

/-- The end of `k ≤ K` steps. For `k > K`, which has probability zero, it is the start. -/
noncomputable def Fr (L g : E → ℝ) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) (q : E × (Dir E × (Fin k → E))) : E := if k ≤ K then Fk L g S K σ χ k q else q.1

/-- The energy error of `k ≤ K` steps. -/
noncomputable def Wr (L g : E → ℝ) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) (q : E × (Dir E × (Fin k → E))) : ℝ := if k ≤ K then Wk L g S K σ χ k q else 0

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem Fr_le {K k : ℕ} (hk : k ≤ K) (σ χ : ℝ) : Fr L g S K σ χ k = Fk L g S K σ χ k := by funext q; rw [Fr, if_pos hk]

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem Wr_le {K k : ℕ} (hk : k ≤ K) (σ χ : ℝ) : Wr L g S K σ χ k = Wk L g S K σ χ k := by funext q; rw [Wr, if_pos hk]

theorem rev_r (h : Tame L m b M Γ γ) (mg : Measurable g) (S : ℝ) (K : ℕ) (σ χ : ℝ) (k : ℕ) :
    Rev (pos L) ((unif E).prod (noise E k)) (Fr L g S K σ χ k) (Wr L g S K σ χ k) := by
  haveI := h.prob
  by_cases hk : k ≤ K
  · rw [Fr_le hk, Wr_le hk]; exact BiasNoise.rev_k h mg S K σ χ k
  · have e1 : Fr L g S K σ χ k = Prod.fst := by funext q; rw [Fr, if_neg hk]
    have e2 : Wr L g S K σ χ k = fun _ => 0 := by funext q; rw [Wr, if_neg hk]
    rw [e1, e2]
    exact ⟨measurable_fst, measurable_const, fun G _ => by simp only [neg_zero, exp_zero, ENNReal.ofReal_one, mul_one]⟩

theorem path_r (S0 : 0 ≤ S) (K : ℕ) (σ χ : ℝ) (q : E × (Dir E × Trj E)) : ‖mix (Fr L g S K σ χ) q‖ ≤ ‖q.1‖ + S := by
  simp only [mix, Fr]
  split_ifs with hk
  · exact BiasNoise.path_k S0 K σ χ hk _
  · linarith

theorem ker_r (h : Tame L m b M Γ γ) (mg : Measurable g) {p : ℕ → ℝ} {K : ℕ} (hp : Wts p K) (S σ χ : ℝ) :
    ker ((unif E).prod (tl p K)) (mix (Fr L g S K σ χ)) = Vk L (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) p K := by
  haveI := prob_tl (E := E) hp
  have ms := h.contScr.continuous.measurable
  have mF := meas_mix fun k => (rev_r h mg S K σ χ k).mF
  ext1 x
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lint_Vk ms (mg.const_mul σ) _ _ hp hf, lintegral_ker mF hf]
  have m1 : Measurable fun θ : Dir E × Trj E => f (mix (Fr L g S K σ χ) (x, θ)) := hf.comp (mF.comp (f := fun θ : Dir E × Trj E => (x, θ)) measurable_prodMk_left)
  refine (lint_prod p K m1).trans (Finset.sum_congr rfl fun k hk => ?_)
  have hk' : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Sk, lintegral_ker (meas_endp ms (mg.const_mul σ) _ _ k) hf]
  refine congrArg _ (lintegral_congr fun θ => ?_)
  simp only [mix]
  rw [Fr_le hk']; rfl

theorem dn_r (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {K : ℕ} {σ χ sb' Ls' : ℝ} (mg : Measurable g)
    (par : Par (E := E) (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) sb' Ls') (sb0 : 0 ≤ sb') {p : ℕ → ℝ} (p0 : ∀ k, 0 ≤ p k) (x : E) :
    dn ((unif E).prod (tl p K)) (mix (Wr L g S K σ χ)) x = ∑ k ∈ Finset.range (K + 1), p k * dn ((unif E).prod (noise E k)) (Wk L g S K σ χ k) x := by
  refine (dn_mix p0 K (fun k => (rev_r h mg S K σ χ k).mW) x fun k hk => ?_).trans (Finset.sum_congr rfl fun k hk => ?_)
  · rw [Wr_le hk]
    have g1 : Gr fun _ : Phase E => (1 : ℝ) := BiasNoise.gr_fst (f := fun _ => (1 : ℝ)) measurable_const (lam := 0) le_rfl (A := 1) fun x => by simp [wt]
    exact (int_prod h hD par sb0 k g1 x).congr (.of_forall fun θ => mul_one _)
  · rw [Wr_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

theorem adj_r (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {K : ℕ} {σ χ sb' Ls' : ℝ} (mg : Measurable g)
    (par : Par (E := E) (fun x => σ * g x) (1 + χ * (S / K) ^ 2) (S / K) sb' Ls') (sb0 : 0 ≤ sb') {p : ℕ → ℝ} (p0 : ∀ k, 0 ≤ p k) {f : E → ℝ}
    (mf : Measurable f) (gf : Gr fun z : Phase E => f z.1) (x : E) :
    adj ((unif E).prod (tl p K)) (mix (Fr L g S K σ χ)) (mix (Wr L g S K σ χ)) f x =
      ∑ k ∈ Finset.range (K + 1), p k * adj ((unif E).prod (noise E k)) (Fk L g S K σ χ k) (Wk L g S K σ χ k) f x := by
  refine (adj_mix p0 K (fun k => (rev_r h mg S K σ χ k).mF) (fun k => (rev_r h mg S K σ χ k).mW) mf x fun k hk => ?_).trans (Finset.sum_congr rfl fun k hk => ?_)
  · rw [Wr_le hk, Fr_le hk]
    exact (int_prod h hD par sb0 k gf x).congr (.of_forall fun θ => mul_comm _ _)
  · have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Wr_le hk', Fr_le hk']

/-! ### The correction of the density -/

theorem Pv_lin (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {f₁ f₂ f₃ : E → ℝ} (c₁ : Continuous f₁) (c₂ : Continuous f₂)
    (c₃ : Continuous f₃) (r₂ r₃ : ℝ) (x : E) : ∫ y, (f₁ y + r₂ * f₂ y - r₃ * f₃ y) ∂Pv L ν x =
      ∫ T, ∫ y, f₁ y ∂Pk L T x ∂ν + r₂ * ∫ T, ∫ y, f₂ y ∂Pk L T x ∂ν - r₃ * ∫ T, ∫ y, f₃ y ∂Pk L T x ∂ν := by
  have c : Continuous fun y => f₁ y + r₂ * f₂ y - r₃ * f₃ y := (c₁.add (c₂.const_mul _)).sub (c₃.const_mul _)
  have i1 : Integrable (fun T => ∫ y, f₁ y ∂Pk L T x) ν := avg_int supp (sec_cont (Pk_jc h c₁) x)
  have i2 : Integrable (fun T => r₂ * ∫ y, f₂ y ∂Pk L T x) ν := (avg_int supp (sec_cont (Pk_jc h c₂) x)).const_mul r₂
  have i3 : Integrable (fun T => r₃ * ∫ y, f₃ y ∂Pk L T x) ν := (avg_int supp (sec_cont (Pk_jc h c₃) x)).const_mul r₃
  have i12 : Integrable (fun T => ∫ y, f₁ y ∂Pk L T x + r₂ * ∫ y, f₂ y ∂Pk L T x) ν := i1.add i2
  rw [int_Pv h supp c]
  simp only [BiasNoise.P_lin h _ c₁ c₂ c₃ r₂ r₃ x]
  rw [integral_sub i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]

/-- The equation for the correction of the density. -/
theorem anv_solve (h : Tame L m b M Γ γ) [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) {a aₙ : E → ℝ} (pa : Potv L ν lam (srv L ν) a)
    (pn : Potv L ν lam (nsv L ν fun x => g x ^ 2) aₙ) (θ χ : ℝ) (x : E) :
    BiasNoise.an L a aₙ θ χ x - ∫ y, BiasNoise.an L a aₙ θ χ y ∂Pv L ν x = qv L ν g θ χ x := by
  have cL0 := h.smooth.continuous
  have cL : Continuous fun x => L x - ∫ y, L y ∂pos L := cL0.sub continuous_const
  have e : ∫ y, BiasNoise.an L a aₙ θ χ y ∂Pv L ν x = _ := Pv_lin h supp pa.cont pn.cont cL θ χ x
  rw [e, ← int_Pv h supp pa.cont, ← int_Pv h supp pn.cont, ← int_Pv h supp cL, int_sub_const h supp cL0, qv, nsv_one h supp, ← pa.eq x, ← pn.eq x, BiasNoise.an]
  ring

/-- **The bias of the chain with a random number of steps**, for one family of stationary laws. -/
theorem vary_end (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls) (H : Len S p ν) {q₁ K₂ C₁ ρ₁ M₁ : ℝ} {K₀ : ℕ} {μ : ℕ → ℝ → ℝ → Measure E}
    (hE : ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X →
      Drift (Nv L g S p K σ χ) (wt lam) q₁ K₂ ∧ Erg (Nv L g S p K σ χ) (wt lam) C₁ ρ₁ M₁ (μ K σ χ))
    {a aₙ : E → ℝ} (pa : Potv L ν lam (srv L ν) a) (pn : Potv L ν lam (nsv L ν fun x => g x ^ 2) aₙ) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ K₃ : ℕ, 1 ≤ K₃ ∧ ∀ K ≥ K₃, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
      |∫ y, f y ∂μ K σ χ - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, BiasNoise.an L a aₙ (nn⁻¹ / 12 * σ ^ 2) χ x * f x ∂pos L| ≤ ε * (S / K) ^ 2 := by
  classical
  haveI := h.prob
  haveI := H.prob
  haveI := markov_Pv h ν
  have supp := H.supp
  have cg := lev_cont hg Ls0
  have ca := pa.cont
  have cn := pn.cont
  have cL : Continuous fun x => L x - ∫ y, L y ∂pos L := h.smooth.continuous.sub continuous_const
  obtain ⟨A₁, hA₁⟩ := pa.bd
  obtain ⟨A₂, hA₂⟩ := pn.bd
  obtain ⟨A, hA⟩ : ∃ A, A = max A₁ A₂ := ⟨_, rfl⟩
  have ba : ∀ x, |a x| ≤ A * wt lam x := fun x => (hA₁ x).trans (mul_le_mul_of_nonneg_right (by rw [hA]; exact le_max_left _ _) (wt_pos _ _).le)
  have bn : ∀ x, |aₙ x| ≤ A * wt lam x := fun x => (hA₂ x).trans (mul_le_mul_of_nonneg_right (by rw [hA]; exact le_max_right _ _) (wt_pos _ _).le)
  by_contra hc
  push Not at hc
  let Bad : ℕ → ℝ × ℝ → Prop := fun K s => |s.1| ≤ Sg ∧ |s.2| ≤ X ∧ ∃ f : E → ℝ, Measurable f ∧ (∀ x, |f x| ≤ wt lam x) ∧
    ε * (S / K) ^ 2 < |∫ y, f y ∂μ K s.1 s.2 - ∫ y, f y ∂pos L - (S / K) ^ 2 * ∫ x, BiasNoise.an L a aₙ (nn⁻¹ / 12 * s.1 ^ 2) s.2 x * f x ∂pos L|
  let s : ℕ → ℝ × ℝ := fun K => if hK : ∃ s, Bad K s then hK.choose else (0, 0)
  have hs : ∀ K, (∃ q, Bad K q) → Bad K (s K) := fun K hK => by
    simp only [s]; rw [dif_pos hK]; exact hK.choose_spec
  have hs1 : ∀ K, |(s K).1| ≤ Sg ∧ |(s K).2| ≤ X := fun K => by
    by_cases hK : ∃ q, Bad K q
    · exact ⟨(hs K hK).1, (hs K hK).2.1⟩
    · simp only [s]; rw [dif_neg hK]; simpa using ⟨Sg0, X0⟩
  -- the law of the number of steps, also for `K = 0`
  let p' : ℕ → ℕ → ℝ := fun K => if K = 0 then fun k => if k = 0 then 1 else 0 else p K
  have p1 : ∀ K, 1 ≤ K → p' K = p K := fun K hK => if_neg (by omega)
  have w' : ∀ K, Wts (p' K) K := fun K => by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · refine ⟨fun k => ?_, by simp [p']⟩
      simp only [p', if_true]; split_ifs <;> norm_num
    · rw [p1 K hK]; exact H.wts K hK
  obtain ⟨T₂, hT₂⟩ : ∃ T₂, T₂ = nn⁻¹ / 12 * Sg ^ 2 := ⟨_, rfl⟩
  have T20 : 0 ≤ T₂ := by rw [hT₂]; positivity
  have hθ : ∀ K, |nn⁻¹ / 12 * (s K).1 ^ 2| ≤ T₂ := fun K => by rw [hT₂]; exact BiasNoise.theta_bd (hs1 K).1
  obtain ⟨A₃, A30, h3⟩ := BiasNoise.an_bd h l0 ba bn T₂ X T20 X0
  obtain ⟨A₄, A40, h4⟩ := BiasNoise.qn_growth h S0.le l0 hg T₂ X T20 X0
  obtain ⟨A₅, B₅, A50, B50, K₅, k5, h5⟩ := dn_bd h hD S0 Sg0 X0 sb0 Ls0 hg
  obtain ⟨A₆, B₆, A60, B60, K₆, k6, h6⟩ := adj_bd h hD S0 Sg0 X0 sb0 Ls0 hg l0.le
  obtain ⟨K₇, k7, h7⟩ := large (Sg := Sg) S0 X0 sb0 Ls0 hg
  have SS : 0 ≤ Sg * sb := mul_nonneg Sg0 sb0
  have can : ∀ K, Continuous (BiasNoise.an L a aₙ (nn⁻¹ / 12 * (s K).1 ^ 2) (s K).2) := fun K => BiasNoise.an_cont h ca cn _ _
  have F : Fam (pos L) (fun K => (unif E).prod (tl (E := E) (p' K) K)) (fun K => mix (Fr L g S K (s K).1 (s K).2)) (fun K => mix (Wr L g S K (s K).1 (s K).2)) S :=
    ⟨fun K => by haveI := prob_tl (E := E) (w' K); infer_instance, fun K => rev_mix (p' K) K fun k => rev_r h hg.meas S K _ _ k, fun K q => path_r S0.le K _ _ q⟩
  -- the density and the adjoint as weighted means
  have d_eq : ∀ K ≥ K₇, ∀ x, (dn ((unif E).prod (tl (p' K) K)) (mix (Wr L g S K (s K).1 (s K).2)) x - 1) / (S / K) ^ 2 =
      ∑ k ∈ Finset.range (K + 1), p K k * ((dn ((unif E).prod (noise E k)) (Wk L g S K (s K).1 (s K).2 k) x - 1) / (S / K) ^ 2) := fun K hK x => by
    obtain ⟨par, -, -⟩ := (h7 K hK).2.2 _ _ (hs1 K).1 (hs1 K).2
    have W := w' K
    rw [dn_r h hD hg.meas par SS W.nn x, p1 K (k7.trans hK)]
    rw [p1 K (k7.trans hK)] at W
    have e : ∀ k, p K k * ((dn ((unif E).prod (noise E k)) (Wk L g S K (s K).1 (s K).2 k) x - 1) / (S / K) ^ 2) =
        p K k * dn ((unif E).prod (noise E k)) (Wk L g S K (s K).1 (s K).2 k) x / (S / K) ^ 2 - p K k / (S / K) ^ 2 := fun k => by ring
    simp only [e]
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, W.one, sub_div]
  have a_eq : ∀ K ≥ K₇, ∀ x, adj ((unif E).prod (tl (p' K) K)) (mix (Fr L g S K (s K).1 (s K).2)) (mix (Wr L g S K (s K).1 (s K).2))
      (BiasNoise.an L a aₙ (nn⁻¹ / 12 * (s K).1 ^ 2) (s K).2) x = ∑ k ∈ Finset.range (K + 1), p K k *
        adj ((unif E).prod (noise E k)) (Fk L g S K (s K).1 (s K).2 k) (Wk L g S K (s K).1 (s K).2 k) (BiasNoise.an L a aₙ (nn⁻¹ / 12 * (s K).1 ^ 2) (s K).2) x :=
    fun K hK x => by
    obtain ⟨par, -, -⟩ := (h7 K hK).2.2 _ _ (hs1 K).1 (hs1 K).2
    rw [adj_r h hD hg.meas par SS (w' K).nn (can K).measurable (BiasNoise.gr_fst (can K).measurable l0.le (h3 _ _ (hθ K) (hs1 K).2)) x, p1 K (k7.trans hK)]
  have key := main (fun C => h.expint C) l0.le F (P := Pv L ν) (lam := q₁) (K₁ := K₂) (C := C₁) (ρ := ρ₁) (M := M₁) (μ := fun K => μ K (s K).1 (s K).2)
    (by filter_upwards [eventually_ge_atTop (max K₀ 1)] with K hK
        rw [ker_r h hg.meas (w' K), p1 K ((le_max_right _ _).trans hK)]
        exact (hE K ((le_max_left _ _).trans hK) _ _ (hs1 K).1 (hs1 K).2).1)
    (by filter_upwards [eventually_ge_atTop (max K₀ 1)] with K hK
        rw [ker_r h hg.meas (w' K), p1 K ((le_max_right _ _).trans hK)]
        exact (hE K ((le_max_left _ _).trans hK) _ _ (hs1 K).1 (hs1 K).2).2)
    (κ := fun K => (S / K) ^ 2)
    (by filter_upwards [eventually_gt_atTop 0] with K hK
        have : (0 : ℝ) < K := by exact_mod_cast hK
        positivity)
    (a := fun K => BiasNoise.an L a aₙ (nn⁻¹ / 12 * (s K).1 ^ 2) (s K).2) (q := fun K => qv L ν g (nn⁻¹ / 12 * (s K).1 ^ 2) (s K).2)
    (fun K => (can K).measurable) (fun K => (qv_cont h supp cg _ _).measurable) (A := A₃) (fun K x => h3 _ _ (hθ K) (hs1 K).2 x)
    (fun K x => anv_solve h supp pa pn _ _ x) (fun K => BiasNoise.an_mean h l0 ca cn ba bn pa.mean pn.mean _ _)
    (fun x => by
      rw [Metric.tendsto_atTop]
      intro δ δ0
      obtain ⟨K₁, k1, H1⟩ := dn_conv h hD S0 Sg0 X0 sb0 Ls0 hg (norm_nonneg x) (ε := δ / 3) (by positivity)
      obtain ⟨K₈, k8, H8⟩ := lin_conv H (sec_cont (src_jc h (DKD 1)) x) (sec_cont (nsrc_jc h (cg.pow 2)) x)
        (sec_cont (nsrc_jc h (continuous_const (y := (1 : ℝ)))) x) T20 X0 (ε := δ / 3) (by positivity)
      refine ⟨max K₇ (max K₁ K₈), fun K hK => ?_⟩
      have hK7 : K₇ ≤ K := (le_max_left _ _).trans hK
      have hK1 : K₁ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
      have hK8 : K₈ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
      have r1 := wavg (H.wts K (k7.trans hK7)) fun k hk => H1 K hK1 _ _ (hs1 K).1 (hs1 K).2 k hk x le_rfl
      have r2 := H8 K hK8 _ _ (hθ K) (hs1 K).2
      rw [Real.dist_eq, sub_zero, d_eq K hK7 x]
      refine lt_of_le_of_lt ((abs_sub_le _ _ _).trans (add_le_add r1 r2)) (by linarith))
    (A₁ := A₅ + A₄) (B₁ := B₅ + lam)
    (by filter_upwards [eventually_ge_atTop (max K₅ K₇)] with K hK x
        have hK7 : K₇ ≤ K := (le_max_right _ _).trans hK
        have r1 := wavg_bd (H.wts K (k7.trans hK7)) fun k hk => h5 K ((le_max_left _ _).trans hK) _ _ (hs1 K).1 (hs1 K).2 k hk x
        have r2 : |qv L ν g (nn⁻¹ / 12 * (s K).1 ^ 2) (s K).2 x| ≤ A₄ * wt lam x := by
          rw [qv_eq h supp cg]
          exact avg_bd supp fun T T0 hT => h4 T T0 hT _ _ (hθ K) (hs1 K).2 x
        have e1 : exp (B₅ * ‖x‖) ≤ exp ((B₅ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x])
        have e2 : wt lam x ≤ exp ((B₅ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x, mul_nonneg B50 (norm_nonneg x)])
        rw [d_eq K hK7 x]
        refine (abs_sub _ _).trans ?_
        rw [add_mul]
        exact add_le_add (r1.trans (mul_le_mul_of_nonneg_left e1 A50)) (r2.trans (mul_le_mul_of_nonneg_left e2 A40.le)))
    (fun x => by
      rw [Metric.tendsto_atTop]
      intro δ δ0
      obtain ⟨K₁, k1, H1⟩ := BiasNoise.adj_an h hD S0 Sg0 X0 sb0 Ls0 hg l0 ca cn ba bn (norm_nonneg x) (ε := δ / 3) (by positivity)
      obtain ⟨K₈, k8, H8⟩ := lin_conv H (sec_cont (Pk_jc h ca) x) (sec_cont (Pk_jc h cn) x) (sec_cont (Pk_jc h cL) x) T20 X0 (ε := δ / 3) (by positivity)
      refine ⟨max K₇ (max K₁ K₈), fun K hK => ?_⟩
      have hK7 : K₇ ≤ K := (le_max_left _ _).trans hK
      have hK1 : K₁ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
      have hK8 : K₈ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
      have r1 := wavg (H.wts K (k7.trans hK7)) fun k hk => H1 K hK1 _ _ (hs1 K).1 (hs1 K).2 k hk x le_rfl
      have r2 := H8 K hK8 _ _ (hθ K) (hs1 K).2
      have e1 : ∀ T, ∫ y, BiasNoise.an L a aₙ (nn⁻¹ / 12 * (s K).1 ^ 2) (s K).2 y ∂Pk L T x = _ := fun T => BiasNoise.P_lin h T ca cn cL _ _ x
      have e2 : ∫ y, BiasNoise.an L a aₙ (nn⁻¹ / 12 * (s K).1 ^ 2) (s K).2 y ∂Pv L ν x = _ := Pv_lin h supp ca cn cL _ _ x
      simp only [e1] at r1
      rw [Real.dist_eq, sub_zero, a_eq K hK7 x, e2]
      refine lt_of_le_of_lt ((abs_sub_le _ _ _).trans (add_le_add r1 r2)) (by linarith))
    (A₂ := A₃ * A₆ + A₃ * exp (lam * S)) (B₂ := B₆ + lam)
    (by filter_upwards [eventually_ge_atTop (max K₆ K₇)] with K hK x
        have hK7 : K₇ ≤ K := (le_max_right _ _).trans hK
        have r1 := wavg_bd (H.wts K (k7.trans hK7)) fun k hk =>
          h6 K ((le_max_left _ _).trans hK) _ _ (hs1 K).1 (hs1 K).2 k hk _ A₃ (can K).measurable A30.le (h3 _ _ (hθ K) (hs1 K).2) x
        have r2 := Pv_bd h supp l0.le (can K) A30.le (h3 _ _ (hθ K) (hs1 K).2) x
        have e1 : exp (B₆ * ‖x‖) ≤ exp ((B₆ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x])
        have e2 : wt lam x ≤ exp ((B₆ + lam) * ‖x‖) := exp_le_exp.mpr (by nlinarith [norm_nonneg x, mul_nonneg B60 (norm_nonneg x)])
        rw [a_eq K hK7 x]
        refine (abs_sub _ _).trans ?_
        rw [add_mul, mul_assoc, mul_assoc]
        refine add_le_add (r1.trans ?_) (r2.trans ?_)
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e1 A60) A30.le
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (exp_pos _).le) A30.le)
    ε0
  obtain ⟨K₉, h9⟩ := eventually_atTop.mp key
  obtain ⟨K, hK, σ, χ, hσ, hχ, f, mf, hf, hbad⟩ := hc (max K₉ 1) (le_max_right _ _)
  obtain ⟨-, -, f', mf', hf', hbad'⟩ := hs K ⟨(σ, χ), hσ, hχ, f, mf, hf, hbad⟩
  exact absurd (h9 K ((le_max_left _ _).trans hK) f' mf' hf') (not_le.mpr hbad')

/-- The pairing with the correction of the density. -/
theorem anv_pair (h : Tame L m b M Γ γ) (l0 : 0 < lam) {q q' a aₙ : E → ℝ} (ha : Potv L ν lam q a) (hn : Potv L ν lam q' aₙ) (θ χ : ℝ) {f : E → ℝ}
    (mf : Measurable f) (hf : ∀ x, |f x| ≤ wt lam x) :
    ∫ x, BiasNoise.an L a aₙ θ χ x * f x ∂pos L = ∫ x, a x * f x ∂pos L + θ * ∫ x, aₙ x * f x ∂pos L - χ * BiasNoise.covL L f := by
  have key : ∀ {q a : E → ℝ}, Potv L ν lam q a → Integrable (fun x => a x * f x) (pos L) := fun {q a} ha => by
    obtain ⟨A, hA⟩ := ha.bd
    have A0 : 0 ≤ A := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hA 0)) (wt_pos _ _)
    refine ((h.expint (lam + lam)).const_mul A).mono' (ha.cont.measurable.mul mf).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, add_mul, exp_add]
    calc |a x| * |f x| ≤ (A * wt lam x) * wt lam x := mul_le_mul (hA x) (hf x) (abs_nonneg _) (mul_nonneg A0 (wt_pos _ _).le)
      _ = _ := by unfold wt; ring
  obtain ⟨i3, e3⟩ := BiasNoise.covL_eq h l0 mf (A := 1) fun x => by rw [one_mul]; exact hf x
  have i1 := key ha
  have i2 := (key hn).const_mul θ
  have i12 : Integrable (fun x => a x * f x + θ * (aₙ x * f x)) (pos L) := i1.add i2
  rw [← e3, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2, ← integral_sub i12 (i3.const_mul χ)]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [BiasNoise.an]; ring

/-- **Ergodicity and bias for random trajectory lengths** (`prop:random-length`(i), (ii)). For every regular target in dimension `D ≥ 2`, every `S > 0`, every law of the
lengths of the class `Len`, every weight and every bounded Lipschitz noise level, the chains with the noise level `σ g(x)` and the factor `1 + χ h²` of the scores are
geometrically ergodic with common constants, and their stationary laws have the expansion of the first order with the solutions `a` and `aₙ` of the Poisson equation of the
averaged kernel. -/
theorem vary_bias (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls) (H : Len S p ν) :
    ∃ C ρ M' : ℝ, ∃ K₀ : ℕ, ∃ μ : ℕ → ℝ → ℝ → Measure E, ∃ a aₙ : E → ℝ,
      (∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Erg (Nv L g S p K σ χ) (wt lam) C ρ M' (μ K σ χ)) ∧
      Potv L ν lam (srv L ν) a ∧ Potv L ν lam (nsv L ν fun x => g x ^ 2) aₙ ∧
      ∀ ε : ℝ, 0 < ε → ∃ K₁ : ℕ, ∀ K ≥ K₁, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → ∀ f : E → ℝ, Measurable f → (∀ x, |f x| ≤ wt lam x) →
        |∫ y, f y ∂μ K σ χ - ∫ y, f y ∂pos L -
          (S / K) ^ 2 * (∫ x, a x * f x ∂pos L + nn⁻¹ / 12 * σ ^ 2 * ∫ x, aₙ x * f x ∂pos L - χ * BiasNoise.covL L f)| ≤ ε * (S / K) ^ 2 := by
  classical
  haveI := h.prob
  haveI := H.prob
  have supp := H.supp
  have cg := lev_cont hg Ls0
  obtain ⟨q₀, K₁, C, ρ, M', D, Er⟩ := erg_Pv h hD S0 l0 H
  obtain ⟨q₁, K₂, C₁, ρ₁, M₁, K₀, hE⟩ := erg_Vk h hD (sb := Sg * sb) (Ls := Sg * Ls) S0 (mul_nonneg Sg0 sb0) (mul_nonneg Sg0 Ls0) l0 H
  obtain ⟨A, A0, hA⟩ := src_gr h S0.le l0
  obtain ⟨B, B0, hB⟩ := nsrc_gr h S0.le l0 hg
  obtain ⟨a, pa, -, -⟩ := potv h supp D Er (srv_cont h supp) A0 (fun x => avg_bd supp fun T T0 hT => hA T T0 hT x) (srv_mean h hD supp S0.le)
  obtain ⟨aₙ, pn, -, -⟩ := potv h supp D Er (nsv_cont h supp (cg.pow 2)) B0 (fun x => avg_bd supp fun T T0 hT => hB T T0 hT x) (nsv_mean h hD supp S0.le hg cg)
  obtain ⟨K₃, k3, H3⟩ := large (Sg := Sg) S0 X0 sb0 Ls0 hg
  have hE' : ∀ K ≥ max K₀ K₃, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Drift (Nv L g S p K σ χ) (wt lam) q₁ K₂ ∧ ∃ μ, Erg (Nv L g S p K σ χ) (wt lam) C₁ ρ₁ M₁ μ :=
    fun K hK σ χ hσ hχ => by
      obtain ⟨-, -, c⟩ := (H3 K ((le_max_right _ _).trans hK)).2.2 σ χ hσ hχ
      have c' := abs_le.mp c
      exact hE K ((le_max_left _ _).trans hK) _ (GapNoise.lev_mul hg hσ) _ (by linarith [c'.1]) (by linarith [c'.2])
  let μ : ℕ → ℝ → ℝ → Measure E := fun K σ χ => if hK : ∃ μ, Erg (Nv L g S p K σ χ) (wt lam) C₁ ρ₁ M₁ μ then hK.choose else pos L
  have hμ : ∀ K ≥ max K₀ K₃, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Drift (Nv L g S p K σ χ) (wt lam) q₁ K₂ ∧ Erg (Nv L g S p K σ χ) (wt lam) C₁ ρ₁ M₁ (μ K σ χ) :=
    fun K hK σ χ hσ hχ => by
      obtain ⟨d, e⟩ := hE' K hK σ χ hσ hχ
      refine ⟨d, ?_⟩
      simp only [μ]; rw [dif_pos e]; exact e.choose_spec
  refine ⟨C₁, ρ₁, M₁, max K₀ K₃, μ, a, aₙ, fun K hK σ χ hσ hχ => (hμ K hK σ χ hσ hχ).2, pa, pn, fun ε ε0 => ?_⟩
  obtain ⟨K₄, -, H4⟩ := vary_end h hD S0 l0 Sg0 X0 sb0 Ls0 hg H hμ pa pn ε0
  refine ⟨K₄, fun K hK σ χ hσ hχ f mf hf => ?_⟩
  have r := H4 K hK σ χ hσ hχ f mf hf
  rwa [anv_pair h l0 pa pn _ _ mf hf] at r

end RTS.VaryBias
