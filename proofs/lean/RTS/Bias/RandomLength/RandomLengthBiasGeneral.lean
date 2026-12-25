import RTS.Bias.RandomLength.ErgodicInfiniteSupport
import RTS.Bias.RandomLength.RandomLengthBias

/-!
# The bias of the chain with random lengths, from its ergodicity alone (paper: `prop:random-length`(ii))

The proofs of `VaryBias` use the law of the lengths only through its weak convergence and the geometric ergodicity of the chains. Here these two properties are the hypotheses (`Law` and
`Ergo`), and `law_bias` gives the expansion of the bias. `ergo_two` states that the hypothesis `Ergo` holds for every limit law with an infinite support and every noise level with a bounded and
Lipschitz gradient, and `ergo_len` states that it holds for the laws of the class `Len` and every bounded Lipschitz noise level.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ZigBias

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasLimit BiasMain BiasTame BiasOne BiasSource BiasPath BiasRun BiasDrift
  BiasErgodic BiasGauss BiasPot BiasExp VaryMix VaryErg VaryAvg VaryBias ZigNoise ZigErg

universe u

/-- The means over the number of steps converge to the means over the length, uniformly in the coefficients of a linear combination. -/
theorem law_conv {S : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ} (H : Law S p ν) {G₁ G₂ G₃ : ℝ → ℝ} (c₁ : Continuous G₁) (c₂ : Continuous G₂) (c₃ : Continuous G₃)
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

variable {L g : E → ℝ} {m b M Γ γ sb Ls Gs S Sg X lam : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

/-- **Uniform geometric ergodicity.** The chain with exact trajectories, and the noisy chains with the noise level `σ g(x)` and the factor `1 + χ h²` of the scores for `|σ| ≤ Sg`, `|χ| ≤ X`
and all large `K`, are geometrically ergodic. The constants depend on none of `K`, `σ`, `χ`. -/
def Ergo (L g : E → ℝ) (S : ℝ) (p : ℕ → ℕ → ℝ) (ν : Measure ℝ) (Sg X lam : ℝ) : Prop :=
  (∃ q K₁ C ρ M' : ℝ, Drift (Pv L ν) (wt lam) q K₁ ∧ Erg (Pv L ν) (wt lam) C ρ M' (pos L)) ∧
    ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Drift (Nv L g S p K σ χ) (wt lam) q K₁ ∧ ∃ μ, Erg (Nv L g S p K σ χ) (wt lam) C ρ M' μ

/-- **An infinite support of the limit law** and a noise level with a bounded and Lipschitz gradient. -/
theorem ergo_two (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs)
    (hg : Lev2 g sb Ls Gs) (H : Law S p ν) (inf : ν.support.Infinite) : Ergo L g S p ν Sg X lam := by
  refine ⟨erg_two_flow h hD S0 l0 H inf, ?_⟩
  obtain ⟨q₁, K₂, C₁, ρ₁, M₁, K₀, hE⟩ := erg_two h hD (sb := Sg * sb) (Ls := Sg * Ls) (Gs := Sg * Gs) S0 (mul_nonneg Sg0 sb0) (mul_nonneg Sg0 Ls0) (mul_nonneg Sg0 Gs0) l0 H inf
  obtain ⟨K₃, k3, H3⟩ := large (Sg := Sg) S0 X0 sb0 Ls0 hg.lev
  refine ⟨q₁, K₂, C₁, ρ₁, M₁, max K₀ K₃, fun K hK σ χ hσ hχ => ?_⟩
  obtain ⟨-, -, c⟩ := (H3 K ((le_max_right _ _).trans hK)).2.2 σ χ hσ hχ
  have c' := abs_le.mp c
  exact hE K ((le_max_left _ _).trans hK) _ (lev2_mul hg hσ) _ (by linarith [c'.1]) (by linarith [c'.2])

/-- **A limit law that charges every interval `(0, ε)`** and a bounded Lipschitz noise level. -/
theorem ergo_len (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls)
    (hg : Lev g sb Ls) (H : Len S p ν) : Ergo L g S p ν Sg X lam := by
  refine ⟨erg_Pv h hD S0 l0 H, ?_⟩
  obtain ⟨q₁, K₂, C₁, ρ₁, M₁, K₀, hE⟩ := erg_Vk h hD (sb := Sg * sb) (Ls := Sg * Ls) S0 (mul_nonneg Sg0 sb0) (mul_nonneg Sg0 Ls0) l0 H
  obtain ⟨K₃, k3, H3⟩ := large (Sg := Sg) S0 X0 sb0 Ls0 hg
  refine ⟨q₁, K₂, C₁, ρ₁, M₁, max K₀ K₃, fun K hK σ χ hσ hχ => ?_⟩
  obtain ⟨-, -, c⟩ := (H3 K ((le_max_right _ _).trans hK)).2.2 σ χ hσ hχ
  have c' := abs_le.mp c
  exact hE K ((le_max_left _ _).trans hK) _ (GapNoise.lev_mul hg hσ) _ (by linarith [c'.1]) (by linarith [c'.2])

/-- **The bias of the chain with a random number of steps**, for one family of stationary laws. -/
theorem law_end (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls) (H : Law S p ν) {q₁ K₂ C₁ ρ₁ M₁ : ℝ} {K₀ : ℕ} {μ : ℕ → ℝ → ℝ → Measure E}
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
      obtain ⟨K₈, k8, H8⟩ := law_conv H (sec_cont (src_jc h (DKD 1)) x) (sec_cont (nsrc_jc h (cg.pow 2)) x)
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
      obtain ⟨K₈, k8, H8⟩ := law_conv H (sec_cont (Pk_jc h ca) x) (sec_cont (Pk_jc h cn) x) (sec_cont (Pk_jc h cL) x) T20 X0 (ε := δ / 3) (by positivity)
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

/-- **The bias of the chain with random lengths** (`prop:random-length`(i), (ii)), for every law of the number of steps with uniform geometric ergodicity. The stationary laws have the
expansion of the first order with the solutions `a` and `aₙ` of the Poisson equation of the averaged kernel. -/
theorem law_bias (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (S0 : 0 < S) (l0 : 0 < lam) (Sg0 : 0 ≤ Sg) (X0 : 0 ≤ X) (sb0 : 0 ≤ sb)
    (Ls0 : 0 ≤ Ls) (hg : Lev g sb Ls) (H : Law S p ν) (hE : Ergo L g S p ν Sg X lam) :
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
  obtain ⟨⟨q₀, K₁, C, ρ, M', D, Er⟩, q₁, K₂, C₁, ρ₁, M₁, K₀, hE'⟩ := hE
  obtain ⟨A, A0, hA⟩ := src_gr h S0.le l0
  obtain ⟨B, B0, hB⟩ := nsrc_gr h S0.le l0 hg
  obtain ⟨a, pa, -, -⟩ := potv h supp D Er (srv_cont h supp) A0 (fun x => avg_bd supp fun T T0 hT => hA T T0 hT x) (srv_mean h hD supp S0.le)
  obtain ⟨aₙ, pn, -, -⟩ := potv h supp D Er (nsv_cont h supp (cg.pow 2)) B0 (fun x => avg_bd supp fun T T0 hT => hB T T0 hT x) (nsv_mean h hD supp S0.le hg cg)
  let μ : ℕ → ℝ → ℝ → Measure E := fun K σ χ => if hK : ∃ μ, Erg (Nv L g S p K σ χ) (wt lam) C₁ ρ₁ M₁ μ then hK.choose else pos L
  have hμ : ∀ K ≥ K₀, ∀ σ χ : ℝ, |σ| ≤ Sg → |χ| ≤ X → Drift (Nv L g S p K σ χ) (wt lam) q₁ K₂ ∧ Erg (Nv L g S p K σ χ) (wt lam) C₁ ρ₁ M₁ (μ K σ χ) :=
    fun K hK σ χ hσ hχ => by
      obtain ⟨d, e⟩ := hE' K hK σ χ hσ hχ
      refine ⟨d, ?_⟩
      simp only [μ]; rw [dif_pos e]; exact e.choose_spec
  refine ⟨C₁, ρ₁, M₁, K₀, μ, a, aₙ, fun K hK σ χ hσ hχ => (hμ K hK σ χ hσ hχ).2, pa, pn, fun ε ε0 => ?_⟩
  obtain ⟨K₄, -, H4⟩ := law_end h hD S0 l0 Sg0 X0 sb0 Ls0 hg H hμ pa pn ε0
  refine ⟨K₄, fun K hK σ χ hσ hχ f mf hf => ?_⟩
  have r := H4 K hK σ χ hσ hχ f mf hf
  rwa [anv_pair h l0 pa pn _ _ mf hf] at r

end RTS.ZigBias
