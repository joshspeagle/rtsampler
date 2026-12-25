import RTS.Bias.RandomLength.RandomLengthDrift

/-!
# Uniform geometric ergodicity for random trajectory lengths, every bound `S` of the lengths (paper: `prop:random-length`(i))

* `Len S p ν`: laws of the number of steps `k ≤ K` with the probabilities `p K k`. The laws of the lengths `k S / K` converge weakly to `ν`, and `ν` charges every interval
  `(0, ε)`. So a positive share of the trajectories has a length near a short reference length, for all large `K` (`Len.window`).
* `erg_Vk`: the chains with random numbers of steps and noise are geometrically ergodic for every regular target and every `S > 0`, with constants that do not depend
  on the number `K`, on the noise level in its class and on the factor of the score.
* `erg_Pv`: the same for the chain with exact trajectories whose length has the law `ν`. Its stationary law is the target.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.VaryErg

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasRadial BiasErgodic BiasGauss
  BiasPot GapErg GapSteer GapNoiseDoeblin VaryMix VaryShort VaryDrift

universe u

/-- **Laws of the number of steps.** For at most `K` steps, `k` steps have the probability `p K k`. The laws of the lengths `k S / K` converge weakly to the law `ν` on
`[0, S]`, and `ν` gives a positive probability to every interval `(0, ε)`. -/
structure Len (S : ℝ) (p : ℕ → ℕ → ℝ) (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S
  wts : ∀ K, 1 ≤ K → Wts (p K) K
  conv : ∀ G : ℝ → ℝ, Continuous G → Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), p K k * G (k * (S / K))) atTop (𝓝 (∫ T, G T ∂ν))
  short : ∀ ε, 0 < ε → 0 < ν (Ioo 0 ε)

/-- **A window of short lengths** has a probability that is bounded below, for all large `K` and for the limit law. -/
theorem Len.window {S : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ} (H : Len S p ν) {S₀ κ : ℝ} (S0 : 0 < S₀) (κ0 : 0 < κ) :
    ∃ T₀ g : ℝ, 0 < T₀ ∧ T₀ < S₀ ∧ 0 < g ∧ g ≤ 1 ∧ ENNReal.ofReal g ≤ ν (Icc T₀ ((1 + κ) * T₀)) ∧
      ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, g ≤ ∑ k ∈ win (S / K) T₀ κ K, p K k := by
  haveI := H.prob
  have k1 : 0 < 1 + κ := by linarith
  have cov : Ioo 0 S₀ ⊆ ⋃ q : {q : ℚ // (0 : ℝ) < q ∧ (q : ℝ) < S₀}, Ioo (q.1 : ℝ) ((1 + κ) * (q.1 : ℝ)) := fun T hT => by
    have h1 : T / (1 + κ) < T := div_lt_self hT.1 (by linarith)
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn h1
    have h0 : 0 < T / (1 + κ) := div_pos hT.1 k1
    refine mem_iUnion.mpr ⟨⟨q, h0.trans q1, q2.trans hT.2⟩, q2, ?_⟩
    rw [div_lt_iff₀ k1] at q1
    change T < (1 + κ) * (q : ℝ)
    linarith
  obtain ⟨⟨q, q0, qS⟩, hq⟩ := exists_measure_pos_of_not_measure_iUnion_null ((H.short S₀ S0).trans_le (measure_mono cov)).ne'
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = q := ⟨_, rfl⟩
  simp only [← hT] at q0 qS hq
  have hTT : T < (1 + κ) * T := by nlinarith
  let G : ℝ → ℝ := fun t => max 0 (min 1 ((t - T) * ((1 + κ) * T - t)))
  have cG : Continuous G := by fun_prop
  have G0 : ∀ t, 0 ≤ G t := fun t => le_max_left _ _
  have G1 : ∀ t, G t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have Gs : ∀ t, ¬ (T ≤ t ∧ t ≤ (1 + κ) * T) → G t = 0 := fun t ht => by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rcases not_and_or.mp ht with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have iG : Integrable G ν := (integrable_const (1 : ℝ)).mono' cG.aestronglyMeasurable (.of_forall fun t => by rw [Real.norm_of_nonneg (G0 t)]; exact G1 t)
  have posG : 0 < ∫ t, G t ∂ν := by
    rw [integral_pos_iff_support_of_nonneg G0 iG]
    refine hq.trans_le (measure_mono fun t ht => ?_)
    exact (lt_max_of_lt_right (lt_min one_pos (mul_pos (by linarith [ht.1]) (by linarith [ht.2])))).ne'
  have leG : ∫ t, G t ∂ν ≤ ν.real (Icc T ((1 + κ) * T)) := by
    rw [← integral_indicator_one measurableSet_Icc]
    refine integral_mono iG ((integrable_const (1 : ℝ)).indicator measurableSet_Icc) fun t => ?_
    by_cases ht : t ∈ Icc T ((1 + κ) * T)
    · rw [indicator_of_mem ht]; exact G1 t
    · rw [indicator_of_notMem ht, Gs t ht]
  have le1 : ∫ t, G t ∂ν ≤ 1 := leG.trans measureReal_le_one
  have ev := (H.conv G cG).eventually (lt_mem_nhds (show (∫ t, G t ∂ν) / 2 < ∫ t, G t ∂ν by linarith))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ev
  refine ⟨T, (∫ t, G t ∂ν) / 2, q0, qS, by linarith, by linarith, ?_, max 1 K₀, le_max_left _ _, fun K hK => ?_⟩
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine (hK₀ K ((le_max_right _ _).trans hK)).le.trans ?_
    have W := H.wts K ((le_max_left _ _).trans hK)
    rw [win, Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hk
    · exact mul_le_of_le_one_right (W.nn k) (G1 _)
    · rw [Gs _ hk, mul_zero]

theorem win_le {p : ℕ → ℝ} {K : ℕ} (p0 : ∀ k, 0 ≤ p k) (t T κ : ℝ) :
    ∑ k ∈ win t T κ K, p k ≤ ∑ k ∈ (Finset.range (K + 1)).filter (fun k : ℕ => T ≤ k * t), p k :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨h1, h2.1⟩) fun k _ _ => p0 k

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {L : E → ℝ} {m b M Γ γ : ℝ} {S : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

/-- **Geometric ergodicity for random lengths and every `S`.** The constants do not depend on the number `K`, on the admissible noise level and on the factor
`a ∈ [1/2, 2]` of the scores. -/
theorem erg_Vk (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {sb Ls lam : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (l0 : 0 < lam) (H : Len S p ν) :
    ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev sg sb Ls → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 →
      Drift (Vk L sg a (S / K) (p K) K) (wt lam) q K₁ ∧ ∃ μ, Erg (Vk L sg a (S / K) (p K) K) (wt lam) C ρ M' μ := by
  obtain ⟨κ, κ0, κ8, dob⟩ := doeblin_noise (E := E) hD
  obtain ⟨S₀, μ, δ, S0', S1, μ0, δ0, F⟩ := noisy_win h hD sb0 Ls0 κ0 κ8
  obtain ⟨T, g, T0, TS, g0, g1, -, K₂, k2, W⟩ := H.window S0' (show 0 < κ / 4 by positivity)
  obtain ⟨q, K₁, t₀, q0, q1, k1, t00, D⟩ := drift_Vk h hD S0 sb0 l0 T0 g0 g1
  obtain ⟨R, r, hR, r2, hr⟩ := radius (E := E) q1 k1 l0
  obtain ⟨n, ε, n1, ε0, dob'⟩ := dob r (μ * T) δ (g / 2) (by linarith) (by positivity) δ0 (by positivity)
  obtain ⟨C, ρ, e⟩ := erg_of (X := E) q0 q1 k1 ε0 n1 hR
  have tt := (step_tendsto (S := S)).eventually (ge_mem_nhds t00)
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.mp tt
  refine ⟨q, K₁, C, ρ, K₁ / (1 - q), max K₂ K₃, fun K hK sg hsg a a1 a2 => ?_⟩
  have hK2 : K₂ ≤ K := (le_max_left _ _).trans hK
  have K0 : (0 : ℝ) < K := by exact_mod_cast k2.trans hK2
  have P := H.wts K (k2.trans hK2)
  have ms := h.contScr.continuous.measurable
  have d := D (S / K) (by positivity) (hK₃ K ((le_max_right _ _).trans hK)) K (p K) (by rw [mul_div_cancel₀ _ K0.ne']) P
    ((W K hK2).trans (win_le P.nn _ _ _)) sg hsg.meas hsg.bd a a1 a2
  haveI := prob_tl (E := E) P
  haveI := markov_Vk ms hsg.meas a (S / K) P
  obtain ⟨Gd, mG, pG, hG⟩ := F T T0 TS.le (S / K) (p K) K g P.nn (W K hK2)
  obtain ⟨η, η1, η2⟩ := dob' (Trj E) (tl (p K) K) T (Xt L sg a (S / K)) Gd T0 (by linarith) (meas_Xt ms hsg.meas a (S / K)) mG pG
    fun ω hω => hG ω hω sg hsg a (by linarith) a2 r
  exact ⟨d, e _ _ d ⟨η, η1, fun z hz => η2 z (hr z hz)⟩⟩

/-! ### Exact trajectories with a random length -/

/-- The kernel of the chain with exact trajectories whose length has the law `ν`. -/
noncomputable def Pv (L : E → ℝ) (ν : Measure ℝ) : Kernel E E := ker ((unif E).prod ν) fun q : E × (Dir E × ℝ) => (fl L q.2.2 (q.1, q.2.1)).1

omit [Nontrivial E] in
theorem cont_Pv (h : Tame L m b M Γ γ) : Continuous fun q : E × (Dir E × ℝ) => (fl L q.2.2 (q.1, q.2.1)).1 :=
  continuous_fst.comp ((continuous_flow (fld_lip h)).comp (f := fun q : E × (Dir E × ℝ) => (q.2.2, ((q.1, q.2.1) : Phase E))) (by fun_prop))

omit [Nontrivial E] in
theorem meas_Pv (h : Tame L m b M Γ γ) : Measurable fun q : E × (Dir E × ℝ) => (fl L q.2.2 (q.1, q.2.1)).1 := (cont_Pv h).measurable

theorem markov_Pv (h : Tame L m b M Γ γ) (ν : Measure ℝ) [IsProbabilityMeasure ν] : IsMarkovKernel (Pv L ν) := markov_ker (meas_Pv h)

/-- The kernel is the mean of the kernels of the lengths `T`. -/
theorem lint_Pv (h : Tame L m b M Γ γ) (ν : Measure ℝ) [IsProbabilityMeasure ν] {f : E → ℝ≥0∞} (hf : Measurable f) (x : E) :
    ∫⁻ y, f y ∂Pv L ν x = ∫⁻ T, ∫⁻ y, f y ∂Pk L T x ∂ν := by
  have m1 : Measurable fun θ : Dir E × ℝ => f (fl L θ.2 (x, θ.1)).1 := hf.comp ((meas_Pv h).comp (f := fun θ : Dir E × ℝ => (x, θ)) measurable_prodMk_left)
  rw [Pv, lintegral_ker (meas_Pv h) hf]
  refine (lintegral_prod_symm _ m1.aemeasurable).trans (lintegral_congr fun T => ?_)
  rw [Pk, lintegral_ker (meas_fend h T) hf]; rfl

/-- The target is stationary for every law of the length. -/
theorem stat_Pv (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (ν : Measure ℝ) [IsProbabilityMeasure ν] : Pv L ν ∘ₘ pos L = pos L := by
  haveI := h.prob
  haveI := markov_Pv h ν
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_bind (Pv L ν).measurable.aemeasurable hf.aemeasurable]
  simp only [lint_Pv h ν hf]
  have e : ∀ x T, ∫⁻ y, f y ∂Pk L T x = ∫⁻ u, f (fl L T (x, u)).1 ∂unif E := fun x T => by rw [Pk, lintegral_ker (meas_fend h T) hf]; rfl
  have m1 : Measurable fun r : (E × ℝ) × Dir E => f (fl L r.1.2 (r.1.1, r.2)).1 :=
    hf.comp ((meas_Pv h).comp (f := fun r : (E × ℝ) × Dir E => (r.1.1, (r.2, r.1.2))) (by fun_prop))
  have m2 : Measurable fun r : E × ℝ => ∫⁻ y, f y ∂Pk L r.2 r.1 := by
    simp only [e]; exact m1.lintegral_prod_right'
  rw [lintegral_lintegral_swap m2.aemeasurable]
  have s : ∀ T, ∫⁻ x, ∫⁻ y, f y ∂Pk L T x ∂pos L = ∫⁻ y, f y ∂pos L := fun T => by
    haveI := markov_Pk h T
    conv_rhs => rw [← stat_flow h hD T]
    rw [Measure.lintegral_bind (Pk L T).measurable.aemeasurable hf.aemeasurable]
  simp only [s, lintegral_const, measure_univ, mul_one]

/-- The mean of the weight at the end of an exact trajectory, for all lengths in `[0, S]`. -/
theorem mean_flow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {lam s : ℝ} (S0 : 0 < S) (l0 : 0 < lam) (s0 : 0 < s) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ ζ : ℝ, 0 < ζ → ∃ K₁ : ℝ, 0 < K₁ ∧ ∀ T, 0 ≤ T → T ≤ S → ∀ x : E,
      ∫⁻ y, ENNReal.ofReal (wt lam y) ∂Pk L T x ≤ ENNReal.ofReal ((1 + ζ) * wt lam x + K₁) ∧
        (s ≤ T → ∫⁻ y, ENNReal.ofReal (wt lam y) ∂Pk L T x ≤ ENNReal.ofReal ((θ + ζ) * wt lam x + K₁)) := by
  obtain ⟨θ, θ0, θ1, H⟩ := mean_len h hD S0 (sb := 0) le_rfl l0 s0
  refine ⟨θ, θ0, θ1, fun ζ ζ0 => ?_⟩
  obtain ⟨K₁, t₀, k1, t00, H⟩ := H ζ ζ0
  refine ⟨K₁, k1, fun T T0 hT x => ?_⟩
  have mw : Measurable fun y : E => ENNReal.ofReal (wt lam y) := (meas_wt lam).ennreal_ofReal
  rcases T0.eq_or_lt with rfl | Tp
  · have e : ∫⁻ y, ENNReal.ofReal (wt lam y) ∂Pk L 0 x = ENNReal.ofReal (wt lam x) := by
      rw [Pk, lintegral_ker (meas_fend h 0) mw]
      simp only [fend, flow_zero (fld_lip h), lintegral_const, measure_univ, mul_one]
    refine ⟨?_, fun hs => absurd hs (not_le.mpr s0)⟩
    rw [e]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_nonneg ζ0.le (wt_pos lam x).le
    linarith
  · have mc : ∀ K, Measurable (cF L (DKD 1) T K) := fun K => (meas_wend h (DKD 1) T K).1.fst
    have mK : ∀ K, Measurable fun u : Dir E => ENNReal.ofReal (wt lam (cF L (DKD 1) T K (x, u))) := fun K => mw.comp ((mc K).comp measurable_prodMk_left)
    have eK : ∀ K : ℕ, ∫⁻ y, ENNReal.ofReal (wt lam y) ∂Sk L (fun _ => 0) 1 (T / K) K x = ∫⁻ u, ENNReal.ofReal (wt lam (cF L (DKD 1) T K (x, u))) ∂unif E := fun K => by
      have e : Sk L (fun _ => 0) 1 (T / K) K = ker ((unif E).prod (noise E K)) (nF (scr L) (fun _ => 0) 1 (DKD 1) T K) := by rw [Sk, nF, DKD_scale (T / K)]
      rw [e, lintegral_ker (meas_nF h.contScr.continuous.measurable measurable_const 1 (DKD 1) T K) mw]
      simp only [nF_clean]
      exact lint_fst (mK K)
    have lim : ∀ u : Dir E, Tendsto (fun K : ℕ => ENNReal.ofReal (wt lam (cF L (DKD 1) T K (x, u)))) atTop
        (𝓝 (ENNReal.ofReal (wt lam (fend (fld (scr L)) T (x, u))))) := fun u => by
      have c : Continuous fun y : E => ENNReal.ofReal (wt lam y) := by
        refine ENNReal.continuous_ofReal.comp ?_
        unfold wt; fun_prop
      exact (c.tendsto _).comp ((continuous_fst.tendsto _).comp (wend_tendsto h DKD_sums.1 DKD_sums.2 Tp (x, u)))
    have fatou : ∀ c : ℝ≥0∞, (∀ᶠ K : ℕ in atTop, ∫⁻ y, ENNReal.ofReal (wt lam y) ∂Sk L (fun _ => 0) 1 (T / K) K x ≤ c) → ∫⁻ y, ENNReal.ofReal (wt lam y) ∂Pk L T x ≤ c :=
      fun c hc => by
      rw [Pk, lintegral_ker (meas_fend h T) mw]
      calc ∫⁻ u, ENNReal.ofReal (wt lam (fend (fld (scr L)) T (x, u))) ∂unif E
          = ∫⁻ u, liminf (fun K : ℕ => ENNReal.ofReal (wt lam (cF L (DKD 1) T K (x, u)))) atTop ∂unif E := lintegral_congr fun u => (lim u).liminf_eq.symm
        _ ≤ liminf (fun K : ℕ => ∫⁻ u, ENNReal.ofReal (wt lam (cF L (DKD 1) T K (x, u))) ∂unif E) atTop := lintegral_liminf_le mK
        _ ≤ _ := by
            refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
            filter_upwards [hc] with K hK
            rwa [eK] at hK
    have ev : ∀ᶠ K : ℕ in atTop, 0 < T / K ∧ T / K ≤ t₀ ∧ (K : ℝ) * (T / K) = T := by
      filter_upwards [(step_tendsto (S := T)).eventually (ge_mem_nhds t00), eventually_gt_atTop 0] with K h1 h2
      have K0 : (0 : ℝ) < K := by exact_mod_cast h2
      exact ⟨by positivity, h1, mul_div_cancel₀ _ K0.ne'⟩
    refine ⟨fatou _ ?_, fun hs => fatou _ ?_⟩
    · filter_upwards [ev] with K hK
      exact (H (T / K) hK.1 hK.2.1 (fun _ => 0) measurable_const (fun _ => by simp) 1 (by norm_num) (by norm_num) K (by rw [hK.2.2]; exact hT) x).1
    · filter_upwards [ev] with K hK
      exact (H (T / K) hK.1 hK.2.1 (fun _ => 0) measurable_const (fun _ => by simp) 1 (by norm_num) (by norm_num) K (by rw [hK.2.2]; exact hT) x).2 (by rw [hK.2.2]; exact hs)

/-- The drift condition for exact trajectories with a random length. -/
theorem drift_Pv (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {lam s g : ℝ} (S0 : 0 < S) (l0 : 0 < lam) (s0 : 0 < s) (g0 : 0 < g) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S) (hg : ENNReal.ofReal g ≤ ν (Ici s)) :
    ∃ q K₁ : ℝ, 0 ≤ q ∧ q < 1 ∧ 0 < K₁ ∧ Drift (Pv L ν) (wt lam) q K₁ := by
  obtain ⟨θ, θ0, θ1, H⟩ := mean_flow h hD S0 l0 s0
  obtain ⟨w, hw⟩ : ∃ w, w = ν.real (Ici s) := ⟨_, rfl⟩
  have gw : g ≤ w := by rw [hw]; exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hg
  have w1 : w ≤ 1 := by rw [hw]; exact measureReal_le_one
  have w0 : 0 < w := g0.trans_le gw
  have a0 : 0 < (1 - θ) * w := mul_pos (by linarith) w0
  have a1 : (1 - θ) * w ≤ 1 := by nlinarith
  obtain ⟨K₁, k1, H⟩ := H ((1 - θ) * w / 2) (by positivity)
  refine ⟨1 - (1 - θ) * w / 2, K₁, by linarith, by linarith, k1, meas_wt lam, one_le_wt l0.le, by linarith, by linarith, k1, fun x => ?_⟩
  have v0 := (wt_pos lam x).le
  rw [lint_Pv h ν (meas_wt lam).ennreal_ofReal, ← lintegral_add_compl _ (measurableSet_Ici (a := s))]
  have b1 : ∫⁻ T in Ici s, ∫⁻ y, ENNReal.ofReal (wt lam y) ∂Pk L T x ∂ν ≤ ENNReal.ofReal ((θ + (1 - θ) * w / 2) * wt lam x + K₁) * ν (Ici s) := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae supp, ae_restrict_mem measurableSet_Ici] with T h1 h2
    exact (H T h1.1 h1.2 x).2 h2
  have b2 : ∫⁻ T in (Ici s)ᶜ, ∫⁻ y, ENNReal.ofReal (wt lam y) ∂Pk L T x ∂ν ≤ ENNReal.ofReal ((1 + (1 - θ) * w / 2) * wt lam x + K₁) * ν (Ici s)ᶜ := by
    rw [← setLIntegral_const]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_of_ae supp] with T h1
    exact (H T h1.1 h1.2 x).1
  refine (add_le_add b1 b2).trans ?_
  have m1 : ν (Ici s) = ENNReal.ofReal w := by rw [hw, ofReal_measureReal]
  have m2 : ν (Ici s)ᶜ = ENNReal.ofReal (1 - w) := by
    rw [prob_compl_eq_one_sub measurableSet_Ici, m1, ← ENNReal.ofReal_one, ENNReal.ofReal_sub _ w0.le]
  have n1 : 0 ≤ (θ + (1 - θ) * w / 2) * wt lam x + K₁ := by positivity
  have n2 : 0 ≤ (1 + (1 - θ) * w / 2) * wt lam x + K₁ := by positivity
  rw [m1, m2, ← ENNReal.ofReal_mul n1, ← ENNReal.ofReal_mul n2, ← ENNReal.ofReal_add (mul_nonneg n1 w0.le) (mul_nonneg n2 (by linarith))]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **The chain with exact trajectories of a random length** is geometrically ergodic for every regular target and every bound `S` of the lengths, and the target is
its stationary law. -/
theorem erg_Pv (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) (H : Len S p ν) :
    ∃ q K₁ C ρ M' : ℝ, Drift (Pv L ν) (wt lam) q K₁ ∧ Erg (Pv L ν) (wt lam) C ρ M' (pos L) := by
  haveI := h.prob
  haveI := H.prob
  haveI := markov_Pv h ν
  obtain ⟨κ, κ0, κ8, dob⟩ := doeblin_noise (E := E) hD
  obtain ⟨S₀, μ, δ, S0', S1, μ0, δ0, F⟩ := flow_win h hD κ0 κ8
  obtain ⟨T, g, T0, TS, g0, g1, hg, -⟩ := H.window S0' (show 0 < κ / 4 by positivity)
  obtain ⟨q, K₁, q0, q1, k1, D⟩ := drift_Pv h hD S0 l0 T0 g0 ν H.supp (hg.trans (measure_mono Icc_subset_Ici_self))
  obtain ⟨R, r, hR, r2, hr⟩ := radius (E := E) q1 k1 l0
  obtain ⟨n, ε, n1, ε0, dob'⟩ := dob r (μ * T) δ g (by linarith) (by positivity) δ0 g0
  obtain ⟨C, ρ, e⟩ := erg_of (X := E) q0 q1 k1 ε0 n1 hR
  have mu : Measurable (ULift.up.{u} : ℝ → ULift.{u} ℝ) := measurable_up
  have md : Measurable (ULift.down : ULift.{u} ℝ → ℝ) := measurable_down
  haveI : IsProbabilityMeasure (ν.map (ULift.up.{u} : ℝ → ULift.{u} ℝ)) := ⟨by rw [Measure.map_apply mu MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have mX : Measurable fun q : E × (Dir E × ULift.{u} ℝ) => (fl L q.2.2.down (q.1, q.2.1)).1 :=
    (meas_Pv h).comp (f := fun q : E × (Dir E × ULift.{u} ℝ) => (q.1, (q.2.1, q.2.2.down)))
      (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (md.comp (measurable_snd.comp measurable_snd))))
  have ek : Pv L ν = kn (ν.map (ULift.up.{u} : ℝ → ULift.{u} ℝ)) fun ω x u => (fl L ω.down (x, u)).1 := by
    ext1 x
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have m1 : Measurable fun r : ULift.{u} ℝ × Dir E => f (fl L r.1.down (x, r.2)).1 :=
      hf.comp (mX.comp (f := fun r : ULift.{u} ℝ × Dir E => (x, (r.2, r.1))) (by fun_prop))
    rw [lint_Pv h ν hf, kn_lint mX hf, lintegral_map m1.lintegral_prod_right' mu]
    refine lintegral_congr fun T => ?_
    rw [Pk, lintegral_ker (meas_fend h T) hf]; rfl
  obtain ⟨η, η1, η2⟩ := dob' (ULift.{u} ℝ) (ν.map ULift.up) T (fun ω x u => (fl L ω.down (x, u)).1) (ULift.down ⁻¹' Icc T ((1 + κ / 4) * T)) T0 (by linarith) mX
    (md measurableSet_Icc) (by rw [Measure.map_apply mu (md measurableSet_Icc)]; exact hg) fun ω hω => F T T0 TS.le ω.down hω.1 hω.2 r
  rw [← ek] at η2
  obtain ⟨μ₀, E₀⟩ := e (Pv L ν) _ D ⟨η, η1, fun z hz => η2 z (hr z hz)⟩
  have : pos L = μ₀ := E₀.uniq _ h.prob (stat_Pv h hD ν)
  rw [← this] at E₀
  exact ⟨q, K₁, C, ρ, _, D, E₀⟩

end RTS.VaryErg
