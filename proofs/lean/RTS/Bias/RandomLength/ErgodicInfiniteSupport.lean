import RTS.Bias.RandomLength.NoisyNearClean
import RTS.Bias.RandomLength.RandomLengthErgodic

/-!
# Uniform geometric ergodicity when the support of the length is infinite (paper: `prop:random-length`(i))

* `Law S p ν`: laws of the number of steps `k ≤ K` whose lengths `k S / K` converge weakly to a law `ν` on `[0, S]`.
* `two_points`: an infinite support contains two lengths `t₂ < t₁` with an arbitrarily small difference.
* `erg_two`: the chains with random numbers of steps and noise are geometrically ergodic, with constants that do not depend on the number `K`, on the noise level in the class
  `Lev2` and on the factor of the score. A trajectory of a length near `t₁` and a second one of a length near `t₂` that starts almost in the opposite direction act like one short trajectory of
  the length `t₁ - t₂`.
* `erg_two_flow`: the same for the chain with exact trajectories.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped ENNReal RealInnerProductSpace NNReal

namespace RTS.ZigErg

open Sampler FlowMap FlowSteps ShadowThm ShadowDensity BiasHarris BiasAbstract BiasKernel BiasMain BiasTame BiasSource BiasPath BiasRun BiasDrift BiasRadial BiasErgodic BiasGauss
  BiasPot GapErg GapSteer GapNoise GapNoisePath GapNoiseDoeblin VaryMix VaryShort VaryDrift VaryErg ZigRev ZigSec ZigLan ZigNoise

universe u

/-! ### Laws of the number of steps -/

/-- **Laws of the number of steps.** For at most `K` steps, `k` steps have the probability `p K k`. The laws of the lengths `k S / K` converge weakly to the law `ν` on `[0, S]`. -/
structure Law (S : ℝ) (p : ℕ → ℕ → ℝ) (ν : Measure ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  supp : ∀ᵐ T ∂ν, T ∈ Icc 0 S
  wts : ∀ K, 1 ≤ K → Wts (p K) K
  conv : ∀ G : ℝ → ℝ, Continuous G → Tendsto (fun K : ℕ => ∑ k ∈ Finset.range (K + 1), p K k * G (k * (S / K))) atTop (𝓝 (∫ T, G T ∂ν))

theorem Law.of_len {S : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ} (H : Len S p ν) : Law S p ν := ⟨H.prob, H.supp, H.wts, H.conv⟩

/-- The numbers `k ≤ K` of steps of size `t` with a length between `a` and `b`. -/
noncomputable def wd (t a b : ℝ) (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter fun k => a ≤ k * t ∧ k * t ≤ b

section law

variable {S : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

theorem Law.sub (H : Law S p ν) : ν.support ⊆ Icc 0 S := support_subset_of_isClosed isClosed_Icc H.supp

/-- **Two lengths of the support with a small difference.** -/
theorem two_points (H : Law S p ν) (inf : ν.support.Infinite) {ε : ℝ} (ε0 : 0 < ε) : ∃ t₂ t₁ : ℝ, t₂ ∈ ν.support ∧ t₁ ∈ ν.support ∧ 0 ≤ t₂ ∧ t₂ < t₁ ∧ t₁ - t₂ < ε := by
  have mp : MapsTo (fun t : ℝ => ⌊t / ε⌋) ν.support (Icc 0 ⌊S / ε⌋) := fun t ht => by
    obtain ⟨h1, h2⟩ := H.sub ht
    exact ⟨Int.floor_nonneg.mpr (by positivity), Int.floor_le_floor (by gcongr)⟩
  obtain ⟨x, hx, y, hy, hne, he⟩ := inf.exists_ne_map_eq_of_mapsTo mp (finite_Icc _ _)
  have d := Int.abs_sub_lt_one_of_floor_eq_floor he
  rw [← sub_div, abs_div, abs_of_pos ε0, div_lt_one ε0] at d
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨x, y, hx, hy, (H.sub hx).1, h, by rw [abs_sub_comm] at d; exact (le_abs_self _).trans_lt d⟩
  · exact ⟨y, x, hy, hx, (H.sub hy).1, h, (le_abs_self _).trans_lt d⟩

/-- **The lengths near a point of the support** have a probability that is bounded below, for all large `K` and for the limit law. -/
theorem Law.near (H : Law S p ν) {t₀ η : ℝ} (ht : t₀ ∈ ν.support) (η0 : 0 < η) : ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ ENNReal.ofReal g ≤ ν (Icc (t₀ - η) (t₀ + η)) ∧
    ∃ K₀ : ℕ, 1 ≤ K₀ ∧ ∀ K ≥ K₀, g ≤ ∑ k ∈ wd (S / K) (t₀ - η) (t₀ + η) K, p K k := by
  haveI := H.prob
  obtain ⟨a, ha⟩ : ∃ a, a = t₀ - η := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = t₀ + η := ⟨_, rfl⟩
  have pI : 0 < ν (Ioo a b) := (mem_support_iff_forall t₀).mp ht _ (Ioo_mem_nhds (by linarith) (by linarith))
  rw [← ha, ← hb]
  let G : ℝ → ℝ := fun t => max 0 (min 1 ((t - a) * (b - t)))
  have cG : Continuous G := by fun_prop
  have G0 : ∀ t, 0 ≤ G t := fun t => le_max_left _ _
  have G1 : ∀ t, G t ≤ 1 := fun t => max_le zero_le_one (min_le_left _ _)
  have Gs : ∀ t, ¬ (a ≤ t ∧ t ≤ b) → G t = 0 := fun t ht => by
    refine max_eq_left ((min_le_right _ _).trans ?_)
    rcases not_and_or.mp ht with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have iG : Integrable G ν := (integrable_const (1 : ℝ)).mono' cG.aestronglyMeasurable (.of_forall fun t => by rw [Real.norm_of_nonneg (G0 t)]; exact G1 t)
  have posG : 0 < ∫ t, G t ∂ν := by
    rw [integral_pos_iff_support_of_nonneg G0 iG]
    refine pI.trans_le (measure_mono fun t ht => ?_)
    exact (lt_max_of_lt_right (lt_min one_pos (mul_pos (by linarith [ht.1]) (by linarith [ht.2])))).ne'
  have leG : ∫ t, G t ∂ν ≤ ν.real (Icc a b) := by
    rw [← integral_indicator_one measurableSet_Icc]
    refine integral_mono iG ((integrable_const (1 : ℝ)).indicator measurableSet_Icc) fun t => ?_
    by_cases ht : t ∈ Icc a b
    · rw [indicator_of_mem ht]; exact G1 t
    · rw [indicator_of_notMem ht, Gs t ht]
  have le1 : ∫ t, G t ∂ν ≤ 1 := leG.trans measureReal_le_one
  have ev := (H.conv G cG).eventually (lt_mem_nhds (show (∫ t, G t ∂ν) / 2 < ∫ t, G t ∂ν by linarith))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ev
  refine ⟨(∫ t, G t ∂ν) / 2, by linarith, by linarith, ?_, max 1 K₀, le_max_left _ _, fun K hK => ?_⟩
  · rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  · refine (hK₀ K ((le_max_right _ _).trans hK)).le.trans ?_
    have W := H.wts K ((le_max_left _ _).trans hK)
    rw [wd, Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hk
    · exact mul_le_of_le_one_right (W.nn k) (G1 _)
    · rw [Gs _ hk, mul_zero]

theorem wd_le {p : ℕ → ℝ} {K : ℕ} (p0 : ∀ k, 0 ≤ p k) (t a b : ℝ) :
    ∑ k ∈ wd t a b K, p k ≤ ∑ k ∈ (Finset.range (K + 1)).filter (fun k : ℕ => a ≤ k * t), p k :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨h1, h2.1⟩) fun k _ _ => p0 k

end law

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- An event for the number of steps and the noise vectors, from events for every number of steps in a finite set. -/
theorem tl_low {p : ℕ → ℝ} {K : ℕ} {W : Finset ℕ} (hW : W ⊆ Finset.range (K + 1)) {g c : ℝ} (p0 : ∀ k, 0 ≤ p k) (c0 : 0 ≤ c) (hg : g ≤ ∑ k ∈ W, p k)
    {G : (k : ℕ) → Set (Fin k → E)} (mG : ∀ k ∈ W, MeasurableSet (G k)) (pG : ∀ k ∈ W, ENNReal.ofReal c ≤ noise E k (G k)) :
    MeasurableSet {ω : Trj E | ω.1 ∈ W ∧ ω.2 ∈ G ω.1} ∧ ENNReal.ofReal (g * c) ≤ tl p K {ω : Trj E | ω.1 ∈ W ∧ ω.2 ∈ G ω.1} := by
  classical
  let Gd : Set (Trj E) := {ω | ω.1 ∈ W ∧ ω.2 ∈ G ω.1}
  have sec : ∀ k ∈ W, (fun ω : Fin k → E => (⟨k, ω⟩ : Trj E)) ⁻¹' Gd = G k := fun k hk => by
    ext ω; exact ⟨fun hω => hω.2, fun hω => ⟨hk, hω⟩⟩
  have mGd : MeasurableSet Gd := meas_set.mpr fun k => by
    by_cases hk : k ∈ W
    · have := mG k hk
      rwa [← sec k hk] at this
    · have e : (fun ω : Fin k → E => (⟨k, ω⟩ : Trj E)) ⁻¹' Gd = ∅ := eq_empty_of_forall_notMem fun ω hω => hk hω.1
      have := MeasurableSet.empty (α := Fin k → E)
      rwa [← e] at this
  refine ⟨mGd, ?_⟩
  change ENNReal.ofReal (g * c) ≤ tl p K Gd
  rw [← lintegral_indicator_one mGd, lint_tl p K (measurable_one.indicator mGd)]
  have low : ∀ k ∈ W, ENNReal.ofReal (p k) * ENNReal.ofReal c ≤ ENNReal.ofReal (p k) * ∫⁻ ω, Gd.indicator 1 (⟨k, ω⟩ : Trj E) ∂noise E k := fun k hk => by
    refine mul_le_mul' le_rfl ((pG k hk).trans (le_of_eq ?_))
    have e : (fun ω : Fin k → E => Gd.indicator (1 : Trj E → ℝ≥0∞) ⟨k, ω⟩) = (G k).indicator 1 := by
      rw [← sec k hk]; rfl
    rw [e, lintegral_indicator_one (mG k hk)]
  calc ENNReal.ofReal (g * c) ≤ ENNReal.ofReal (∑ k ∈ W, p k * c) := by
        rw [← Finset.sum_mul]; exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hg c0)
    _ = ∑ k ∈ W, ENNReal.ofReal (p k) * ENNReal.ofReal c := by
        rw [ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (p0 k) c0]
        exact Finset.sum_congr rfl fun k _ => ENNReal.ofReal_mul (p0 k)
    _ ≤ ∑ k ∈ W, ENNReal.ofReal (p k) * ∫⁻ ω, Gd.indicator 1 (⟨k, ω⟩ : Trj E) ∂noise E k := Finset.sum_le_sum low
    _ ≤ _ := Finset.sum_le_sum_of_subset hW

variable [Nontrivial E] {L : E → ℝ} {m b M Γ γ : ℝ} {S : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

/-- The end of a trajectory with a random number of steps, in phase space. -/
noncomputable def Yt (L : E → ℝ) (sg : E → ℝ) (a t : ℝ) (ω : Trj E) (z : Phase E) : Phase E := Fn L sg a t ω.2 z

omit [Nontrivial E] in
theorem meas_Yt (h : Tame L m b M Γ γ) {sg : E → ℝ} (mg : Measurable sg) (a t : ℝ) : Measurable fun q : Phase E × Trj E => Yt L sg a t q.2 q.1 :=
  meas_sig fun k => meas_Fn h mg a t k

/-- The two lengths of the support, and the reference length. -/
theorem gap {κ d : ℝ} (κ0 : 0 < κ) (κ8 : κ ≤ 1 / 8) (d0 : 0 < d) : 0 < κ * d / 64 ∧ 0 < d - 2 * (κ * d / 64) ∧ d + 2 * (κ * d / 64) ≤ 2 * d ∧ κ * d / 64 < d ∧
    d + 2 * (κ * d / 64) ≤ (1 + κ / 2 / 4) * (d - 2 * (κ * d / 64)) := by
  have h1 : 0 < κ * d := by positivity
  have h2 : κ * d ≤ 1 / 8 * d := by gcongr
  have h3 : κ * (κ * d) ≤ 1 / 8 * (κ * d) := by gcongr
  exact ⟨by positivity, by linarith, by linarith, by linarith, by linarith⟩

/-- **Geometric ergodicity for random lengths whose limit law has an infinite support**, every bound `S` of the lengths. The constants do not depend on the number `K`, on the
admissible noise level and on the factor `a ∈ [1/2, 2]` of the scores. -/
theorem erg_two (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {sb Ls Gs lam : ℝ} (S0 : 0 < S) (sb0 : 0 ≤ sb) (Ls0 : 0 ≤ Ls) (Gs0 : 0 ≤ Gs) (l0 : 0 < lam)
    (H : Law S p ν) (inf : ν.support.Infinite) :
    ∃ q K₁ C ρ M' : ℝ, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ sg : E → ℝ, Lev2 sg sb Ls Gs → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 2 →
      Drift (Vk L sg a (S / K) (p K) K) (wt lam) q K₁ ∧ ∃ μ, Erg (Vk L sg a (S / K) (p K) K) (wt lam) C ρ M' μ := by
  classical
  obtain ⟨κ, κ0, κ8, dob⟩ := doeblin_zig (E := E) hD
  obtain ⟨S₀, μ, δc, S0', S1, μ0, δc0, F⟩ := noisy_short h hD pos_DKD DKD_sums.1 sb0 Ls0 (N := 0) le_rfl (show 0 < κ / 2 / 4 by positivity)
  -- two lengths of the support
  obtain ⟨t₂, t₁, s2, s1, t20, t21, tS⟩ := two_points H inf (show 0 < S₀ / 2 by positivity)
  obtain ⟨d, hd⟩ : ∃ d, d = t₁ - t₂ := ⟨_, rfl⟩
  have d0 : 0 < d := by linarith
  obtain ⟨e1, e2, e3, e4, e5⟩ := gap κ0 κ8 d0
  obtain ⟨η, hη⟩ : ∃ η, η = κ * d / 64 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = d - 2 * η := ⟨_, rfl⟩
  rw [← hη] at e1 e2 e3 e4 e5
  rw [← hT] at e2 e5
  obtain ⟨g₁, g10, g11, -, K₁', k1', W₁⟩ := H.near s1 e1
  obtain ⟨g₂, g20, g21, -, K₂', k2', W₂⟩ := H.near s2 e1
  -- the drift, the radius, the comparison with the clean trajectories
  obtain ⟨q, K₁, tt, q0, q1, k1, tt0, D⟩ := drift_Vk h hD S0 sb0 l0 (s := t₁ - η) (by linarith) g10 g11
  obtain ⟨R, r, hR, r2, hr⟩ := radius (E := E) q1 k1 l0
  obtain ⟨C, C1, HC, HN⟩ := good_steps h hD (R := max (4 * T) r + 1 + S) (S := S) (by have := le_max_right (4 * T) r; linarith) S0.le sb0 Ls0 Gs0
  obtain ⟨η', hη'⟩ : ∃ η', η' = min μ (1 / 2) * T := ⟨_, rfl⟩
  have η'0 : 0 < η' := by rw [hη']; positivity
  obtain ⟨δ, δ0, δ1, HP⟩ := pair_short (E := E) (r := r) (l := S) κ0 κ8 e2 η'0 C1
  obtain ⟨K₃, k3, HN⟩ := HN δ δ0
  obtain ⟨n, ε, n1, ε0, dob'⟩ := dob r (min (η' / 2) (T / 2)) (min (min δc (1 / 16)) (1 / 16)) (g₁ * (1 / 4) * (g₂ * (1 / 4))) δ (by linarith) (by positivity) (by positivity)
    (by positivity) δ0 (by linarith)
  obtain ⟨C', ρ, e⟩ := erg_of (X := E) q0 q1 k1 ε0 (show 1 ≤ 2 * n by omega) hR
  obtain ⟨K₄, hK₄⟩ := eventually_atTop.mp ((step_tendsto (S := S)).eventually (ge_mem_nhds tt0))
  refine ⟨q, K₁, C', ρ, K₁ / (1 - q), max (max K₁' K₂') (max K₃ K₄), fun K hK sg hsg a a1 a2 => ?_⟩
  have hK1 : K₁' ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK2 : K₂' ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK3 : K₃ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK4 : K₄ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have K0 : (0 : ℝ) < K := by exact_mod_cast k1'.trans hK1
  have P := H.wts K (k1'.trans hK1)
  have a0 : 0 ≤ a := by linarith
  have ms := h.contScr.continuous.measurable
  obtain ⟨t, ht⟩ : ∃ t, t = S / K := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; positivity
  have Kt : K * t = S := by rw [ht, mul_div_cancel₀ _ K0.ne']
  have W₁ := W₁ K hK1
  have W₂ := W₂ K hK2
  have HN := HN K hK3 sg hsg a a0 a2
  rw [← ht] at W₁ W₂ HN
  have dr := D t t0 (by rw [ht]; exact hK₄ K hK4) K (p K) Kt.le P (W₁.trans (wd_le P.nn _ _ _)) sg hsg.lev.meas hsg.lev.bd a a1 a2
  rw [← ht]
  haveI := prob_tl (E := E) P
  haveI := markov_Vk ms hsg.lev.meas a t P
  have kS : ∀ {k : ℕ}, k ≤ K → k * t ≤ S := fun {k} hk => by
    have : (k : ℝ) ≤ K := by exact_mod_cast hk
    rw [← Kt]; exact mul_le_mul_of_nonneg_right this t0.le
  -- the good events, also for zero steps
  have ev : ∀ k ≤ K, ∃ Gd : Set (Fin k → E), MeasurableSet Gd ∧ ENNReal.ofReal (1 / 4) ≤ noise E k Gd ∧ ∀ ω ∈ Gd, Reg (Fn L sg a t ω) (max (4 * T) r + 1 + S) C ∧
      ∀ z : Phase E, ‖z.1‖ ≤ max (4 * T) r + 1 + S → ‖(Fn L sg a t ω z).1 - (Fn L sg a t (fun _ : Fin k => 0) z).1‖ +
        ‖((Fn L sg a t ω z).2 : E) - (Fn L sg a t (fun _ : Fin k => 0) z).2‖ ≤ δ := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · refine ⟨univ, MeasurableSet.univ, ?_, fun ω _ => ?_⟩
      · rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
      · have : ω = fun _ => 0 := Subsingleton.elim _ _
        rw [this]
        exact ⟨HC sg hsg a a0 a2 t t0.le 0 (kS hk), fun z _ => by simp only [sub_self, norm_zero, add_zero]; exact δ0.le⟩
    · exact HN k k0 hk
  choose! G mG pG hG using ev
  have wk : ∀ {a' b' : ℝ} {k : ℕ}, k ∈ wd t a' b' K → k ≤ K ∧ a' ≤ k * t ∧ k * t ≤ b' := fun {a' b' k} hk => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hk
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp h1), h2⟩
  obtain ⟨m1, l1⟩ := tl_low (W := wd t (t₁ - η) (t₁ + η) K) (c := 1 / 4) (Finset.filter_subset _ _) P.nn (by norm_num) W₁ (G := G) (fun k hk => mG k (wk hk).1) (fun k hk => pG k (wk hk).1)
  obtain ⟨m2, l2⟩ := tl_low (W := wd t (t₂ - η) (t₂ + η) K) (c := 1 / 4) (Finset.filter_subset _ _) P.nn (by norm_num) W₂ (G := G) (fun k hk => mG k (wk hk).1) (fun k hk => pG k (wk hk).1)
  have T1 : T ≤ 1 := by linarith
  obtain ⟨ζ, ζ1, ζ2⟩ := dob' (Trj E) (tl (p K) K) T (Yt L sg a t) _ e2 (by linarith) (meas_Yt h hsg.lev.meas a t) (m1.prod m2)
    (by rw [Measure.prod_prod, ENNReal.ofReal_mul (by positivity)]; exact mul_le_mul' l1 l2) fun ω hω v hv => by
      obtain ⟨⟨k₁, ω₁⟩, ⟨k₂, ω₂⟩⟩ := ω
      obtain ⟨⟨w1, g1⟩, ⟨w2, g2⟩⟩ := hω
      obtain ⟨u1, u2, u3⟩ := wk w1
      obtain ⟨v1, v2, v3⟩ := wk w2
      simp only at u1 u2 u3 v1 v2 v3 g1 g2
      have lt : k₂ < k₁ := by
        have : (k₂ : ℝ) * t < k₁ * t := by linarith
        exact_mod_cast lt_of_mul_lt_mul_right this t0.le
      have mp : 0 < k₁ - k₂ := Nat.sub_pos_of_lt lt
      have mc : ((k₁ - k₂ : ℕ) : ℝ) * t = k₁ * t - k₂ * t := by rw [Nat.cast_sub lt.le, sub_mul]
      have mp' : (0 : ℝ) < (k₁ - k₂ : ℕ) := by exact_mod_cast mp
      have x1 : T ≤ ((k₁ - k₂ : ℕ) : ℝ) * t := by rw [mc]; linarith
      have x2 : ((k₁ - k₂ : ℕ) : ℝ) * t ≤ d + 2 * η := by rw [mc]; linarith
      obtain ⟨b1, b2⟩ := hG k₁ u1 ω₁ g1
      obtain ⟨c1, c2⟩ := hG k₂ v1 ω₂ g2
      have sh := F (((k₁ - k₂ : ℕ) : ℝ) * t) (by linarith) (by linarith) (k₁ - k₂) mp sg hsg.lev a a0 a2 (fun _ => 0) (by simp) r
      have ef : (fun (x : E) (u : Dir E) => nF (scr L) sg a (DKD 1) (((k₁ - k₂ : ℕ) : ℝ) * t) (k₁ - k₂) (x, (u, fun _ => 0))) =
          fun x u => (Fn L sg a t (fun _ : Fin (k₁ - k₂) => 0) (x, u)).1 := by
        funext x u
        rw [nF, mul_div_cancel_left₀ _ mp'.ne', ← DKD_scale]; rfl
      rw [ef] at sh
      have sh' := shift (κ := κ / 2) (by positivity) (by linarith) μ0 e2 x1 (x2.trans e5) sh
      rw [← hη'] at sh'
      exact HP _ _ _ _ _ _ (noisy_pair h hsg.lev.meas S0.le t0.le lt.le (kS u1) b1 c1 (HC sg hsg a a0 a2 t t0.le k₂ (kS v1)) (HC sg hsg a a0 a2 t t0.le (k₁ - k₂) (kS (by omega))) b2 c2) sh' v hv
  exact ⟨dr, e (Vk L sg a t (p K) K) _ dr ⟨ζ, ζ1, fun z hz => ζ2 z (hr z hz)⟩⟩

/-! ### Exact trajectories -/

omit [Nontrivial E] in
/-- Bounds for the first and the second differences of the flow, as limits of the bounds for discrete trajectories. -/
theorem flow_reg (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {R S : ℝ} (R0 : 0 ≤ R) (S0 : 0 ≤ S) : ∃ C, 1 ≤ C ∧ ∀ T, 0 ≤ T → T ≤ S → Reg (fl L T) R C := by
  obtain ⟨C, C1, H⟩ := noisy_reg h hD R0 S0 (N := 0) le_rfl (sb := 0) (Ls := 0) (Gs := 0) le_rfl le_rfl le_rfl
  refine ⟨C, C1, fun T T0 hT => ?_⟩
  rcases T0.eq_or_lt with rfl | Tp
  · have e : fl L 0 = id := by funext z; exact flow_zero (fld_lip h) z
    rw [e]
    exact ⟨fun z z' _ _ => le_mul_of_one_le_left (by positivity) C1, fun lm l0 z₀ z₁ z₂ _ _ _ => le_mul_of_one_le_left (Ph_nonneg l0 _ _ _) C1⟩
  have gf : gn (scr L) (fun _ => 0) 1 (0 : E) = fld (scr L) := by funext x; unfold gn fld; rw [zero_smul, add_zero, one_mul]
  have lim : ∀ z, Tendsto (fun K : ℕ => Fn L (fun _ => 0) 1 (T / K) (fun _ : Fin K => (0 : E)) z) atTop (𝓝 (fl L T z)) := fun z => by
    refine (wend_tendsto h DKD_sums.1 DKD_sums.2 Tp z).congr fun K => ?_
    rw [Fn, run_rep, gf, DKD_scale (T / K)]; rfl
  have ev : ∀ᶠ K : ℕ in atTop, Reg (Fn L (fun _ => 0) 1 (T / K) (fun _ : Fin K => (0 : E))) R C := by
    filter_upwards [eventually_gt_atTop 0] with K hK
    have K0 : (0 : ℝ) < K := by exact_mod_cast hK
    exact H (fun _ => 0) (lev2_const (by simp)) 1 (by norm_num) (by norm_num) (T / K) (by positivity) K (by rw [mul_div_cancel₀ _ K0.ne']; exact hT) _ (by simp)
  have f1 : ∀ z, Tendsto (fun K : ℕ => (Fn L (fun _ => 0) 1 (T / K) (fun _ : Fin K => (0 : E)) z).1) atTop (𝓝 (fl L T z).1) := fun z => (continuous_fst.tendsto _).comp (lim z)
  have f2 : ∀ z, Tendsto (fun K : ℕ => ((Fn L (fun _ => 0) 1 (T / K) (fun _ : Fin K => (0 : E)) z).2 : E)) atTop (𝓝 ((fl L T z).2 : E)) := fun z =>
    ((continuous_subtype_val.comp continuous_snd).tendsto _).comp (lim z)
  refine ⟨fun z z' hz hz' => ?_, fun lm l0 z₀ z₁ z₂ h0 h1 h2 => ?_⟩
  · exact le_of_tendsto (((f1 z).sub (f1 z')).norm.add ((f2 z).sub (f2 z')).norm) (ev.mono fun K hK => hK.lip z z' hz hz')
  · have ddt : ∀ {a b c : ℕ → E} {a' b' c' : E}, Tendsto a atTop (𝓝 a') → Tendsto b atTop (𝓝 b') → Tendsto c atTop (𝓝 c') →
        Tendsto (fun K => ‖ZigSec.dd lm (a K) (b K) (c K)‖) atTop (𝓝 ‖ZigSec.dd lm a' b' c'‖) := fun ha hb hc => ((hc.sub ha).sub ((hb.sub ha).const_smul lm)).norm
    refine le_of_tendsto (((ddt (f1 z₀) (f1 z₁) (f1 z₂)).add (ddt (f2 z₀) (f2 z₁) (f2 z₂))).add
      (((((f1 z₂).sub (f1 z₀)).norm.add ((f2 z₂).sub (f2 z₀)).norm).pow 2).add ((((((f1 z₁).sub (f1 z₀)).norm.add ((f2 z₁).sub (f2 z₀)).norm).pow 2)).const_mul lm)))
      (ev.mono fun K hK => hK.sd lm l0 z₀ z₁ z₂ h0 h1 h2)

omit [Nontrivial E] in
/-- **Two exact trajectories** satisfy the hypotheses `Pair`. -/
theorem flow_pair (h : Tame L m b M Γ γ) {R S C e T₁ T₂ : ℝ} (S0 : 0 ≤ S) (e0 : 0 ≤ e) (T20 : 0 ≤ T₂) (h12 : T₂ ≤ T₁) (h1 : T₁ ≤ S)
    (HC : ∀ T, 0 ≤ T → T ≤ S → Reg (fl L T) (R + S) C) : Pair (fl L T₁) (fl L T₂) (fl L T₁) (fl L T₂) (fl L (T₁ - T₂)) R S C e := by
  have hF := fld_lip h
  have pth : ∀ z, ‖(fl L T₁ z).1 - z.1‖ ≤ S := fun z => (disp_flow hF T₁ z).trans (by rw [abs_of_nonneg (by linarith)]; exact h1)
  refine ⟨measurable_flow_right hF T₁, measurable_flow_right hF T₂, pth, pth, fun lm l0 z₀ z₁ z₂ q0 q1 q2 => ?_, (HC T₂ T20 (by linarith)).sd, fun lm l0 z₀ z₁ z₂ q0 q1 q2 => ?_,
    fun z z' q0 q1 => ?_, fun z _ => by simpa using e0, fun z _ => by simpa using e0, fun z => ?_⟩
  · exact (HC T₁ (by linarith) h1).sd lm l0 z₀ z₁ z₂ (by linarith) (by linarith) (by linarith)
  · exact (HC (T₁ - T₂) (by linarith) (by linarith)).sd lm l0 z₀ z₁ z₂ (by linarith) (by linarith) (by linarith)
  · exact (le_add_of_nonneg_right (norm_nonneg _)).trans ((HC T₂ T20 (by linarith)).lip z z' q0 q1)
  · have e1 : fl L T₁ z = fl L T₂ (fl L (T₁ - T₂) z) := by
      have := flow_add hF (T₁ - T₂) T₂ z
      rwa [sub_add_cancel] at this
    have e2 : fl L T₂ (Sampler.flip (fl L T₂ (fl L (T₁ - T₂) z))) = Sampler.flip (fl L (T₁ - T₂) z) := flow_flip_flow hF T₂ _
    rw [e1, e2]; rfl

/-- **The chain with exact trajectories whose length has a law with an infinite support** is geometrically ergodic for every regular target and every bound `S` of the lengths, and the
target is its stationary law. -/
theorem erg_two_flow (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {lam : ℝ} (S0 : 0 < S) (l0 : 0 < lam) (H : Law S p ν) (inf : ν.support.Infinite) :
    ∃ q K₁ C ρ M' : ℝ, Drift (Pv L ν) (wt lam) q K₁ ∧ Erg (Pv L ν) (wt lam) C ρ M' (pos L) := by
  haveI := h.prob
  haveI := H.prob
  haveI := markov_Pv h ν
  obtain ⟨κ, κ0, κ8, dob⟩ := doeblin_zig (E := E) hD
  obtain ⟨S₀, μ, δc, S0', S1, μ0, δc0, F⟩ := flow_win h hD (show 0 < κ / 2 by positivity) (by linarith)
  obtain ⟨t₂, t₁, s2, s1, t20, t21, tS⟩ := two_points H inf (show 0 < S₀ / 2 by positivity)
  obtain ⟨d, hd⟩ : ∃ d, d = t₁ - t₂ := ⟨_, rfl⟩
  have d0 : 0 < d := by linarith
  obtain ⟨e1, e2, e3, e4, e5⟩ := gap κ0 κ8 d0
  obtain ⟨η, hη⟩ : ∃ η, η = κ * d / 64 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = d - 2 * η := ⟨_, rfl⟩
  rw [← hη] at e1 e2 e3 e4 e5
  rw [← hT] at e2 e5
  obtain ⟨g₁, g10, g11, G₁, -⟩ := H.near s1 e1
  obtain ⟨g₂, g20, g21, G₂, -⟩ := H.near s2 e1
  obtain ⟨q, K₁, q0, q1, k1, D⟩ := drift_Pv h hD S0 l0 (s := t₁ - η) (by linarith) g10 ν H.supp (G₁.trans (measure_mono Icc_subset_Ici_self))
  obtain ⟨R, r, hR, r2, hr⟩ := radius (E := E) q1 k1 l0
  obtain ⟨C, C1, HC⟩ := flow_reg h hD (R := max (4 * T) r + 1 + S) (S := S) (by have := le_max_right (4 * T) r; linarith) S0.le
  have η'0 : 0 < μ * T := by positivity
  obtain ⟨δ, δ0, δ1, HP⟩ := pair_short (E := E) (r := r) (l := S) κ0 κ8 e2 η'0 C1
  obtain ⟨n, ε, n1, ε0, dob'⟩ := dob r (min (μ * T / 2) (T / 2)) (min δc (1 / 16)) (g₁ * g₂) δ (by linarith) (by positivity) (by positivity) (by positivity) δ0 (by linarith)
  obtain ⟨C', ρ, e⟩ := erg_of (X := E) q0 q1 k1 ε0 (show 1 ≤ 2 * n by omega) hR
  have mu : Measurable (ULift.up.{u} : ℝ → ULift.{u} ℝ) := measurable_up
  have md : Measurable (ULift.down : ULift.{u} ℝ → ℝ) := measurable_down
  haveI : IsProbabilityMeasure (ν.map (ULift.up.{u} : ℝ → ULift.{u} ℝ)) := ⟨by rw [Measure.map_apply mu MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let Y : ULift.{u} ℝ → Phase E → Phase E := fun ω z => fl L ω.down z
  have mY : Measurable fun q : Phase E × ULift.{u} ℝ => Y q.2 q.1 :=
    (measurable_flow (fld_lip h)).comp (f := fun q : Phase E × ULift.{u} ℝ => (q.2.down, q.1)) ((md.comp measurable_snd).prodMk measurable_fst)
  have mX := meas_fs mY
  have ek : Pv L ν = kn (ν.map (ULift.up.{u} : ℝ → ULift.{u} ℝ)) (fs Y) := by
    ext1 x
    refine Measure.ext_of_lintegral _ fun f hf => ?_
    have m1 : Measurable fun r : ULift.{u} ℝ × Dir E => f (fs Y r.1 x r.2) :=
      hf.comp (mX.comp (f := fun r : ULift.{u} ℝ × Dir E => (x, (r.2, r.1))) (by fun_prop))
    rw [lint_Pv h ν hf, kn_lint mX hf, lintegral_map m1.lintegral_prod_right' mu]
    refine lintegral_congr fun T => ?_
    rw [Pk, lintegral_ker (meas_fend h T) hf]; rfl
  -- the event for the two lengths
  have low : ∀ {t₀ g : ℝ}, ENNReal.ofReal g ≤ ν (Icc (t₀ - η) (t₀ + η)) →
      ENNReal.ofReal g ≤ ν.map (ULift.up.{u} : ℝ → ULift.{u} ℝ) (ULift.down ⁻¹' (Icc (t₀ - η) (t₀ + η) ∩ Icc 0 S)) := fun {t₀ g} hg => by
    rw [Measure.map_apply mu (md (measurableSet_Icc.inter measurableSet_Icc))]
    refine hg.trans (le_of_eq (measure_congr ?_))
    filter_upwards [H.supp] with T hT
    exact ⟨fun h => ⟨h, hT⟩, fun h => h.1⟩
  have T1 : T ≤ 1 := by linarith
  obtain ⟨ζ, ζ1, ζ2⟩ := dob' (ULift.{u} ℝ) (ν.map ULift.up) T Y ((ULift.down ⁻¹' (Icc (t₁ - η) (t₁ + η) ∩ Icc 0 S)) ×ˢ (ULift.down ⁻¹' (Icc (t₂ - η) (t₂ + η) ∩ Icc 0 S))) e2
    (by linarith) mY ((md (measurableSet_Icc.inter measurableSet_Icc)).prod (md (measurableSet_Icc.inter measurableSet_Icc)))
    (by rw [Measure.prod_prod, ENNReal.ofReal_mul g10.le]; exact mul_le_mul' (low G₁) (low G₂)) fun ω hω v hv => by
      obtain ⟨⟨T₁⟩, ⟨T₂⟩⟩ := ω
      obtain ⟨⟨⟨a1, a2⟩, a3, a4⟩, ⟨⟨b1, b2⟩, b3, b4⟩⟩ := hω
      simp only at a1 a2 a3 a4 b1 b2 b3 b4
      have sh := F T e2 (by linarith) (T₁ - T₂) (by linarith) (by linarith) r
      exact HP _ _ _ _ _ _ (flow_pair h S0.le δ0.le b3 (by linarith) a4 HC) sh v hv
  rw [← ek] at ζ2
  obtain ⟨μ₀, E₀⟩ := e (Pv L ν) _ D ⟨ζ, ζ1, fun z hz => ζ2 z (hr z hz)⟩
  have : pos L = μ₀ := E₀.uniq _ h.prob (stat_Pv h hD ν)
  rw [← this] at E₀
  exact ⟨q, K₁, C', ρ, _, D, E₀⟩

end RTS.ZigErg
