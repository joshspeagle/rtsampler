import RTS.Bias.RandomLength.NoisyNearClean
import RTS.Bias.RandomLength.RandomLengthErgodic

/-!
# Laws of the number of steps and pairs of exact trajectories (paper: `prop:random-length`(i))

* `Law S p ν`: laws of the number of steps `k ≤ K` whose lengths `k S / K` converge weakly to a law `ν` on `[0, S]`.
* `Law.near`: the lengths near a point of the support have a probability that is bounded below, for all large `K` and for the limit law.
* `flow_pair`: two exact trajectories satisfy the hypotheses `Pair`.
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

/-- The numbers `k ≤ K` of steps of size `t` with a length between `a` and `b`. -/
noncomputable def wd (t a b : ℝ) (K : ℕ) : Finset ℕ := (Finset.range (K + 1)).filter fun k => a ≤ k * t ∧ k * t ≤ b

section law

variable {S : ℝ} {p : ℕ → ℕ → ℝ} {ν : Measure ℝ}

theorem Law.sub (H : Law S p ν) : ν.support ⊆ Icc 0 S := support_subset_of_isClosed isClosed_Icc H.supp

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

end RTS.ZigErg
