import RTS.Adjusted.FarStarts.FarStartStatements

/-!
# Starts far from the mode: random lists of steps (paper: `prop:f-far`)

Every trajectory draws the list `b i :: W i` of its steps, with at most `k + 1` steps, and then its direction.
`q = P {b = false}` is the probability that the first step is KDK. `limits`, `limits_grad`: the acceptance rate `a(x)` satisfies
`limsup a ≤ q` and `liminf a ≥ q * share e ((k + 1) τ)`, where `share e κ` is the mean of `min {1, e^{-κ} (2/(1+α))^{D-1}}` over
the cosine `α` of a uniform direction with the unit vector `e`, and `share e κ ≥ 1 - (4κ/(D-1))^{(D-1)/2}`. `lim`: on targets
with exact quadrature, such as the standard normal target, `a → q`. `fail`: if `q = 0`, the chain is not geometrically ergodic.
This covers random numbers of DKD steps.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FarMix

open Sampler FarStep FarWord FarRun FarRate FarChain FarMain

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### Kernels that stay -/

/-- **A chain that stays far away with probability close to one is not geometrically ergodic.** -/
theorem stuck [Nontrivial E] (Q : Kernel E E) [IsMarkovKernel Q] {r : E → ℝ≥0∞} (hr : Tendsto r (cocompact E) (𝓝 0))
    (hQ : ∀ x, 1 - r x ≤ Q x {x}) :
    (∀ ρ : ℝ, ρ < 1 → ∀ᶠ x in cocompact E, ∀ n : ℕ, ENNReal.ofReal ρ ^ n ≤ (Q ^ n) x {x}) ∧
      ∀ μ : Measure E, (volume : Measure E) ≪ μ → (∀ x, μ {x} = 0) →
        ¬∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ C : E → ℝ, ∀ᵐ x ∂μ, ∀ (n : ℕ) (A : Set E), MeasurableSet A →
          |((Q ^ n) x).real A - μ.real A| ≤ C x * ρ ^ n := by
  have mk : ∀ n : ℕ, IsMarkovKernel (Q ^ n) := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact inferInstanceAs (IsMarkovKernel (Kernel.id : Kernel E E))
    | succ n ih => rw [pow_succ]; exact inferInstanceAs (IsMarkovKernel ((Q ^ n) ∘ₖ Q))
  have st : ∀ (x : E) (n : ℕ), (1 - r x) ^ n ≤ (Q ^ n) x {x} := fun x n => by
    induction n with
    | zero =>
      rw [pow_zero, pow_zero]
      change (1 : ℝ≥0∞) ≤ (Kernel.id : Kernel E E) x {x}
      rw [Kernel.id_apply, dirac_apply' _ (measurableSet_singleton x)]; simp
    | succ n ih =>
      rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ (measurableSet_singleton x), pow_succ, mul_comm]
      calc (1 - r x) * (1 - r x) ^ n ≤ Q x {x} * (Q ^ n) x {x} := by gcongr; exact hQ x
        _ = ∫⁻ y in {x}, Q y {x} ∂(Q ^ n) x := (lintegral_singleton (μ := (Q ^ n) x) (fun y => Q y {x}) x).symm
        _ ≤ _ := setLIntegral_le_lintegral _ _
  have A : ∀ ρ : ℝ, ρ < 1 → ∀ᶠ x in cocompact E, ∀ n : ℕ, ENNReal.ofReal ρ ^ n ≤ (Q ^ n) x {x} := fun ρ ρ1 => by
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hr _ (ENNReal.ofReal_pos.mpr (sub_pos.mpr ρ1))] with x hx n
    refine le_trans (pow_le_pow_left' ?_ n) (st x n)
    rcases le_or_gt 0 ρ with h0 | h0
    · refine ENNReal.le_sub_of_add_le_left (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx) ?_
      calc r x + ENNReal.ofReal ρ ≤ ENNReal.ofReal (1 - ρ) + ENNReal.ofReal ρ := by gcongr
        _ = 1 := by rw [← ENNReal.ofReal_add (by linarith) h0]; simp
    · rw [ENNReal.ofReal_of_nonpos h0.le]; exact zero_le
  refine ⟨A, fun μ hμ hμ' => ?_⟩
  rintro ⟨ρ, ρ0, ρ1, C, hC⟩
  obtain ⟨r', hr'⟩ : ∃ r', r' = (ρ + 1) / 2 := ⟨_, rfl⟩
  have r0 : 0 < r' := by rw [hr']; linarith
  have r1 : r' < 1 := by rw [hr']; linarith
  have ρr : ρ < r' := by rw [hr']; linarith
  obtain ⟨K, hK, hKs⟩ := mem_cocompact.mp (A r' r1)
  have pos : (volume : Measure E) Kᶜ ≠ 0 := by
    refine (hK.isClosed.isOpen_compl.measure_pos volume ?_).ne'
    by_contra hne
    have : K = univ := by rw [← compl_empty_iff]; exact not_nonempty_iff_eq_empty.mp hne
    exact NoncompactSpace.noncompact_univ (X := E) (this ▸ hK)
  obtain ⟨x, hx, hx'⟩ : ∃ x ∈ Kᶜ, ∀ (n : ℕ) (A : Set E), MeasurableSet A →
      |((Q ^ n) x).real A - μ.real A| ≤ C x * ρ ^ n := by
    by_contra hne
    push Not at hne
    refine pos (measure_mono_null (fun y hy => ?_) (hμ (ae_iff.mp hC)))
    obtain ⟨n, A, h1, h2⟩ := hne y hy
    exact fun hy' => absurd (hy' n A h1) (not_le.mpr h2)
  have hn : ∀ n : ℕ, r' ^ n ≤ C x * ρ ^ n := fun n => by
    have a := hKs hx n
    have b := hx' n {x} (measurableSet_singleton x)
    have z : μ.real {x} = 0 := by rw [measureReal_def, hμ' x]; rfl
    rw [z, sub_zero, abs_of_nonneg measureReal_nonneg] at b
    refine le_trans ?_ b
    haveI := mk n
    rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _), ENNReal.ofReal_pow r0.le]
    exact a
  have lim : Tendsto (fun n : ℕ => C x * (ρ / r') ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one r0).mpr ρr)).const_mul (C x)
  obtain ⟨n, hn'⟩ := (lim.eventually (gt_mem_nhds one_pos)).exists
  have := hn n
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at hn'
  linarith

/-! ### Random lists of steps -/

section rates

variable {ι : Type*} [MeasurableSpace ι] {P : Measure ι} {b : ι → Bool} {W : ι → List Bool} {k : ℕ}
variable {L : E → ℝ} {s : E → E} {M h τ : ℝ}

/-- The acceptance rate from the position `x` if the trajectory has the steps `b i :: W i` and `i` has the law `P`. -/
noncomputable def rateR (L : E → ℝ) (s : E → E) (h : ℝ) (P : Measure ι) (b : ι → Bool) (W : ι → List Bool) (x : E) : ℝ≥0∞ :=
  ∫⁻ i, rate L s h (b i :: W i) x ∂P

variable [IsProbabilityMeasure P] (mb : MeasurableSet {i | b i = false}) (hW : ∀ i, (W i).length ≤ k)
  (hF : Far L s M h τ) (hs : Tendsto (fun x => ‖s x‖) (cocompact E) atTop) (hD : 2 ≤ Module.finrank ℝ E)
include mb hW hF hs hD

/-- The upper bound: the limit superior of the acceptance rate is at most the probability that the first step is KDK. -/
theorem up {ε : ℝ} (ε0 : 0 < ε) : ∀ᶠ x in cocompact E, rateR L s h P b W x ≤ P {i | b i = false} + ENNReal.ofReal ε := by
  have ev : ∀ᶠ x in cocompact E, ∀ w ∈ {w : List Bool | w.length ≤ k}, rate L s h (true :: w) x ≤ ENNReal.ofReal ε :=
    (eventually_all_finite (List.finite_length_le Bool k)).mpr fun w _ =>
      ENNReal.tendsto_nhds_zero.mp (far_dkd hF hs hD w) _ (ENNReal.ofReal_pos.mpr ε0)
  filter_upwards [ev] with x hx
  calc rateR L s h P b W x ≤ ∫⁻ i, ({i | b i = false}.indicator 1 i + ENNReal.ofReal ε) ∂P := by
        refine lintegral_mono fun i => ?_
        rcases hb : b i with _ | _
        · rw [indicator_of_mem (show i ∈ {i | b i = false} from hb)]; exact (rate_le hD _ x).trans le_self_add
        · exact (hx (W i) (hW i)).trans le_add_self
    _ = _ := by rw [lintegral_add_right _ measurable_const, lintegral_indicator_one mb]; simp

/-- **`prop:f-far`**: as `‖x‖ → ∞`, the limits of the acceptance rate lie between `q * share e (K τ)` and `q`, where `q` is the
probability that the first step is KDK and `K = k + 1` bounds the number of steps. -/
theorem limits {e : E} (he : ‖e‖ = 1) : limsup (rateR L s h P b W) (cocompact E) ≤ P {i | b i = false} ∧
    P {i | b i = false} * share e ((k + 1) * τ) ≤ liminf (rateR L s h P b W) (cocompact E) := by
  constructor <;> refine ENNReal.le_of_forall_pos_le_add fun ε ε0 _ => ?_
  · exact limsup_le_of_le (h := by simpa using up (P := P) mb hW hF hs hD (NNReal.coe_pos.mpr ε0))
  · have τ0 := tau_nonneg hF hD
    have ev : ∀ᶠ x in cocompact E, ∀ w ∈ {w : List Bool | w.length ≤ k},
        share e ((k + 1) * τ) ≤ rate L s h (false :: w) x + ENNReal.ofReal ε :=
      (eventually_all_finite (List.finite_length_le Bool k)).mpr fun w hw => by
        obtain ⟨R, hR⟩ := rate_kdk hF hD he w (NNReal.coe_pos.mpr ε0)
        filter_upwards [hs.eventually_ge_atTop R] with x hx
        refine (lintegral_mono fun u => ENNReal.ofReal_le_ofReal (min_le_min le_rfl ?_)).trans (hR x hx)
        have hw' : (w.length : ℝ) ≤ k := by exact_mod_cast hw
        have : 0 ≤ 1 + ⟪(u : E), e⟫ := by linarith [(abs_le.mp (RadialLaw.abs_cosine_le he u)).1]
        gcongr
    rw [← tsub_le_iff_right]
    refine le_liminf_of_le (h := ?_)
    filter_upwards [ev] with x hx
    rw [tsub_le_iff_right, mul_comm, ← lintegral_indicator_const mb]
    calc _ ≤ ∫⁻ i, (rate L s h (b i :: W i) x + ε) ∂P := lintegral_mono fun i => by
          rcases hb : b i with _ | _
          · rw [indicator_of_mem (show i ∈ {i | b i = false} from hb)]; simpa using hx (W i) (hW i)
          · rw [indicator_of_notMem (by simp [hb])]; exact zero_le
      _ = _ := by rw [lintegral_add_right _ measurable_const]; simp [rateR]

omit hF in
/-- **`prop:f-far` for potentials with an `M`-Lipschitz gradient** and at most `K = k + 1` steps of arc `h`: the limits of the
acceptance rate lie between `q * share e (K M h²/4)` and `q`, and `share e (K M h²/4) ≥ 1 - (K M h²/(D-1))^{(D-1)/2}`. -/
theorem limits_grad (gr : ∀ x, HasFDerivAt L (-(innerSL ℝ (s x))) x) (hl : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖)
    (M0 : 0 ≤ M) (h0 : 0 < h) {e : E} (he : ‖e‖ = 1) :
    limsup (rateR L s h P b W) (cocompact E) ≤ P {i | b i = false} ∧
      P {i | b i = false} * share e ((k + 1) * (M * h ^ 2 / 4)) ≤ liminf (rateR L s h P b W) (cocompact E) ∧
      1 - ENNReal.ofReal (√((k + 1) * M * h ^ 2 / cod E) ^ cod E) ≤ share e ((k + 1) * (M * h ^ 2 / 4)) := by
  obtain ⟨h1, h2⟩ := limits (P := P) mb hW (Far.of_grad gr hl M0 h0) hs hD he
  have := share_ge hD he (κ := (k + 1) * (M * h ^ 2 / 4)) (by positivity)
  rw [show 4 * ((k + 1) * (M * h ^ 2 / 4)) = (k + 1) * M * h ^ 2 by ring] at this
  exact ⟨h1, h2, this⟩

/-- **The limit of the acceptance rate for exact quadrature** is the probability that the first step is KDK. -/
theorem lim (hτ : τ = 0) : Tendsto (rateR L s h P b W) (cocompact E) (𝓝 (P {i | b i = false})) := by
  have := nontriv hD
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  obtain ⟨h1, h2⟩ := limits (P := P) mb hW hF hs hD (norm_dir e)
  have h3 := exp_le_share hD (norm_dir e) le_rfl
  rw [neg_zero, exp_zero, ENNReal.ofReal_one] at h3
  rw [hτ, mul_zero] at h2
  exact tendsto_of_le_liminf_of_limsup_le ((le_mul_of_one_le_right zero_le h3).trans h2) h1

end rates

/-! ### The chain -/

section chain

variable {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
variable {L : E → ℝ} {s : E → E} {M h τ : ℝ}

theorem meas_acR (ms : Measurable s) (mL : Measurable L) (l : ι → List Bool) : Measurable fun p : E × (ι × Dir E) => ac L s h (l p.2.1) (p.1, p.2.2) := by
  have : Measurable fun q : Phase E × ι => ac L s h (l q.2) q.1 := measurable_from_prod_countable_left fun i => meas_ac ms mL (l i)
  have e : (fun p : E × (ι × Dir E) => ac L s h (l p.2.1) (p.1, p.2.2)) =
      (fun q : Phase E × ι => ac L s h (l q.2) q.1) ∘ fun p : E × (ι × Dir E) => ((p.1, p.2.2), p.2.1) := rfl
  rw [e]
  exact this.comp ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd))

theorem meas_enR (ms : Measurable s) (l : ι → List Bool) : Measurable fun p : E × (ι × Dir E) => (Sampler.run (fd s) (wd h (l p.2.1)) (p.1, p.2.2)).1 := by
  have : Measurable fun q : Phase E × ι => (Sampler.run (fd s) (wd h (l q.2)) q.1).1 :=
    measurable_from_prod_countable_left fun i => meas_en ms (l i)
  have e : (fun p : E × (ι × Dir E) => (Sampler.run (fd s) (wd h (l p.2.1)) (p.1, p.2.2)).1) =
      (fun q : Phase E × ι => (Sampler.run (fd s) (wd h (l q.2)) q.1).1) ∘ fun p : E × (ι × Dir E) => ((p.1, p.2.2), p.2.1) := rfl
  rw [e]
  exact this.comp ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk (measurable_fst.comp measurable_snd))

variable (ms : Measurable s) (mL : Measurable L) (P : Measure ι) (l : ι → List Bool)

/-- One iteration of the adjusted ray tracer with a full refresh and a random list of steps, seen in the position. -/
noncomputable def posR (h : ℝ) : Kernel E E :=
  ExactChain.draw (P.prod (unif E)) (fun p : E × (ι × Dir E) => ac L s h (l p.2.1) (p.1, p.2.2))
    (fun p => (Sampler.run (fd s) (wd h (l p.2.1)) (p.1, p.2.2)).1) Prod.fst (meas_acR ms mL l) (meas_enR ms l) measurable_fst

variable [IsProbabilityMeasure P]

/-- The chain is the mixture of the chains with fixed lists. -/
theorem posR_apply (hD : 2 ≤ Module.finrank ℝ E) (x : E) {A : Set E} (hA : MeasurableSet A) :
    posR ms mL P l h x A = ∫⁻ i, posK ms mL h (l i) x A ∂P := by
  haveI := nontriv hD
  rw [← lintegral_indicator_one hA, posR, ExactChain.lintegral_draw _ _ _ (measurable_one.indicator hA)]
  have me : Measurable fun p : E × (ι × Dir E) => ac L s h (l p.2.1) (p.1, p.2.2) *
      A.indicator (1 : E → ℝ≥0∞) (Sampler.run (fd s) (wd h (l p.2.1)) (p.1, p.2.2)).1 +
        (1 - ac L s h (l p.2.1) (p.1, p.2.2)) * A.indicator (1 : E → ℝ≥0∞) p.1 :=
    ((meas_acR ms mL l).mul ((measurable_one.indicator hA).comp (meas_enR ms l))).add
      ((measurable_const.sub (meas_acR ms mL l)).mul ((measurable_one.indicator hA).comp measurable_fst))
  refine (lintegral_prod (μ := P) (ν := unif E) _ (me.comp measurable_prodMk_left).aemeasurable).trans ?_
  refine lintegral_congr fun i => ?_
  rw [← lintegral_indicator_one hA, posK, ExactChain.lintegral_draw _ _ _ (measurable_one.indicator hA)]
  rfl

theorem markov_posR (hD : 2 ≤ Module.finrank ℝ E) : IsMarkovKernel (posR ms mL P l h) := by
  haveI := nontriv hD
  exact ExactChain.markov_draw _ _ _ fun p => ac_le _ _

/-- **The text after `prop:f-far`**: if every trajectory begins with a DKD step and has at most `k + 1` steps, the adjusted
chain stays far from the mode for `n` iterations with probability at least `ρ^n`, for every `ρ < 1`, and it is not geometrically
ergodic. -/
theorem fail {k : ℕ} {W : ι → List Bool} (hW : ∀ i, (W i).length ≤ k) (hF : Far L s M h τ)
    (hs : Tendsto (fun x => ‖s x‖) (cocompact E) atTop) (hD : 2 ≤ Module.finrank ℝ E) :
    (∀ ρ : ℝ, ρ < 1 → ∀ᶠ x in cocompact E, ∀ n : ℕ,
      ENNReal.ofReal ρ ^ n ≤ (posR ms mL P (fun i => true :: W i) h ^ n) x {x}) ∧
      ∀ μ : Measure E, (volume : Measure E) ≪ μ → (∀ x, μ {x} = 0) →
        ¬∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ C : E → ℝ, ∀ᵐ x ∂μ, ∀ (n : ℕ) (A : Set E), MeasurableSet A →
          |((posR ms mL P (fun i => true :: W i) h ^ n) x).real A - μ.real A| ≤ C x * ρ ^ n := by
  haveI := nontriv hD
  haveI := markov_posR (h := h) ms mL P (fun i => true :: W i) hD
  refine stuck _ (r := rateR L s h P (fun _ => true) W) ?_ fun x => ?_
  · refine ENNReal.tendsto_nhds_zero.mpr fun ε ε0 => ?_
    obtain ⟨r, r0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | he
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos ε0.ne' he, by rw [ENNReal.ofReal_toReal he]⟩
    filter_upwards [up (P := P) (b := fun _ => true) (by simp) hW hF hs hD r0] with x hx
    refine hx.trans ?_
    simpa using hr
  · rw [posR_apply ms mL P _ hD x (measurableSet_singleton x)]
    have fin : ∫⁻ i, rate L s h (true :: W i) x ∂P ≠ ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ((lintegral_mono fun i => rate_le hD _ x).trans ?_)
      simp
    calc 1 - rateR L s h P (fun _ => true) W x = ∫⁻ i, (1 - rate L s h (true :: W i) x) ∂P := by
          rw [lintegral_sub (measurable_of_countable _) fin (.of_forall fun i => rate_le hD _ x), lintegral_one, measure_univ]; rfl
      _ ≤ _ := lintegral_mono fun i => stay ms mL hD _ x

/-- The same for the target `e^{-L}`. -/
theorem fail_target {k : ℕ} {W : ι → List Bool} (hW : ∀ i, (W i).length ≤ k) (hF : Far L s M h τ)
    (hs : Tendsto (fun x => ‖s x‖) (cocompact E) atTop) (hD : 2 ≤ Module.finrank ℝ E) :
    ¬∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ C : E → ℝ, ∀ᵐ x ∂(volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x)),
      ∀ (n : ℕ) (A : Set E), MeasurableSet A → |((posR ms mL P (fun i => true :: W i) h ^ n) x).real A -
        ((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x))).real A| ≤ C x * ρ ^ n := by
  haveI := nontriv hD
  have md : Measurable fun x => ENNReal.ofReal (exp (-L x)) := by fun_prop
  refine (fail ms mL P hW hF hs hD).2 _ (withDensity_absolutelyContinuous' md.aemeasurable (.of_forall fun x => ?_)) fun x => ?_
  · exact (ENNReal.ofReal_pos.mpr (exp_pos _)).ne'
  · exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

end chain

/-! ### Examples -/

/-- **DKD with a random number of steps**, for example with the jitter of `prop:jitter`: not geometrically ergodic for any potential with a
Lipschitz gradient that grows without bound. The number of steps is `n i + 1`. -/
theorem jitter {ι : Type*} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {L : E → ℝ} {s : E → E} {M h : ℝ} (ms : Measurable s)
    (mL : Measurable L) (P : Measure ι) [IsProbabilityMeasure P] (gr : ∀ x, HasFDerivAt L (-(innerSL ℝ (s x))) x)
    (hl : ∀ x y, ‖s x - s y‖ ≤ M * ‖x - y‖) (M0 : 0 ≤ M) (h0 : 0 < h) (hs : Tendsto (fun x => ‖s x‖) (cocompact E) atTop)
    (hD : 2 ≤ Module.finrank ℝ E) {n : ι → ℕ} {k : ℕ} (hn : ∀ i, n i ≤ k) :
    ¬∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∃ C : E → ℝ, ∀ᵐ x ∂(volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x)),
      ∀ (m : ℕ) (A : Set E), MeasurableSet A → |((posR ms mL P (fun i => List.replicate (n i + 1) true) h ^ m) x).real A -
        ((volume : Measure E).withDensity fun x => ENNReal.ofReal (exp (-L x))).real A| ≤ C x * ρ ^ m := by
  have := fail_target ms mL P (W := fun i => List.replicate (n i) true) (k := k) (fun i => by simpa using hn i)
    (Far.of_grad gr hl M0 h0) hs hD
  simpa only [List.replicate_succ] using this

/-- **RDKD on the standard normal target**, with any number of steps up to `k + 1`: the acceptance rate tends to the probability that the
first step is KDK. -/
theorem gauss_lim {ι : Type*} [MeasurableSpace ι] {P : Measure ι} [IsProbabilityMeasure P] {b : ι → Bool} {W : ι → List Bool} {k : ℕ}
    (mb : MeasurableSet {i | b i = false}) (hW : ∀ i, (W i).length ≤ k) {h : ℝ} (h0 : 0 < h) (hD : 2 ≤ Module.finrank ℝ E) :
    Tendsto (rateR (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) h P b W) (cocompact E) (𝓝 (P {i | b i = false})) :=
  lim mb hW (Far.gauss h0) gauss_grow hD rfl

end RTS.FarMix
