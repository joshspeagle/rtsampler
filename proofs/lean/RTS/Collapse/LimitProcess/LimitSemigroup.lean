import RTS.Collapse.LimitProcess.TwoSchemesCompared

/-!
# The limit semigroup of a scheme (paper: `thm:aniso`)

* `semi ν Φ t z`: the weak limit of the laws of the chain at time `t` from `z`, along the step sizes `1 / (k + 1)`.
* `rate`: for every scheme with the same coefficients, `n` steps of size `h` with `n h ≈ t` give this law up to
  `c L (√η(h) + √h + √|n h - t|)`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

set_option linter.unusedSectionVars false

namespace RTS.AnisoSemigroup

open Sampler AnisoGenerator AnisoCompare AnisoScheme AnisoChains

/-! ### Laws of a chain -/

section law
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {Ψ : X → Ω → X}

/-- The law of the chain after `n` steps from `z`. -/
noncomputable def law (ν : Measure Ω) (Ψ : X → Ω → X) (z : X) : ℕ → Measure X
  | 0 => Measure.dirac z
  | n + 1 => ((law ν Ψ z n).prod ν).map fun p => Ψ p.1 p.2

theorem law_prob (mΨ : Measurable fun p : X × Ω => Ψ p.1 p.2) (z : X) (n : ℕ) : IsProbabilityMeasure (law ν Ψ z n) := by
  induction n with
  | zero => unfold law; infer_instance
  | succ n ih =>
    have e : law ν Ψ z (n + 1) = ((law ν Ψ z n).prod ν).map fun p => Ψ p.1 p.2 := rfl
    rw [e]
    exact (Measure.isProbabilityMeasure_map_iff mΨ.aemeasurable).mpr inferInstance

/-- Means under the law after `n` steps are iterates of the averaged step. -/
theorem law_int (mΨ : Measurable fun p : X × Ω => Ψ p.1 p.2) {φ : X → ℝ} {B₀ : ℝ} (hφ : Bd φ B₀) (z : X) (n : ℕ) :
    ∫ x, φ x ∂law ν Ψ z n = (Op ν Ψ)^[n] φ z := by
  induction n generalizing φ with
  | zero => unfold law; exact integral_dirac' _ _ hφ.meas.stronglyMeasurable
  | succ n ih =>
    have := law_prob (ν := ν) mΨ z n
    have h1 : Integrable (fun p : X × Ω => φ (Ψ p.1 p.2)) ((law ν Ψ z n).prod ν) :=
      Integrable.of_bound (hφ.meas.comp mΨ).aestronglyMeasurable B₀
        (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hφ.bd _)
    rw [Function.iterate_succ_apply, ← ih (hφ.op mΨ)]
    have e : law ν Ψ z (n + 1) = ((law ν Ψ z n).prod ν).map fun p => Ψ p.1 p.2 := rfl
    rw [e, integral_map mΨ.aemeasurable hφ.meas.aestronglyMeasurable, integral_prod _ h1]
    rfl

end law

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {G : E × E → E →L[ℝ] E × E} {B : E × E → E × E} {Ω : Type*} [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {ζ : Ω → E} {Φ : ℝ → Phase E → Ω → Phase E} {η : ℝ → ℝ}

/-- Values at bounded positions depend on the function at bounded positions only. -/
theorem iter_local (S : Scheme ν ζ Φ G B η) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) {φ φ' : Phase E → ℝ} {B₁ B₂ : ℝ}
    (hφ : Bd φ B₁) (hφ' : Bd φ' B₂) {R c : ℝ} (hd : ∀ z : Phase E, ‖z.1‖ ≤ R → |φ z - φ' z| ≤ c) (n : ℕ) (z : Phase E)
    (hz : ‖z.1‖ + n * h ≤ R) : |(Op ν (Φ h))^[n] φ z - (Op ν (Φ h))^[n] φ' z| ≤ c := by
  induction n generalizing z with
  | zero => exact hd z (by simpa using hz)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have := op_sub_le (S.meas h h0 h1) (S.meas h h0 h1) (hφ.iter (S.meas h h0 h1) n) (hφ'.iter (S.meas h h0 h1) n)
      (integrable_const (μ := ν) c) (x := z) (y := z) fun ω => ih _ (by
        have h2 := S.move h z ω h0 h1
        push_cast at hz
        linarith)
    simpa using this

/-! ### Test functions -/

/-- Bounded functions that are Lipschitz where the position is bounded. -/
structure Cls (φ : Phase E → ℝ) (B₀ : ℝ) : Prop where
  bd : ∀ z, |φ z| ≤ B₀
  lip : ∀ R, ∃ L, 0 ≤ L ∧ LipOn φ R L

theorem Cls.cont {φ : Phase E → ℝ} {B₀ : ℝ} (h : Cls φ B₀) : Continuous φ := by
  rw [continuous_iff_continuousAt]
  intro z
  obtain ⟨L, L0, hL⟩ := h.lip (‖z.1‖ + 1)
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h1 : Tendsto (fun x : Phase E => L * ‖em x - em z‖) (𝓝 z) (𝓝 0) := by
    have c1 : Continuous fun x : Phase E => em x - em z := continuous_em.sub continuous_const
    have c2 : Continuous fun x : Phase E => ‖em x - em z‖ := c1.norm
    have c3 := (c2.const_mul L).tendsto z
    rwa [sub_self, norm_zero, mul_zero] at c3
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h1
  have h2 : ∀ᶠ x : Phase E in 𝓝 z, ‖x.1‖ < ‖z.1‖ + 1 :=
    (continuous_fst.norm.tendsto z).eventually (gt_mem_nhds (by linarith))
  filter_upwards [h2] with x hx
  exact hL x z hx.le (by linarith)

theorem Cls.toBd {φ : Phase E → ℝ} {B₀ : ℝ} (h : Cls φ B₀) : Bd φ B₀ := ⟨h.cont.measurable, h.bd⟩

/-! ### The sequence of step sizes -/

/-- The step sizes `1 / (k + 1)`. -/
noncomputable def hk (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

/-- The number of steps of size `hk k` up to time `t`. -/
noncomputable def nk (t : ℝ) (k : ℕ) : ℕ := ⌊t * ((k : ℝ) + 1)⌋₊

theorem hk_pos (k : ℕ) : 0 < hk k := by unfold hk; positivity

theorem hk_le (k : ℕ) : hk k ≤ 1 := by
  unfold hk; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

theorem hk_tends : Tendsto hk atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

theorem hk_tends' : Tendsto hk atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨hk_tends, .of_forall hk_pos⟩

theorem nk_le {t : ℝ} (t0 : 0 ≤ t) (k : ℕ) : nk t k * hk k ≤ t := by
  have h1 := Nat.floor_le (a := t * ((k : ℝ) + 1)) (by positivity)
  unfold nk hk
  rw [mul_one_div, div_le_iff₀ (by positivity)]
  exact h1

theorem nk_ge {t : ℝ} (k : ℕ) : t - hk k ≤ nk t k * hk k := by
  have h1 := Nat.lt_floor_add_one (t * ((k : ℝ) + 1))
  unfold nk hk
  rw [mul_one_div, le_div_iff₀ (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]
  linarith

theorem nk_tends {t : ℝ} (t0 : 0 ≤ t) : Tendsto (fun k => nk t k * hk k) atTop (𝓝 t) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hk_tends) tendsto_const_nhds
    (fun k => nk_ge k) fun k => nk_le t0 k

theorem err_tends (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) : Tendsto (fun k => √(η (hk k)) + √(hk k)) atTop (𝓝 0) := by
  have h1 := ((Real.continuous_sqrt.tendsto 0).comp (hη.comp hk_tends')).add ((Real.continuous_sqrt.tendsto 0).comp hk_tends)
  simpa using h1

/-- The averages along the sequence converge. -/
theorem conv_seq (S : Scheme ν ζ Φ G B η) (hG : LocallyLipschitz G) (hB : LocallyLipschitz B)
    (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) {t : ℝ} (t0 : 0 ≤ t) {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Cls φ B₀) (z : Phase E) :
    ∃ a, Tendsto (fun k => (Op ν (Φ (hk k)))^[nk t k] φ z) atTop (𝓝 a) := by
  obtain ⟨c, c0, hc⟩ := cauchy2 S S hG hB (‖z.1‖ + t) t0
  obtain ⟨L, L0, hL⟩ := hφ.lip (‖z.1‖ + t)
  refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.mpr ?_)
  have e := err_tends hη
  have f1 : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
  have f2 : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_snd
  have h3 : Tendsto (fun p : ℕ × ℕ => √|nk t p.1 * hk p.1 - nk t p.2 * hk p.2|) atTop (𝓝 0) := by
    have h4 := ((nk_tends t0).comp f1).sub ((nk_tends t0).comp f2)
    rw [sub_self] at h4
    have h5 := (Real.continuous_sqrt.tendsto _).comp h4.abs
    rw [abs_zero, Real.sqrt_zero] at h5
    exact h5
  have h6 : Tendsto (fun p : ℕ × ℕ => c * L * (√(η (hk p.1)) + √(hk p.1) + (√(η (hk p.2)) + √(hk p.2)) +
      √|nk t p.1 * hk p.1 - nk t p.2 * hk p.2|)) atTop (𝓝 0) := by
    simpa using (((e.comp f1).add (e.comp f2)).add h3).const_mul (c * L)
  refine squeeze_zero (fun _ => dist_nonneg) (fun p => ?_) h6
  rw [Real.dist_eq]
  exact hc φ B₀ L hφ.toBd L0 hL _ _ _ _ (hk_pos _) (hk_le _) (hk_pos _) (hk_le _) (nk_le t0 _) (nk_le t0 _) z le_rfl

theorem compact_ball (r : ℝ) : IsCompact {x : Phase E | ‖x.1‖ ≤ r} := by
  have h1 : {x : Phase E | ‖x.1‖ ≤ r} = Metric.closedBall (0 : E) r ×ˢ (Set.univ : Set (Dir E)) := by
    ext x; simp
  rw [h1]
  exact (isCompact_closedBall _ _).prod isCompact_univ

/-- The law after `n` steps lives where the position is at most `|x| + n h`. -/
theorem law_supp (S : Scheme ν ζ Φ G B η) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1) (z : Phase E) (n : ℕ) {r : ℝ}
    (hr : ‖z.1‖ + n * h ≤ r) : law ν (Φ h) z n {x : Phase E | ‖x.1‖ ≤ r}ᶜ = 0 := by
  have mA : MeasurableSet {x : Phase E | ‖x.1‖ ≤ r} := (compact_ball r).isClosed.measurableSet
  have b1 : Bd (Set.indicator {x : Phase E | ‖x.1‖ ≤ r}ᶜ fun _ => (1 : ℝ)) 1 :=
    ⟨measurable_const.indicator mA.compl, fun z => by by_cases hz : z ∈ {x : Phase E | ‖x.1‖ ≤ r}ᶜ <;> simp [hz]⟩
  have b2 : Bd (fun _ : Phase E => (0 : ℝ)) 0 := ⟨measurable_const, fun _ => by simp⟩
  have p := law_prob (ν := ν) (S.meas h h0 h1) z n
  have e0 : (Op ν (Φ h))^[n] (fun _ => (0 : ℝ)) z = 0 := by
    have := (b2.iter (S.meas h h0 h1) (ν := ν) n).bd z
    exact abs_nonpos_iff.mp this
  have h2 := iter_local S h0 h1 b1 b2 (R := r) (c := 0) (fun x hx => by
    have : x ∉ {x : Phase E | ‖x.1‖ ≤ r}ᶜ := fun h => h hx
    simp [this]) n z hr
  rw [e0, sub_zero, ← law_int (S.meas h h0 h1) b1, integral_indicator_const _ mA.compl, smul_eq_mul, mul_one] at h2
  have h3 : (law ν (Φ h) z n).real {x : Phase E | ‖x.1‖ ≤ r}ᶜ = 0 := abs_nonpos_iff.mp h2
  rwa [measureReal_eq_zero_iff] at h3

/-- The laws of the chain along the sequence have a weak limit. -/
theorem exists_limit (S : Scheme ν ζ Φ G B η) (hG : LocallyLipschitz G) (hB : LocallyLipschitz B)
    (hη : Tendsto η (𝓝[>] 0) (𝓝 0)) {t : ℝ} (t0 : 0 ≤ t) (z : Phase E) :
    ∃ μ : Measure (Phase E), IsProbabilityMeasure μ ∧ ∀ (φ : Phase E → ℝ) (B₀ : ℝ), Cls φ B₀ →
      Tendsto (fun k => (Op ν (Φ (hk k)))^[nk t k] φ z) atTop (𝓝 (∫ x, φ x ∂μ)) := by
  let W : ℕ → ProbabilityMeasure (Phase E) := fun k =>
    ⟨law ν (Φ (hk k)) z (nk t k), law_prob (S.meas _ (hk_pos k) (hk_le k)) z _⟩
  have tight : IsTightMeasureSet {((μ : ProbabilityMeasure (Phase E)) : Measure (Phase E)) | μ ∈ Set.range W} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨_, compact_ball (‖z.1‖ + t), ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have := law_supp S (hk_pos k) (hk_le k) z (nk t k) (r := ‖z.1‖ + t) (by linarith [nk_le t0 k])
    exact this.le.trans zero_le
  obtain ⟨μ', -, lim⟩ := (isCompact_closure_of_isTightMeasureSet tight).ultrafilter_le_nhds
    ((hyperfilter ℕ).map W) (by
      rw [le_principal_iff]
      exact Filter.mem_of_superset (Filter.range_mem_map) subset_closure)
  have lim : Tendsto W (hyperfilter ℕ : Filter ℕ) (𝓝 μ') := lim
  have hy : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  refine ⟨μ', inferInstance, fun φ B₀ hφ => ?_⟩
  obtain ⟨a, ha⟩ := conv_seq S hG hB hη t0 hφ z
  have h1 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp lim)
    (BoundedContinuousFunction.ofNormedAddCommGroup φ hφ.cont B₀ fun x => by rw [Real.norm_eq_abs]; exact hφ.bd x)
  have h2 : Tendsto (fun k => (Op ν (Φ (hk k)))^[nk t k] φ z) (hyperfilter ℕ : Filter ℕ) (𝓝 (∫ x, φ x ∂(μ' : Measure (Phase E)))) := by
    refine h1.congr fun k => ?_
    exact law_int (S.meas _ (hk_pos k) (hk_le k)) hφ.toBd z _
  rwa [tendsto_nhds_unique h2 (ha.mono_left hy)]

/-! ### The limit semigroup -/

/-- The law at time `t` of the limit process started from `z`. -/
noncomputable def semi (ν : Measure Ω) (Φ : ℝ → Phase E → Ω → Phase E) (t : ℝ) (z : Phase E) : Measure (Phase E) :=
  open Classical in
  if h : ∃ μ : Measure (Phase E), IsProbabilityMeasure μ ∧ ∀ (φ : Phase E → ℝ) (B₀ : ℝ), Cls φ B₀ →
      Tendsto (fun k => (Op ν (Φ (hk k)))^[nk t k] φ z) atTop (𝓝 (∫ x, φ x ∂μ)) then h.choose else Measure.dirac z

/-- A scheme with locally Lipschitz coefficients whose relative error tends to zero. -/
structure Reg (ν : Measure Ω) (ζ : Ω → E) (Φ : ℝ → Phase E → Ω → Phase E) (G : E × E → E →L[ℝ] E × E)
    (B : E × E → E × E) (η : ℝ → ℝ) : Prop where
  sch : Scheme ν ζ Φ G B η
  lG : LocallyLipschitz G
  lB : LocallyLipschitz B
  small : Tendsto η (𝓝[>] 0) (𝓝 0)

theorem Reg.spec (H : Reg ν ζ Φ G B η) {t : ℝ} (t0 : 0 ≤ t) (z : Phase E) :
    IsProbabilityMeasure (semi ν Φ t z) ∧ ∀ (φ : Phase E → ℝ) (B₀ : ℝ), Cls φ B₀ →
      Tendsto (fun k => (Op ν (Φ (hk k)))^[nk t k] φ z) atTop (𝓝 (∫ x, φ x ∂semi ν Φ t z)) := by
  have h := exists_limit H.sch H.lG H.lB H.small t0 z
  unfold semi
  rw [dif_pos h]
  exact h.choose_spec

theorem Reg.semi_bd (H : Reg ν ζ Φ G B η) {t : ℝ} (t0 : 0 ≤ t) (z : Phase E) {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : ∀ x, |φ x| ≤ B₀) :
    |∫ x, φ x ∂semi ν Φ t z| ≤ B₀ := by
  have := (H.spec t0 z).1
  have h := norm_integral_le_of_norm_le_const (μ := semi ν Φ t z) (f := φ) (C := B₀) (.of_forall fun x => hφ x)
  rwa [probReal_univ, mul_one, Real.norm_eq_abs] at h

variable {Ω' : Type*} [MeasurableSpace Ω'] {ν' : Measure Ω'} [IsProbabilityMeasure ν'] {ζ' : Ω' → E}
  {Φ' : ℝ → Phase E → Ω' → Phase E} {η' : ℝ → ℝ}

/-- **Rate of convergence to the limit semigroup**, for every scheme with the same coefficients. -/
theorem rate (H : Reg ν ζ Φ G B η) (S' : Scheme ν' ζ' Φ' G B η') (R : ℝ) {T : ℝ} (T0 : 0 ≤ T) :
    ∃ c, 0 ≤ c ∧ ∀ (φ : Phase E → ℝ) (B₀ L : ℝ), Cls φ B₀ → 0 ≤ L → LipOn φ R L → ∀ (h : ℝ) (n : ℕ) (t : ℝ),
      0 < h → h ≤ 1 → n * h ≤ T → 0 ≤ t → t ≤ T → ∀ z : Phase E, ‖z.1‖ + T ≤ R →
        |(Op ν' (Φ' h))^[n] φ z - ∫ x, φ x ∂semi ν Φ t z| ≤ c * L * (√(η' h) + √h + √|n * h - t|) := by
  obtain ⟨c, c0, hc⟩ := cauchy2 S' H.sch H.lG H.lB R T0
  refine ⟨c, c0, fun φ B₀ L hφ L0 hL h n t h0 h1 hn t0 tT z hz => ?_⟩
  have l1 : Tendsto (fun k => |(Op ν' (Φ' h))^[n] φ z - (Op ν (Φ (hk k)))^[nk t k] φ z|) atTop
      (𝓝 |(Op ν' (Φ' h))^[n] φ z - ∫ x, φ x ∂semi ν Φ t z|) :=
    (tendsto_const_nhds.sub ((H.spec t0 z).2 φ B₀ hφ)).abs
  have l2 : Tendsto (fun k => c * L * (√(η' h) + √h + (√(η (hk k)) + √(hk k)) + √|n * h - nk t k * hk k|)) atTop
      (𝓝 (c * L * (√(η' h) + √h + 0 + √|n * h - t|))) :=
    ((tendsto_const_nhds.add (err_tends H.small)).add
      ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub (nk_tends t0)).abs)).const_mul _
  rw [add_zero] at l2
  exact le_of_tendsto_of_tendsto' l1 l2 fun k => hc φ B₀ L hφ.toBd L0 hL h (hk k) n (nk t k) h0 h1 (hk_pos k) (hk_le k) hn
    ((nk_le t0 k).trans tT) z hz

/-- Hölder continuity in time. -/
theorem semi_time (H : Reg ν ζ Φ G B η) (R : ℝ) {T : ℝ} (T0 : 0 ≤ T) :
    ∃ c, 0 ≤ c ∧ ∀ (φ : Phase E → ℝ) (B₀ L : ℝ), Cls φ B₀ → 0 ≤ L → LipOn φ R L → ∀ s t : ℝ, 0 ≤ s → s ≤ T → 0 ≤ t → t ≤ T →
      ∀ z : Phase E, ‖z.1‖ + T ≤ R → |∫ x, φ x ∂semi ν Φ s z - ∫ x, φ x ∂semi ν Φ t z| ≤ c * L * √|s - t| := by
  obtain ⟨c, c0, hc⟩ := rate H H.sch R T0
  refine ⟨c, c0, fun φ B₀ L hφ L0 hL s t s0 sT t0 tT z hz => ?_⟩
  have l1 : Tendsto (fun k => |(Op ν (Φ (hk k)))^[nk s k] φ z - ∫ x, φ x ∂semi ν Φ t z|) atTop
      (𝓝 |∫ x, φ x ∂semi ν Φ s z - ∫ x, φ x ∂semi ν Φ t z|) :=
    (((H.spec s0 z).2 φ B₀ hφ).sub tendsto_const_nhds).abs
  have l2 : Tendsto (fun k => c * L * (√(η (hk k)) + √(hk k) + √|nk s k * hk k - t|)) atTop
      (𝓝 (c * L * (0 + √|s - t|))) :=
    ((err_tends H.small).add ((Real.continuous_sqrt.tendsto _).comp ((nk_tends s0).sub tendsto_const_nhds).abs)).const_mul _
  rw [zero_add] at l2
  exact le_of_tendsto_of_tendsto' l1 l2 fun k => hc φ B₀ L hφ L0 hL (hk k) (nk s k) t (hk_pos k) (hk_le k)
    ((nk_le s0 k).trans sT) t0 tT z hz

/-- Lipschitz dependence on the starting point. -/
theorem semi_lip (H : Reg ν ζ Φ G B η) (R : ℝ) {T : ℝ} (T0 : 0 ≤ T) :
    ∃ c, 0 ≤ c ∧ ∀ (φ : Phase E → ℝ) (B₀ L : ℝ), Cls φ B₀ → 0 ≤ L → LipOn φ R L → ∀ t : ℝ, 0 ≤ t → t ≤ T →
      ∀ z z' : Phase E, ‖z.1‖ + T ≤ R → ‖z'.1‖ + T ≤ R →
        |∫ x, φ x ∂semi ν Φ t z - ∫ x, φ x ∂semi ν Φ t z'| ≤ c * L * ‖em z - em z'‖ := by
  obtain ⟨c, c0, hc⟩ := AnisoChains.lip H.sch H.lG H.lB R T0
  refine ⟨c, c0, fun φ B₀ L hφ L0 hL t t0 tT z z' hz hz' => ?_⟩
  have l1 : Tendsto (fun k => |(Op ν (Φ (hk k)))^[nk t k] φ z - (Op ν (Φ (hk k)))^[nk t k] φ z'|) atTop
      (𝓝 |∫ x, φ x ∂semi ν Φ t z - ∫ x, φ x ∂semi ν Φ t z'|) :=
    (((H.spec t0 z).2 φ B₀ hφ).sub ((H.spec t0 z').2 φ B₀ hφ)).abs
  have l3 : Tendsto (fun k => √(η (hk k))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto _).comp (H.small.comp hk_tends')
    rw [Real.sqrt_zero] at this
    exact this
  have l2 : Tendsto (fun k => c * L * (‖em z - em z'‖ + √(η (hk k)))) atTop (𝓝 (c * L * (‖em z - em z'‖ + 0))) :=
    (tendsto_const_nhds.add l3).const_mul _
  rw [add_zero] at l2
  exact le_of_tendsto_of_tendsto' l1 l2 fun k => hc φ B₀ L hφ.toBd L0 hL (hk k) (nk t k) (hk_pos k) (hk_le k)
    ((nk_le t0 k).trans tT) z z' hz hz'

/-- The semigroup keeps the class of test functions. -/
theorem semi_cls (H : Reg ν ζ Φ G B η) {t : ℝ} (t0 : 0 ≤ t) {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Cls φ B₀) :
    Cls (fun z => ∫ x, φ x ∂semi ν Φ t z) B₀ := by
  refine ⟨fun z => H.semi_bd t0 z hφ.bd, fun R => ?_⟩
  obtain ⟨c, c0, hc⟩ := semi_lip H (R + t) t0
  obtain ⟨L, L0, hL⟩ := hφ.lip (R + t)
  exact ⟨c * L, by positivity, fun z z' hz hz' => hc φ B₀ L hφ L0 hL t t0 le_rfl z z' (by linarith) (by linarith)⟩

/-- **The semigroup property.** -/
theorem semi_add (H : Reg ν ζ Φ G B η) {s t : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ t) {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Cls φ B₀)
    (z : Phase E) : ∫ x, φ x ∂semi ν Φ (s + t) z = ∫ y, ∫ x, φ x ∂semi ν Φ t y ∂semi ν Φ s z := by
  have T0 : 0 ≤ s + t := by linarith
  have hψ := semi_cls H t0 hφ
  obtain ⟨L, L0, hL⟩ := hφ.lip (‖z.1‖ + s + (s + t))
  obtain ⟨c, c0, hc⟩ := rate H H.sch (‖z.1‖ + s + (s + t)) T0
  have e1 : ∀ k, (Op ν (Φ (hk k)))^[nk s k + nk t k] φ z = (Op ν (Φ (hk k)))^[nk s k] ((Op ν (Φ (hk k)))^[nk t k] φ) z :=
    fun k => by rw [Function.iterate_add_apply]
  have e0 := err_tends H.small
  have b0 : ∀ k, (nk s k + nk t k : ℕ) * hk k ≤ s + t := fun k => by
    push_cast; linarith [nk_le s0 k, nk_le t0 k]
  -- the left-hand side
  have l1 : Tendsto (fun k => (Op ν (Φ (hk k)))^[nk s k + nk t k] φ z) atTop (𝓝 (∫ x, φ x ∂semi ν Φ (s + t) z)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h1 : Tendsto (fun k => c * L * (√(η (hk k)) + √(hk k) + √|(nk s k + nk t k : ℕ) * hk k - (s + t)|)) atTop (𝓝 0) := by
      have h2 : Tendsto (fun k => |(nk s k + nk t k : ℕ) * hk k - (s + t)|) atTop (𝓝 0) := by
        have h3 := (((nk_tends s0).add (nk_tends t0)).sub (tendsto_const_nhds (x := s + t))).abs
        rw [sub_self, abs_zero] at h3
        refine h3.congr fun k => ?_
        push_cast; congr 1; ring
      have h4 := (Real.continuous_sqrt.tendsto _).comp h2
      rw [Real.sqrt_zero] at h4
      simpa using (e0.add h4).const_mul (c * L)
    refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h1
    rw [Real.dist_eq]
    exact hc φ B₀ L hφ L0 hL (hk k) _ (s + t) (hk_pos k) (hk_le k) (b0 k) T0 le_rfl z (by linarith)
  -- the right-hand side
  have l2 : Tendsto (fun k => (Op ν (Φ (hk k)))^[nk s k] (fun y => ∫ x, φ x ∂semi ν Φ t y) z) atTop
      (𝓝 (∫ y, ∫ x, φ x ∂semi ν Φ t y ∂semi ν Φ s z)) := (H.spec s0 z).2 _ B₀ hψ
  have l3 : Tendsto (fun k => (Op ν (Φ (hk k)))^[nk s k + nk t k] φ z -
      (Op ν (Φ (hk k)))^[nk s k] (fun y => ∫ x, φ x ∂semi ν Φ t y) z) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => c * L * (√(η (hk k)) + √(hk k) + √|nk t k * hk k - t|)) atTop (𝓝 0) := by
      have h3 := ((nk_tends t0).sub (tendsto_const_nhds (x := t))).abs
      rw [sub_self, abs_zero] at h3
      have h4 := (Real.continuous_sqrt.tendsto _).comp h3
      rw [Real.sqrt_zero] at h4
      simpa using (e0.add h4).const_mul (c * L)
    refine squeeze_zero_norm (fun k => ?_) h1
    rw [Real.norm_eq_abs, e1]
    refine iter_local H.sch (hk_pos k) (hk_le k) (hφ.toBd.iter (H.sch.meas _ (hk_pos k) (hk_le k)) _) hψ.toBd (R := ‖z.1‖ + s)
      (fun y hy => ?_) _ z (by linarith [nk_le s0 k])
    exact hc φ B₀ L hφ L0 hL (hk k) _ t (hk_pos k) (hk_le k) ((nk_le t0 k).trans (by linarith)) t0 (by linarith) y (by linarith)
  have l4 := l1.sub l3
  simp only [sub_sub_cancel, sub_zero] at l4
  exact tendsto_nhds_unique l4 l2

theorem semi_zero (H : Reg ν ζ Φ G B η) {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Cls φ B₀) (z : Phase E) :
    ∫ x, φ x ∂semi ν Φ 0 z = φ z := by
  have h := (H.spec le_rfl z).2 φ B₀ hφ
  have e : ∀ k, nk 0 k = 0 := fun k => by simp [nk]
  simp only [e, Function.iterate_zero, id] at h
  exact (tendsto_nhds_unique h tendsto_const_nhds)

end RTS.AnisoSemigroup
