import RTS.Collapse.LimitProcess.LimitSemigroup

/-!
# The limit semigroup as Markov kernels (paper: `thm:aniso`)

* `Reg.ker H t`: the Markov kernel of the limit at time `t`, with `ker_zero` and `ker_add` (semigroup property).
* `ker_eq`: it depends on the coefficients only, not on the scheme.
* `weak_conv`: weak convergence of the laws of every scheme with these coefficients, and `ker_supp`.
* `invariant_iff_cls`, `invariant_of_scheme`: invariance of finite measures.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace NNReal ENNReal

set_option linter.unusedSectionVars false

namespace RTS.AnisoKernel

open Sampler AnisoGenerator AnisoCompare AnisoScheme AnisoChains AnisoSemigroup

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {G : E × E → E →L[ℝ] E × E} {B : E × E → E × E} {Ω : Type*} [MeasurableSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {ζ : Ω → E} {Φ : ℝ → Phase E → Ω → Phase E} {η : ℝ → ℝ}
  {Ω' : Type*} [MeasurableSpace Ω'] {ν' : Measure Ω'} [IsProbabilityMeasure ν'] {ζ' : Ω' → E}
  {Φ' : ℝ → Phase E → Ω' → Phase E} {η' : ℝ → ℝ}

/-! ### Test functions determine finite measures -/

theorem dist_le_em (z z' : Phase E) : dist z z' ≤ ‖em z - em z'‖ := by
  have h1 : em z - em z' = J (up z - up z') := (map_sub J _ _).symm
  have h2 : dist z z' = dist (up z) (up z') := rfl
  rw [h1, h2, dist_eq_norm]
  exact norm_le_J _

theorem cls_of_lipschitz {φ : Phase E → ℝ} {K : ℝ≥0} (h : LipschitzWith K φ) {B₀ : ℝ} (hB : ∀ z, |φ z| ≤ B₀) : Cls φ B₀ := by
  refine ⟨hB, fun R => ⟨K, K.2, fun z z' _ _ => ?_⟩⟩
  have := h.dist_le_mul z z'
  rw [Real.dist_eq] at this
  exact this.trans (mul_le_mul_of_nonneg_left (dist_le_em z z') K.2)

/-- Closed sets as limits of test functions. -/
theorem closed_lim {F : Set (Phase E)} (hF : IsClosed F) : ∃ φ : ℕ → Phase E → ℝ, (∀ n, Cls (φ n) 1) ∧
    ∀ (μ : Measure (Phase E)) [IsFiniteMeasure μ], Tendsto (fun n => ENNReal.ofReal (∫ x, φ n x ∂μ)) atTop (𝓝 (μ F)) := by
  have δ0 : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have δt : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun n x => (thickenedIndicator (δ0 n) F x : ℝ), fun n => ?_, fun μ _ => ?_⟩
  · have h1 := lipschitzWith_thickenedIndicator (δ0 n) F
    refine cls_of_lipschitz (K := _) (φ := fun x => (thickenedIndicator (δ0 n) F x : ℝ))
      (LipschitzWith.of_dist_le_mul fun x y => h1.dist_le_mul x y) fun x => ?_
    rw [abs_of_nonneg (NNReal.coe_nonneg _)]
    exact_mod_cast thickenedIndicator_le_one (δ0 n) F x
  · have h1 := tendsto_lintegral_thickenedIndicator_of_isClosed μ hF δ0 δt
    refine h1.congr fun n => ?_
    have c1 : Continuous fun x => (thickenedIndicator (δ0 n) F x : ℝ) :=
      NNReal.continuous_coe.comp (thickenedIndicator (δ0 n) F).continuous
    rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound c1.aestronglyMeasurable 1 (.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast thickenedIndicator_le_one (δ0 n) F x)) (.of_forall fun x => NNReal.coe_nonneg _)]
    simp

theorem ext_cls {μ μ' : Measure (Phase E)} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (h : ∀ (φ : Phase E → ℝ) (B₀ : ℝ), Cls φ B₀ → ∫ x, φ x ∂μ = ∫ x, φ x ∂μ') : μ = μ' := by
  have cl : ∀ F : Set (Phase E), IsClosed F → μ F = μ' F := fun F hF => by
    obtain ⟨φ, h1, h2⟩ := closed_lim hF
    refine tendsto_nhds_unique (h2 μ) ((h2 μ').congr fun n => ?_)
    rw [h _ 1 (h1 n)]
  exact ext_of_generate_finite {F | IsClosed F} (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
    isPiSystem_isClosed (fun F hF => cl F hF) (cl _ isClosed_univ)

/-! ### The kernels -/

/-- **The Markov kernel of the limit at time `t`.** -/
noncomputable def _root_.RTS.AnisoSemigroup.Reg.ker (H : Reg ν ζ Φ G B η) (t : ℝ≥0) : Kernel (Phase E) (Phase E) where
  toFun z := semi ν Φ t z
  measurable' := by
    have : ∀ z, IsProbabilityMeasure (semi ν Φ (t : ℝ) z) := fun z => (H.spec t.coe_nonneg z).1
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
      (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed fun F hF => ?_
    obtain ⟨φ, h1, h2⟩ := closed_lim (E := E) hF
    refine measurable_of_tendsto_metrizable (f := fun n z => ENNReal.ofReal (∫ x, φ n x ∂semi ν Φ (t : ℝ) z)) (fun n => ?_)
      (tendsto_pi_nhds.mpr fun z => h2 _)
    exact (semi_cls H t.coe_nonneg (h1 n)).cont.measurable.ennreal_ofReal

theorem ker_apply (H : Reg ν ζ Φ G B η) (t : ℝ≥0) (z : Phase E) : H.ker t z = semi ν Φ t z := rfl

instance (H : Reg ν ζ Φ G B η) (t : ℝ≥0) : IsMarkovKernel (H.ker t) := ⟨fun z => (H.spec t.coe_nonneg z).1⟩

theorem ker_zero (H : Reg ν ζ Φ G B η) : H.ker 0 = Kernel.id := by
  refine Kernel.ext fun z => ext_cls fun φ B₀ hφ => ?_
  rw [ker_apply, Kernel.id_apply, integral_dirac' _ _ hφ.cont.stronglyMeasurable]
  exact semi_zero H hφ z

theorem integrable_cls {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Cls φ B₀) (μ : Measure (Phase E)) [IsFiniteMeasure μ] : Integrable φ μ :=
  Integrable.of_bound hφ.cont.aestronglyMeasurable B₀ (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hφ.bd x)

/-- **The semigroup property.** -/
theorem ker_add (H : Reg ν ζ Φ G B η) (s t : ℝ≥0) : H.ker (s + t) = H.ker t ∘ₖ H.ker s := by
  refine Kernel.ext fun z => ext_cls fun φ B₀ hφ => ?_
  rw [Kernel.integral_comp (integrable_cls hφ _)]
  simp only [ker_apply, NNReal.coe_add]
  exact semi_add H s.coe_nonneg t.coe_nonneg hφ z

/-- The kernels depend on the coefficients only. -/
theorem ker_eq (H : Reg ν ζ Φ G B η) (H' : Reg ν' ζ' Φ' G B η') : H.ker = H'.ker := by
  funext t
  refine Kernel.ext fun z => ext_cls fun φ B₀ hφ => ?_
  obtain ⟨L, L0, hL⟩ := hφ.lip (‖z.1‖ + t)
  obtain ⟨c, c0, hc⟩ := rate H H'.sch (‖z.1‖ + t) t.coe_nonneg
  have h1 := (H'.spec t.coe_nonneg z).2 φ B₀ hφ
  refine tendsto_nhds_unique ?_ h1
  rw [tendsto_iff_dist_tendsto_zero]
  have h3 := ((nk_tends t.coe_nonneg).sub (tendsto_const_nhds (x := (t : ℝ)))).abs
  rw [sub_self, abs_zero] at h3
  have h4 := (Real.continuous_sqrt.tendsto _).comp h3
  rw [Real.sqrt_zero] at h4
  have h5 : Tendsto (fun k => c * L * (√(η' (hk k)) + √(hk k) + √|nk t k * hk k - t|)) atTop (𝓝 0) := by
    simpa using ((err_tends H'.small).add h4).const_mul (c * L)
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h5
  rw [Real.dist_eq]
  exact hc φ B₀ L hφ L0 hL _ _ t (hk_pos k) (hk_le k) (nk_le t.coe_nonneg k) t.coe_nonneg le_rfl z le_rfl

/-- Convergence of the averages of every scheme with the same coefficients, for test functions, uniformly for bounded positions. -/
theorem avg_conv (H : Reg ν ζ Φ G B η) (H' : Reg ν' ζ' Φ' G B η') (t : ℝ≥0) {ι : Type*} {l : Filter ι} {h : ι → ℝ} {n : ι → ℕ}
    (h0 : ∀ i, 0 < h i) (h1 : ∀ i, h i ≤ 1) (hh : Tendsto h l (𝓝 0)) (hn : Tendsto (fun i => n i * h i) l (𝓝 t))
    {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Cls φ B₀) (r : ℝ) : ∃ e : ι → ℝ, Tendsto e l (𝓝 0) ∧
      ∀ᶠ i in l, ∀ z : Phase E, ‖z.1‖ ≤ r → |(Op ν' (Φ' (h i)))^[n i] φ z - ∫ x, φ x ∂H.ker t z| ≤ e i := by
  have t0 := t.coe_nonneg
  obtain ⟨L, L0, hL⟩ := hφ.lip (r + (t + 1))
  obtain ⟨c, c0, hc⟩ := rate H H'.sch (r + (t + 1)) (T := t + 1) (by linarith)
  refine ⟨fun i => c * L * (√(η' (h i)) + √(h i) + √|n i * h i - t|), ?_, ?_⟩
  · have hh' : Tendsto h l (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hh, .of_forall h0⟩
    have a1 := (Real.continuous_sqrt.tendsto _).comp (H'.small.comp hh')
    have a2 := (Real.continuous_sqrt.tendsto _).comp hh
    have a3 := (hn.sub (tendsto_const_nhds (x := (t : ℝ)))).abs
    rw [sub_self, abs_zero] at a3
    have a4 := (Real.continuous_sqrt.tendsto _).comp a3
    rw [Real.sqrt_zero] at a1 a2 a4
    simpa using ((a1.add a2).add a4).const_mul (c * L)
  · filter_upwards [hn.eventually (gt_mem_nhds (by linarith : (t : ℝ) < t + 1))] with i hi z hz
    exact hc φ B₀ L hφ L0 hL (h i) (n i) t (h0 i) (h1 i) hi.le t0 (by linarith) z (by linarith)

/-- A probability measure as an element of the space of probability measures. -/
def mkP {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : IsProbabilityMeasure μ) : ProbabilityMeasure X := ⟨μ, h⟩

/-- **Weak convergence** of the laws of the chain of every scheme with the same coefficients. -/
theorem weak_conv (H : Reg ν ζ Φ G B η) (H' : Reg ν' ζ' Φ' G B η') (t : ℝ≥0) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {h : ι → ℝ} {n : ι → ℕ} (h0 : ∀ i, 0 < h i) (h1 : ∀ i, h i ≤ 1) (hh : Tendsto h l (𝓝 0))
    (hn : Tendsto (fun i => n i * h i) l (𝓝 t)) (z : Phase E) :
    Tendsto (fun i => mkP (law ν' (Φ' (h i)) z (n i)) (law_prob (H'.sch.meas _ (h0 i) (h1 i)) z _)) l
      (𝓝 (mkP (H.ker t z) inferInstance)) := by
  rw [tendsto_iff_forall_lipschitz_integral_tendsto]
  rintro f ⟨C, hC⟩ ⟨K, hK⟩
  have b0 : ∀ x, |f x| ≤ |f z| + C := fun x => by
    have h2 := hC x z
    rw [Real.dist_eq] at h2
    have h3 := abs_sub_abs_le_abs_sub (f x) (f z)
    linarith
  have hφ := cls_of_lipschitz hK b0
  obtain ⟨e, he, hb⟩ := avg_conv H H' t h0 h1 hh hn hφ ‖z.1‖
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ he
  filter_upwards [hb] with i hi
  rw [Real.dist_eq]
  change |∫ x, f x ∂law ν' (Φ' (h i)) z (n i) - ∫ x, f x ∂H.ker t z| ≤ e i
  rw [law_int (H'.sch.meas _ (h0 i) (h1 i)) hφ.toBd]
  exact hi z le_rfl

/-- The position moves with speed at most one. -/
theorem ker_supp (H : Reg ν ζ Φ G B η) (t : ℝ≥0) (z : Phase E) : H.ker t z {x : Phase E | ‖x.1‖ ≤ ‖z.1‖ + t}ᶜ = 0 := by
  have o : IsOpen {x : Phase E | ‖x.1‖ ≤ ‖z.1‖ + t}ᶜ := (compact_ball _).isClosed.isOpen_compl
  have h1 := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
    (weak_conv H H t hk_pos hk_le hk_tends (nk_tends t.coe_nonneg) z) o
  refine le_antisymm (h1.trans ?_) zero_le
  have h2 : ∀ k, law ν (Φ (hk k)) z (nk t k) {x : Phase E | ‖x.1‖ ≤ ‖z.1‖ + t}ᶜ = 0 := fun k =>
    law_supp H.sch (hk_pos k) (hk_le k) z _ (by linarith [nk_le t.coe_nonneg k])
  change liminf (fun k => law ν (Φ (hk k)) z (nk t k) {x : Phase E | ‖x.1‖ ≤ ‖z.1‖ + t}ᶜ) atTop ≤ 0
  simp only [h2, liminf_const, le_refl]

/-! ### Invariant measures -/

theorem int_bind {κ : Kernel (Phase E) (Phase E)} [IsMarkovKernel κ] (ρ : Measure (Phase E)) [IsFiniteMeasure ρ]
    {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Cls φ B₀) : ∫ x, φ x ∂(ρ.bind κ) = ∫ z, ∫ x, φ x ∂κ z ∂ρ := by
  have h1 : ρ.bind κ = (κ ∘ₖ Kernel.const Unit ρ) () := by rw [Kernel.comp_apply, Kernel.const_apply]
  have h2 : IsFiniteMeasure (ρ.bind κ) := by rw [h1]; infer_instance
  rw [h1, Kernel.integral_comp (h1 ▸ integrable_cls hφ (ρ.bind κ)), Kernel.const_apply]

/-- Invariance is tested on test functions. -/
theorem invariant_iff_cls {κ : Kernel (Phase E) (Phase E)} [IsMarkovKernel κ] (ρ : Measure (Phase E)) [IsFiniteMeasure ρ] :
    κ.Invariant ρ ↔ ∀ (φ : Phase E → ℝ) (B₀ : ℝ), Cls φ B₀ → ∫ z, ∫ x, φ x ∂κ z ∂ρ = ∫ x, φ x ∂ρ := by
  constructor
  · intro h φ B₀ hφ
    rw [← int_bind ρ hφ, h.def]
  · intro h
    have h1 : ρ.bind κ = (κ ∘ₖ Kernel.const Unit ρ) () := by rw [Kernel.comp_apply, Kernel.const_apply]
    have h2 : IsFiniteMeasure (ρ.bind κ) := by rw [h1]; infer_instance
    exact ext_cls fun φ B₀ hφ => by rw [int_bind ρ hφ, h φ B₀ hφ]

/-- **A scheme that preserves a finite measure exactly makes it invariant under the limit semigroup.** -/
theorem invariant_of_scheme (H : Reg ν ζ Φ G B η) (H' : Reg ν' ζ' Φ' G B η') (ρ : Measure (Phase E)) [IsFiniteMeasure ρ]
    (hp : ∀ h, 0 < h → h ≤ 1 → ∀ (φ : Phase E → ℝ) (B₀ : ℝ), Bd φ B₀ → ∫ z, Op ν' (Φ' h) φ z ∂ρ = ∫ z, φ z ∂ρ) (t : ℝ≥0) :
    (H.ker t).Invariant ρ := by
  rw [invariant_iff_cls]
  intro φ B₀ hφ
  have it : ∀ h, 0 < h → h ≤ 1 → ∀ n, ∫ z, (Op ν' (Φ' h))^[n] φ z ∂ρ = ∫ z, φ z ∂ρ := fun h h0 h1 n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Function.iterate_succ_apply']
      rw [hp h h0 h1 _ B₀ (hφ.toBd.iter (H'.sch.meas h h0 h1) n), ih]
  have h1 : Tendsto (fun k => ∫ z, (Op ν' (Φ' (hk k)))^[nk t k] φ z ∂ρ) atTop (𝓝 (∫ z, ∫ x, φ x ∂H.ker t z ∂ρ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => B₀)
      (fun k => (hφ.toBd.iter (H'.sch.meas _ (hk_pos k) (hk_le k)) _).meas.aestronglyMeasurable) (integrable_const _)
      (fun k => .of_forall fun z => by
        rw [Real.norm_eq_abs]; exact (hφ.toBd.iter (H'.sch.meas _ (hk_pos k) (hk_le k)) _).bd z) (.of_forall fun z => ?_)
    have h2 := (H'.spec t.coe_nonneg z).2 φ B₀ hφ
    have h3 : semi ν' Φ' t z = H.ker t z := by rw [ker_eq H H']; rfl
    rwa [h3] at h2
  refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun k => ?_)
  rw [it _ (hk_pos k) (hk_le k)]

/-- `μ` is stationary for the chain with step `Ψ` and noise law `ν`. -/
def Stationary (ν : Measure Ω) (Ψ : Phase E → Ω → Phase E) (μ : Measure (Phase E)) : Prop :=
  (μ.prod ν).map (fun p : Phase E × Ω => Ψ p.1 p.2) = μ

theorem Stationary.op {Ψ : Phase E → Ω → Phase E} (mΨ : Measurable fun p : Phase E × Ω => Ψ p.1 p.2) {μ : Measure (Phase E)}
    [IsFiniteMeasure μ] (h : Stationary ν Ψ μ) {φ : Phase E → ℝ} {B₀ : ℝ} (hφ : Bd φ B₀) :
    ∫ z, Op ν Ψ φ z ∂μ = ∫ z, φ z ∂μ := by
  have h1 : Integrable (fun p : Phase E × Ω => φ (Ψ p.1 p.2)) (μ.prod ν) :=
    Integrable.of_bound (hφ.meas.comp mΨ).aestronglyMeasurable B₀
      (.of_forall fun p => by rw [Real.norm_eq_abs]; exact hφ.bd _)
  conv_rhs => rw [← h]
  rw [integral_map mΨ.aemeasurable hφ.meas.aestronglyMeasurable, integral_prod _ h1]
  rfl

/-- **Weak limits of stationary laws of the chain are invariant laws of the limit semigroup.** -/
theorem stationary_limit (H : Reg ν ζ Φ G B η) (H' : Reg ν' ζ' Φ' G B η') {ι : Type*} {l : Filter ι} [l.NeBot] {h : ι → ℝ}
    (h0 : ∀ i, 0 < h i) (h1 : ∀ i, h i ≤ 1) (hh : Tendsto h l (𝓝 0)) {μs : ι → ProbabilityMeasure (Phase E)}
    (st : ∀ i, Stationary ν' (Φ' (h i)) (μs i : Measure (Phase E))) {μ : ProbabilityMeasure (Phase E)} (hμ : Tendsto μs l (𝓝 μ))
    (t : ℝ≥0) : (H.ker t).Invariant (μ : Measure (Phase E)) := by
  rw [invariant_iff_cls]
  intro φ B₀ hφ
  have B0 : 0 ≤ B₀ := (abs_nonneg _).trans (hφ.bd (Classical.choice (nonempty_of_isProbabilityMeasure (μ : Measure (Phase E)))))
  have hψ : Cls (fun z => ∫ x, φ x ∂H.ker t z) B₀ := semi_cls H t.coe_nonneg hφ
  have w := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
  have wc : ∀ {f : Phase E → ℝ} {C : ℝ}, Continuous f → (∀ x, |f x| ≤ C) →
      Tendsto (fun i => ∫ x, f x ∂(μs i : Measure (Phase E))) l (𝓝 (∫ x, f x ∂(μ : Measure (Phase E)))) := fun {f C} cf hf =>
    w (BoundedContinuousFunction.ofNormedAddCommGroup f cf C fun x => by rw [Real.norm_eq_abs]; exact hf x)
  -- the number of steps
  let n : ι → ℕ := fun i => ⌊(t : ℝ) / h i⌋₊
  have n1 : ∀ i, n i * h i ≤ t := fun i =>
    (le_div_iff₀ (h0 i)).mp (Nat.floor_le (div_nonneg t.coe_nonneg (h0 i).le))
  have n2 : ∀ i, (t : ℝ) - h i ≤ n i * h i := fun i => by
    have h2 := Nat.lt_floor_add_one ((t : ℝ) / h i)
    rw [div_lt_iff₀ (h0 i)] at h2
    have : (t : ℝ) < (n i : ℝ) * h i + h i := by linarith
    linarith
  have hn : Tendsto (fun i => n i * h i) l (𝓝 (t : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using tendsto_const_nhds.sub hh) tendsto_const_nhds n2 n1
  have it : ∀ i m, ∫ z, (Op ν' (Φ' (h i)))^[m] φ z ∂(μs i : Measure (Phase E)) = ∫ z, φ z ∂(μs i : Measure (Phase E)) := fun i m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      rw [(st i).op (H'.sch.meas _ (h0 i) (h1 i)) (hφ.toBd.iter (H'.sch.meas _ (h0 i) (h1 i)) m), ih]
  -- the cutoff in position
  let χ : ℝ → Phase E → ℝ := fun r z => min 1 (max 0 (‖z.1‖ - r))
  have χ0 : ∀ r z, 0 ≤ χ r z := fun r z => le_min zero_le_one (le_max_left _ _)
  have χ1 : ∀ r z, |χ r z| ≤ 1 := fun r z => by rw [abs_of_nonneg (χ0 r z)]; exact min_le_left _ _
  have cχ : ∀ r, Continuous (χ r) := fun r => by
    have : Continuous fun z : Phase E => ‖z.1‖ - r := continuous_fst.norm.sub continuous_const
    exact continuous_const.min (continuous_const.max this)
  have tail : Tendsto (fun r : ℕ => ∫ z, χ r z ∂(μ : Measure (Phase E))) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := (μ : Measure (Phase E))) (F := fun (r : ℕ) z => χ r z) (f := fun _ => (0 : ℝ))
      (fun _ => 1) (fun r => (cχ r).aestronglyMeasurable) (integrable_const _)
      (fun r => .of_forall fun z => by rw [Real.norm_eq_abs]; exact χ1 r z) (.of_forall fun z => by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop ⌈‖z.1‖⌉₊] with r hr
        have h3 : ‖z.1‖ ≤ r := (Nat.le_ceil _).trans (by exact_mod_cast hr)
        change (0 : ℝ) = min 1 (max 0 (‖z.1‖ - r))
        rw [max_eq_left (by linarith), min_eq_right zero_le_one])
    simpa using this
  have key : ∀ r : ℕ, |∫ z, ∫ x, φ x ∂H.ker t z ∂(μ : Measure (Phase E)) - ∫ x, φ x ∂(μ : Measure (Phase E))| ≤
      2 * B₀ * ∫ z, χ r z ∂(μ : Measure (Phase E)) := fun r => by
    obtain ⟨e, he, hb⟩ := avg_conv H H' t h0 h1 hh hn hφ (r + 1)
    have l1 : Tendsto (fun i => |∫ z, ∫ x, φ x ∂H.ker t z ∂(μs i : Measure (Phase E)) - ∫ x, φ x ∂(μs i : Measure (Phase E))|) l
        (𝓝 |∫ z, ∫ x, φ x ∂H.ker t z ∂(μ : Measure (Phase E)) - ∫ x, φ x ∂(μ : Measure (Phase E))|) :=
      ((wc hψ.cont hψ.bd).sub (wc hφ.cont hφ.bd)).abs
    have l2 : Tendsto (fun i => |e i| + 2 * B₀ * ∫ z, χ r z ∂(μs i : Measure (Phase E))) l
        (𝓝 (|0| + 2 * B₀ * ∫ z, χ r z ∂(μ : Measure (Phase E)))) := he.abs.add ((wc (cχ r) (χ1 r)).const_mul _)
    rw [abs_zero, zero_add] at l2
    refine le_of_tendsto_of_tendsto l1 l2 ?_
    filter_upwards [hb] with i hi
    have b1 := hφ.toBd.iter (H'.sch.meas _ (h0 i) (h1 i)) (ν := ν') (n i)
    have i1 : Integrable (fun z => (Op ν' (Φ' (h i)))^[n i] φ z) (μs i : Measure (Phase E)) :=
      Integrable.of_bound b1.meas.aestronglyMeasurable B₀ (.of_forall fun z => by rw [Real.norm_eq_abs]; exact b1.bd z)
    have i2 := integrable_cls hψ (μs i : Measure (Phase E))
    have i3 : Integrable (χ r) (μs i : Measure (Phase E)) :=
      Integrable.of_bound (cχ r).aestronglyMeasurable 1 (.of_forall fun z => by rw [Real.norm_eq_abs]; exact χ1 r z)
    rw [← it i (n i), ← integral_sub i2 i1]
    have pt : ∀ z : Phase E, ‖∫ x, φ x ∂H.ker t z - (Op ν' (Φ' (h i)))^[n i] φ z‖ ≤ |e i| + 2 * B₀ * χ r z := fun z => by
      rw [Real.norm_eq_abs, abs_sub_comm]
      by_cases hz : ‖z.1‖ ≤ r + 1
      · have := χ0 r z
        exact (hi z hz).trans ((le_abs_self _).trans (le_add_of_nonneg_right (by positivity)))
      · have h4 : χ r z = 1 := by
          push Not at hz
          change min 1 (max 0 (‖z.1‖ - r)) = 1
          rw [max_eq_right (by linarith), min_eq_left (by linarith)]
        have h5 := abs_sub ((Op ν' (Φ' (h i)))^[n i] φ z) (∫ x, φ x ∂H.ker t z)
        have h6 := b1.bd z
        have h7 := hψ.bd z
        rw [h4]
        have := abs_nonneg (e i)
        linarith
    have i4 : Integrable (fun z => |e i| + 2 * B₀ * χ r z) (μs i : Measure (Phase E)) :=
      (integrable_const _).add (i3.const_mul _)
    refine (norm_integral_le_of_norm_le i4 (.of_forall pt)).trans ?_
    rw [integral_add (integrable_const _) (i3.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul]
  have l3 := ge_of_tendsto (tail.const_mul (2 * B₀)) (.of_forall key)
  rw [mul_zero] at l3
  exact sub_eq_zero.mp (abs_nonpos_iff.mp l3)

end RTS.AnisoKernel
