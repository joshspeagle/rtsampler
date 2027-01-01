import RTS.Langevin.SquareTimes.ObservableErgodicity
import RTS.Langevin.CoordinateTimes.CoordinateAutocorrelation
import RTS.HighDim.ExactGradients.ObservableAutocorrelations

/-!
# Autocorrelation times of functions of the four observables (paper: `thm:observable-times`(ii))

Let `φ` be a function of the observable of at most quadratic growth, and let its autocorrelations at every fixed lag and its variance
converge along all sequences of stationary chains with `D → ∞`, the variance to a positive limit. Then the autocorrelations decay at a
geometric rate that does not depend on the dimension, the integrated autocorrelation times converge, uniformly over the stationary laws
and the directions, and the variance of the mean of `K` records is as for a chain with these autocorrelations (`times`).
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.ObsTimes

open Sampler LyapunovStep NoisyStep StepMoments StepDrift CoordPath IatPath IatNear IatLag LangevinLimit RadiusCorr ObsLump ObsState ObsErg
open Langevin (corr)

section general

/-- **Fatou's lemma** for a weakly convergent sequence of laws. -/
theorem fatou {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z] [HasOuterApproxClosed Z]
    {ρ : ℕ → ProbabilityMeasure Z} {ρ₀ : ProbabilityMeasure Z} (h : Tendsto ρ atTop (𝓝 ρ₀)) {f : Z → ℝ} (hf : Continuous f) (f0 : 0 ≤ f)
    {B : ℝ≥0∞} (hB : ∀ᶠ i in atTop, ∫⁻ z, ENNReal.ofReal (f z) ∂(ρ i : Measure Z) ≤ B) :
    ∫⁻ z, ENNReal.ofReal (f z) ∂(ρ₀ : Measure Z) ≤ B := by
  refine (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure hf f0 fun G hG =>
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hG).trans ?_
  exact Filter.liminf_le_of_frequently_le' hB.frequently

/-- The variances of two variables with fourth moments in terms of their joint law. -/
theorem var_pair {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} [IsProbabilityMeasure Q] {X Y : Ξ → ℝ} (mX : Measurable X)
    (mY : Measurable Y) {B : ℝ} (B0 : 0 ≤ B)
    (hX : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.1 ^ 4) ∂(pairL Q X Y : Measure (ℝ × ℝ)) ≤ ENNReal.ofReal B)
    (hY : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.2 ^ 4) ∂(pairL Q X Y : Measure (ℝ × ℝ)) ≤ ENNReal.ofReal B) :
    Var[X; Q] = ∫ z, z.1 ^ 2 ∂(pairL Q X Y : Measure (ℝ × ℝ)) - (∫ z, z.1 ∂(pairL Q X Y : Measure (ℝ × ℝ))) ^ 2 ∧
      Var[Y; Q] = ∫ z, z.2 ^ 2 ∂(pairL Q X Y : Measure (ℝ × ℝ)) - (∫ z, z.2 ∂(pairL Q X Y : Measure (ℝ × ℝ))) ^ 2 := by
  have mp : Measurable fun ω => (X ω, Y ω) := mX.prodMk mY
  have m1 : MemLp (fun z : ℝ × ℝ => z.1) 2 (pairL Q X Y : Measure (ℝ × ℝ)) :=
    memLp_two measurable_fst (bound B0 hX hY fun z => (poly_bound z.1 z.2).1)
  have m2 : MemLp (fun z : ℝ × ℝ => z.2) 2 (pairL Q X Y : Measure (ℝ × ℝ)) :=
    memLp_two measurable_snd (bound B0 hX hY fun z => (poly_bound z.1 z.2).2.1)
  have v1 := variance_eq_sub m1
  have v2 := variance_eq_sub m2
  simp only [Pi.pow_apply] at v1 v2
  constructor
  · rw [← v1]
    exact (variance_map (μ := Q) (X := fun z : ℝ × ℝ => z.1) measurable_fst.aemeasurable mp.aemeasurable).symm
  · rw [← v2]
    exact (variance_map (μ := Q) (X := fun z : ℝ × ℝ => z.2) measurable_snd.aemeasurable mp.aemeasurable).symm

variable {Ξ : ℕ → Type*} [∀ i, MeasurableSpace (Ξ i)] {Q : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (Q i)] {Ξ₀ : Type*}
  [MeasurableSpace Ξ₀] {Q₀ : Measure Ξ₀} [IsProbabilityMeasure Q₀]

/-- **Correlations and variances under weak convergence** of the joint laws, with bounded fourth moments. -/
theorem limits {X Y : ∀ i, Ξ i → ℝ} (mX : ∀ i, Measurable (X i)) (mY : ∀ i, Measurable (Y i)) {X₀ Y₀ : Ξ₀ → ℝ} (mX₀ : Measurable X₀)
    (mY₀ : Measurable Y₀) (h : Tendsto (fun i => pairL (Q i) (X i) (Y i)) atTop (𝓝 (pairL Q₀ X₀ Y₀))) {B : ℝ} (B0 : 0 ≤ B)
    (hX : ∀ᶠ i in atTop, ∫⁻ ω, ENNReal.ofReal (X i ω ^ 4) ∂Q i ≤ ENNReal.ofReal B)
    (hY : ∀ᶠ i in atTop, ∫⁻ ω, ENNReal.ofReal (Y i ω ^ 4) ∂Q i ≤ ENNReal.ofReal B)
    (st : ∀ᶠ i in atTop, Var[X i; Q i] = Var[Y i; Q i]) (v : Var[X₀; Q₀] ≠ 0) :
    Tendsto (fun i => corr (Q i) (X i) (Y i)) atTop (𝓝 (corr Q₀ X₀ Y₀)) ∧
      Tendsto (fun i => Var[X i; Q i]) atTop (𝓝 Var[X₀; Q₀]) := by
  have q1 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (z.1 ^ 4) := by fun_prop
  have q2 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (z.2 ^ 4) := by fun_prop
  have a1 : ∀ i, ∫⁻ ω, ENNReal.ofReal (X i ω ^ 4) ∂Q i = ∫⁻ z, ENNReal.ofReal (z.1 ^ 4) ∂(pairL (Q i) (X i) (Y i) : Measure (ℝ × ℝ)) :=
    fun i => (lintegral_map q1 ((mX i).prodMk (mY i))).symm
  have a2 : ∀ i, ∫⁻ ω, ENNReal.ofReal (Y i ω ^ 4) ∂Q i = ∫⁻ z, ENNReal.ofReal (z.2 ^ 4) ∂(pairL (Q i) (X i) (Y i) : Measure (ℝ × ℝ)) :=
    fun i => (lintegral_map q2 ((mX i).prodMk (mY i))).symm
  have hX' := hX
  have hY' := hY
  simp only [a1] at hX'
  simp only [a2] at hY'
  have hX0 := fatou h (f := fun z : ℝ × ℝ => z.1 ^ 4) (by fun_prop) (fun z => by positivity) hX'
  have hY0 := fatou h (f := fun z : ℝ × ℝ => z.2 ^ 4) (by fun_prop) (fun z => by positivity) hY'
  have lim : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → (∀ z, f z ^ 2 ≤ 1 + z.1 ^ 4 + z.2 ^ 4) →
      Tendsto (fun i => ∫ z, f z ∂(pairL (Q i) (X i) (Y i) : Measure (ℝ × ℝ))) atTop
        (𝓝 (∫ z, f z ∂(pairL Q₀ X₀ Y₀ : Measure (ℝ × ℝ)))) := fun {f} cf hf =>
    mean_lim h cf ((hX'.and hY').mono fun i hi => bound B0 hi.1 hi.2 hf) (bound B0 hX0 hY0 hf)
  have l1 := (lim (f := fun z => z.1 ^ 2) (by fun_prop) fun z => (poly_bound z.1 z.2).2.2.2.1).sub
    ((lim (f := fun z => z.1) (by fun_prop) fun z => (poly_bound z.1 z.2).1).pow 2)
  have l2 := (lim (f := fun z => z.2 ^ 2) (by fun_prop) fun z => (poly_bound z.1 z.2).2.2.2.2).sub
    ((lim (f := fun z => z.2) (by fun_prop) fun z => (poly_bound z.1 z.2).2.1).pow 2)
  obtain ⟨w1, w2⟩ := var_pair mX₀ mY₀ B0 hX0 hY0
  have ev := (hX'.and hY').mono fun i hi => var_pair (mX i) (mY i) B0 hi.1 hi.2
  rw [← w1] at l1
  rw [← w2] at l2
  have L1 : Tendsto (fun i => Var[X i; Q i]) atTop (𝓝 Var[X₀; Q₀]) := l1.congr' (ev.mono fun i hi => hi.1.symm)
  have L2 : Tendsto (fun i => Var[Y i; Q i]) atTop (𝓝 Var[Y₀; Q₀]) := l2.congr' (ev.mono fun i hi => hi.2.symm)
  have e : Var[Y₀; Q₀] = Var[X₀; Q₀] := tendsto_nhds_unique (L2.congr' (st.mono fun i hi => hi.symm)) L1
  have p : 0 < Var[X₀; Q₀] := lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm v)
  refine ⟨?_, L1⟩
  have c := corr_lim mX mY h hX hY hX0 hY0 (by rw [← w1]; exact p) (by rw [← w2, e]; exact p)
  rwa [show corr (pairL Q₀ X₀ Y₀ : Measure (ℝ × ℝ)) Prod.fst Prod.snd = corr Q₀ X₀ Y₀ from corr_map mX₀ mY₀] at c

end general

/-- A sequence of stationary chains with `D → ∞` and `ν² D → T`, and a unit vector for each. -/
structure Sq (h σ T : ℝ) (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ)
    (μ : ∀ i, Measure (E i × Dir (E i))) (e : ∀ i, E i) : Prop where
  par : ∀ i, Par (E i) h σ T (d i) (κ i) (ν i)
  refr : Tendsto (fun i => ν i ^ 2 * d i ^ 2) atTop (𝓝 T)
  dim : Tendsto d atTop atTop
  prob : ∀ i, IsProbabilityMeasure (μ i)
  stat : ∀ i, Stationary h σ (d i) (κ i) (ν i) (μ i)
  unit : ∀ i, ‖e i‖ = 1

variable {h σ T R : ℝ}

theorem Sq.ev {E : ℕ → Type} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] {d κ ν : ℕ → ℝ} {μ : ∀ i, Measure (E i × Dir (E i))} {e : ∀ i, E i}
    (s : Sq h σ T E d κ ν μ e) (D₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ i in atTop, D₀ ≤ d i ∧ |ν i ^ 2 * d i ^ 2 - T| ≤ δ :=
  (s.dim.eventually_ge_atTop D₀).and ((Metric.tendsto_nhds.mp s.refr δ hδ).mono fun i hi => by rw [← Real.dist_eq]; exact hi.le)

/-- **From sequences to uniform statements.** A limit along all sequences is uniform over the chains of large dimension, their stationary
laws and the directions. -/
theorem unif (F : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E],
      ℝ → ℝ → ℝ → Measure (E × Dir E) → E → ℝ) {L : ℝ}
    (H : ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
      [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i))) (e : ∀ i, E i),
        Sq h σ T E d κ ν μ e → Tendsto (fun i => F (E i) (d i) (κ i) (ν i) (μ i) (e i)) atTop (𝓝 L)) {ε : ℝ} (hε : 0 < ε) :
    ∃ D₀ δ : ℝ, 0 < δ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
      [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ → Stationary h σ d κ ν μ →
        ∀ e : E, ‖e‖ = 1 → |F E d κ ν μ e - L| ≤ ε := by
  by_contra hc
  push Not at hc
  choose E i1 i2 i3 i4 i5 d κ ν P hd hν μ pμ hμ e he big using fun n : ℕ => hc n (1 / ((n : ℝ) + 1)) (by positivity)
  have t := H E d κ ν μ e ⟨P, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hν
    tendsto_one_div_add_atTop_nhds_zero_nat), tendsto_atTop_mono hd tendsto_natCast_atTop_atTop, pμ, hμ, he⟩
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp t) ε hε
  have := hn n le_rfl
  rw [Real.dist_eq] at this
  exact absurd (big n) (not_lt.mpr this.le)

section one

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function of the observable at time `i`, as a function of the start and the noise. -/
noncomputable def ob (h σ R d κ ν : ℝ) (φ : Y4 → ℝ) (e : E) (i : ℕ) (p : (E × Dir E) × (ℕ → E × E)) : ℝ :=
  φ (yy d R e (run (Φ h σ d κ ν) p.1 p.2 i))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Its autocorrelation at lag `k` when the start has the law `μ`. -/
noncomputable def ac (h σ R d κ ν : ℝ) (φ : Y4 → ℝ) (μ : Measure (E × Dir E)) (e : E) (k : ℕ) : ℝ :=
  corr (μ.prod (seqL (NL E))) (ob h σ R d κ ν φ e 0) (ob h σ R d κ ν φ e k)

variable {d κ ν : ℝ} {φ : Y4 → ℝ} {e : E}

theorem ob_meas (mφ : Measurable φ) (i : ℕ) : Measurable (ob h σ R d κ ν φ e i) :=
  mφ.comp ((yy_meas d R e).comp (measurable_run measurable_Φ i))

variable {μ : Measure (E × Dir E)} [IsProbabilityMeasure μ]

/-- Moments at time `i` are those of the start. -/
theorem ob_lint (mφ : Measurable φ) (hμ : Stationary h σ d κ ν μ) {q : ℝ → ℝ≥0∞} (mq : Measurable q) (i : ℕ) :
    ∫⁻ p, q (ob h σ R d κ ν φ e i p) ∂μ.prod (seqL (NL E)) = ∫⁻ s, q (φ (yy d R e s)) ∂μ := by
  have m : Measurable fun s : E × Dir E => q (φ (yy d R e s)) := mq.comp (mφ.comp (yy_meas d R e))
  conv_rhs => rw [← RadiusPair.run_marg (N := NL E) (measurable_Φ (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν)) hμ i]
  rw [lintegral_map m (measurable_run measurable_Φ i)]; rfl

theorem ob_memLp (mφ : Measurable φ) (hμ : Stationary h σ d κ ν μ) {B : ℝ}
    (hB : ∫⁻ s, ENNReal.ofReal (φ (yy d R e s) ^ 2) ∂μ ≤ ENNReal.ofReal B) (i : ℕ) :
    MemLp (ob h σ R d κ ν φ e i) 2 (μ.prod (seqL (NL E))) := by
  have m := ob_meas (h := h) (σ := σ) (R := R) (d := d) (κ := κ) (ν := ν) (e := e) mφ i
  rw [memLp_two_iff_integrable_sq m.aestronglyMeasurable]
  refine ⟨(m.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun p => sq_nonneg _)).mpr ?_⟩
  rw [ob_lint mφ hμ (q := fun y => ENNReal.ofReal (y ^ 2)) (by fun_prop) i]
  exact hB.trans_lt ENNReal.ofReal_lt_top

/-- Covariances do not depend on the time. -/
theorem ob_cov (mφ : Measurable φ) (hμ : Stationary h σ d κ ν μ) {B : ℝ}
    (hB : ∫⁻ s, ENNReal.ofReal (φ (yy d R e s) ^ 2) ∂μ ≤ ENNReal.ofReal B) (i k : ℕ) :
    cov[ob h σ R d κ ν φ e i, ob h σ R d κ ν φ e (i + k); μ.prod (seqL (NL E))] =
      cov[ob h σ R d κ ν φ e 0, ob h σ R d κ ν φ e k; μ.prod (seqL (NL E))] := by
  have m := fun i => ob_memLp (h := h) (σ := σ) (R := R) (d := d) (κ := κ) (ν := ν) (e := e) mφ hμ hB i
  have mΦ := measurable_Φ (E := E) (h := h) (σ := σ) (d := d) (κ := κ) (ν := ν)
  have mf : Measurable fun s : E × Dir E => φ (yy d R e s) := mφ.comp (yy_meas d R e)
  have m2 : StronglyMeasurable fun q : (E × Dir E) × (E × Dir E) => φ (yy d R e q.1) * φ (yy d R e q.2) :=
    ((mf.comp measurable_fst).mul (mf.comp measurable_snd)).stronglyMeasurable
  rw [covariance_eq_sub (m i) (m (i + k)), covariance_eq_sub (m 0) (m k)]
  have e1 := stat_pair (N := NL E) mΦ hμ m2 i k
  have e2 := stat_one (N := NL E) mΦ hμ mf.stronglyMeasurable
  have E2 : ∀ i, ∫ p, ob h σ R d κ ν φ e i p ∂μ.prod (seqL (NL E)) = ∫ s, φ (yy d R e s) ∂μ := e2
  have E1 : ∫ p, (ob h σ R d κ ν φ e i * ob h σ R d κ ν φ e (i + k)) p ∂μ.prod (seqL (NL E)) =
      ∫ p, (ob h σ R d κ ν φ e 0 * ob h σ R d κ ν φ e k) p ∂μ.prod (seqL (NL E)) := e1
  rw [E1, E2, E2, E2, E2]

/-- The variance does not depend on the time. -/
theorem ob_var (mφ : Measurable φ) (hμ : Stationary h σ d κ ν μ) {B : ℝ}
    (hB : ∫⁻ s, ENNReal.ofReal (φ (yy d R e s) ^ 2) ∂μ ≤ ENNReal.ofReal B) (i : ℕ) :
    Var[ob h σ R d κ ν φ e i; μ.prod (seqL (NL E))] = Var[ob h σ R d κ ν φ e 0; μ.prod (seqL (NL E))] := by
  rw [← covariance_self (ob_meas mφ i).aemeasurable, ← covariance_self (ob_meas mφ 0).aemeasurable]
  exact ob_cov mφ hμ hB i 0

/-- The autocorrelation is the covariance divided by the variance. -/
theorem ac_eq (mφ : Measurable φ) (hμ : Stationary h σ d κ ν μ) {B : ℝ}
    (hB : ∫⁻ s, ENNReal.ofReal (φ (yy d R e s) ^ 2) ∂μ ≤ ENNReal.ofReal B) (k : ℕ) :
    ac h σ R d κ ν φ μ e k = cov[ob h σ R d κ ν φ e 0, ob h σ R d κ ν φ e k; μ.prod (seqL (NL E))] /
      Var[ob h σ R d κ ν φ e 0; μ.prod (seqL (NL E))] := by
  rw [ac, corr, ob_var mφ hμ hB k, sqrt_mul_self (variance_nonneg _ _)]

end one

/-- The dimensions of the examples. -/
theorem exists_sq (S : Setup h σ T R) : ∃ (d κ ν : ℕ → ℝ) (N : ℕ)
    (μ : ∀ n, Measure (EuclideanSpace ℝ (Fin (n + N)) × Dir (EuclideanSpace ℝ (Fin (n + N))))) (e : ∀ n, EuclideanSpace ℝ (Fin (n + N))),
      Sq h σ T (fun n => EuclideanSpace ℝ (Fin (n + N))) d κ ν μ e ∧ ∀ n, Existence.Inv (μ n) := by
  obtain ⟨D₀, H⟩ := S.ex
  obtain ⟨N₀, hN⟩ := exists_nat_ge (D₀ ^ 2)
  obtain ⟨N, hN'⟩ : ∃ N, N = N₀ + 16 := ⟨_, rfl⟩
  have fin : ∀ n, Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + N))) = n + N := fun n => finrank_euclideanSpace_fin
  let d : ℕ → ℝ := fun n => √((n + N : ℕ) : ℝ)
  have dsq : ∀ n, d n ^ 2 = ((n + N : ℕ) : ℝ) := fun n => sq_sqrt (Nat.cast_nonneg _)
  have d0 : ∀ n, 0 ≤ d n := fun n => sqrt_nonneg _
  have d4 : ∀ n, 4 ≤ d n := fun n => by
    refine le_of_sq_le_sq ?_ (d0 n)
    rw [dsq]
    have : 16 ≤ n + N := by omega
    norm_num
    exact_mod_cast this
  have dp : ∀ n, 0 < d n := fun n => by linarith [d4 n]
  have dD : ∀ n, D₀ ≤ d n := fun n => by
    refine le_sqrt_of_sq_le (hN.trans ?_)
    exact_mod_cast (by omega : N₀ ≤ n + N)
  have νe : ∀ n, (√T / d n) ^ 2 * d n ^ 2 - T = 0 := fun n => by
    have := (dp n).ne'
    rw [div_pow, sq_sqrt S.hT]; field_simp; ring
  have P : ∀ n, Par (EuclideanSpace ℝ (Fin (n + N))) h σ T (d n) (d n ^ 2 / (d n ^ 2 - 1)) (√T / d n) := fun n =>
    ⟨S.h0, S.hσ, S.hT, d0 n, by rw [dsq, fin], by rw [fin]; omega, rfl, by have := dp n; positivity, by rw [νe, abs_zero]; exact zero_le_one⟩
  choose μ pμ hμ iμ using fun n => H _ (d n) _ _ (P n) (dD n)
  refine ⟨d, _, _, N, μ, fun n => EuclideanSpace.single ⟨0, by omega⟩ 1, ⟨P, ?_, ?_, pμ, hμ,
    fun n => by simp⟩, iμ⟩
  · have : (fun n => (√T / d n) ^ 2 * d n ^ 2) = fun _ => T := funext fun n => by linarith [νe n]
    rw [this]; exact tendsto_const_nhds
  exact tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))

set_option maxHeartbeats 1000000 in
/-- **Autocorrelation times of a function of the observable.** -/
theorem times (S : Setup h σ T R) (HC : Common h σ T R) {φ : Y4 → ℝ} (mφ : Measurable φ) (hφ : ∀ y, |φ y| ≤ 1 + ‖y‖ ^ 2) {r : ℕ → ℝ} {V : ℝ} (V0 : 0 < V)
    (H : ∀ (E : ℕ → Type) [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]
      [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)] (d κ ν : ℕ → ℝ) (μ : ∀ i, Measure (E i × Dir (E i))) (e : ∀ i, E i),
        Sq h σ T E d κ ν μ e → ∀ k, Tendsto (fun i => ac h σ R (d i) (κ i) (ν i) φ (μ i) (e i) k) atTop (𝓝 (r k)) ∧
          Tendsto (fun i => Var[ob h σ R (d i) (κ i) (ν i) φ (e i) 0; (μ i).prod (seqL (NL (E i)))]) atTop (𝓝 V)) :
    ∃ C θ D₀ δ : ℝ, 0 < C ∧ 0 < θ ∧ θ < 1 ∧ 0 < δ ∧ (∀ k, |r k| ≤ C * θ ^ k) ∧
      (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
        (d κ ν : ℝ), Par E h σ T d κ ν → D₀ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ → ∀ μ : Measure (E × Dir E),
          IsProbabilityMeasure μ → Stationary h σ d κ ν μ → ∀ e : E, ‖e‖ = 1 → V / 2 ≤ Var[ob h σ R d κ ν φ e 0; μ.prod (seqL (NL E))] ∧ ac h σ R d κ ν φ μ e 0 = 1 ∧
            (∀ i, MemLp (ob h σ R d κ ν φ e i) 2 (μ.prod (seqL (NL E)))) ∧ (∀ k, |ac h σ R d κ ν φ μ e k| ≤ C * θ ^ k) ∧ ∀ K : ℕ, K ≠ 0 →
              |K * Var[fun p => (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, ob h σ R d κ ν φ e i p; μ.prod (seqL (NL E))] /
                Var[ob h σ R d κ ν φ e 0; μ.prod (seqL (NL E))] - iat (ac h σ R d κ ν φ μ e)| ≤ C / K) ∧
      ∀ ε : ℝ, 0 < ε → ∃ D₁ δ₁ : ℝ, 0 < δ₁ ∧ ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        [MeasurableSpace E] [BorelSpace E] (d κ ν : ℝ), Par E h σ T d κ ν → D₁ ≤ d → |ν ^ 2 * d ^ 2 - T| ≤ δ₁ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
          Stationary h σ d κ ν μ → ∀ e : E, ‖e‖ = 1 → |iat (ac h σ R d κ ν φ μ e) - iat r| ≤ ε := by
  obtain ⟨C₁, θ, B, D₁, δ₁, C10, θ0, θ1, B0, δ10, H1⟩ := covariances S HC (p := 2) two_ne_zero
  obtain ⟨D₂, δ₂, δ20, H2⟩ := unif (h := h) (σ := σ) (T := T)
    (fun E _ _ _ _ _ d κ ν μ e => Var[ob h σ R d κ ν φ e 0; μ.prod (seqL (NL E))])
    (fun E _ _ _ _ _ d κ ν μ e s => (H E d κ ν μ e s 0).2) (half_pos V0)
  have t1 : 0 < 1 - θ := by linarith
  obtain ⟨C₂, hC₂⟩ : ∃ C₂, C₂ = C₁ / (V / 2) := ⟨_, rfl⟩
  have C20 : 0 < C₂ := by rw [hC₂]; positivity
  -- the bound for one chain
  have one : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (d κ ν : ℝ), Par E h σ T d κ ν → max D₁ D₂ ≤ d ∧ |ν ^ 2 * d ^ 2 - T| ≤ min δ₁ δ₂ → ∀ μ : Measure (E × Dir E), IsProbabilityMeasure μ →
        Stationary h σ d κ ν μ → ∀ e : E, ‖e‖ = 1 → V / 2 ≤ Var[ob h σ R d κ ν φ e 0; μ.prod (seqL (NL E))] ∧
          ac h σ R d κ ν φ μ e 0 = 1 ∧ (∀ i, MemLp (ob h σ R d κ ν φ e i) 2 (μ.prod (seqL (NL E)))) ∧
          (∀ k, |ac h σ R d κ ν φ μ e k| ≤ C₂ * θ ^ k) ∧ ∀ K : ℕ, K ≠ 0 →
            |K * Var[fun p => (K : ℝ)⁻¹ * ∑ i ∈ Finset.range K, ob h σ R d κ ν φ e i p; μ.prod (seqL (NL E))] /
              Var[ob h σ R d κ ν φ e 0; μ.prod (seqL (NL E))] - iat (ac h σ R d κ ν φ μ e)| ≤ 2 * C₂ / (1 - θ) ^ 2 / K := by
    intro E _ _ _ _ _ d κ ν P hd μ pμ hμ e he
    obtain ⟨mB, cb⟩ := H1 E d κ ν P ((le_max_left _ _).trans hd.1) (hd.2.trans (min_le_left _ _)) e he μ pμ hμ
    have v := H2 E d κ ν P ((le_max_right _ _).trans hd.1) (hd.2.trans (min_le_right _ _)) μ pμ hμ e he
    have hv : V / 2 ≤ Var[ob h σ R d κ ν φ e 0; μ.prod (seqL (NL E))] := by linarith [(abs_le.mp v).1]
    have vp : 0 < Var[ob h σ R d κ ν φ e 0; μ.prod (seqL (NL E))] := by linarith
    have hB : ∫⁻ s, ENNReal.ofReal (φ (yy d R e s) ^ 2) ∂μ ≤ ENNReal.ofReal (2 + 2 * B) := by
      have pt : ∀ s, ENNReal.ofReal (φ (yy d R e s) ^ 2) ≤ ENNReal.ofReal 2 + ENNReal.ofReal 2 * ENNReal.ofReal ((‖yy d R e s‖ ^ 2) ^ 2) :=
        fun s => by
          rw [← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_add two_pos.le (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have := pow_le_pow_left₀ (abs_nonneg _) (hφ (yy d R e s)) 2
          rw [sq_abs] at this
          nlinarith [sq_nonneg (‖yy d R e s‖ ^ 2 - 1)]
      refine (lintegral_mono pt).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_add two_pos.le (by positivity), ENNReal.ofReal_mul two_pos.le]
      gcongr
    have ce := fun k => ac_eq (h := h) (σ := σ) (R := R) (κ := κ) (ν := ν) (e := e) mφ hμ hB k
    have r0 : ac h σ R d κ ν φ μ e 0 = 1 := by
      rw [ce, covariance_self (ob_meas mφ 0).aemeasurable, div_self vp.ne']
    have bd : ∀ k, |ac h σ R d κ ν φ μ e k| ≤ C₂ * θ ^ k := fun k => by
      have c := cb φ φ mφ mφ hφ hφ 0 k
      rw [zero_add] at c
      rw [ce, abs_div, abs_of_pos vp, div_le_iff₀ vp]
      refine c.trans ?_
      have : C₁ * θ ^ k = C₂ * θ ^ k * (V / 2) := by rw [hC₂]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_left hv (by positivity)
    refine ⟨hv, r0, fun i => ob_memLp mφ hμ hB i, bd, fun K hK => ?_⟩
    exact IatMean.var_mean (fun i => ob_memLp mφ hμ hB i) vp
      (fun i k => by rw [ob_cov mφ hμ hB i k, ce, mul_div_cancel₀ _ vp.ne']) r0 θ1 θ0.le C20.le bd hK
  -- the bound for the limit
  have lb : ∀ k, |r k| ≤ C₂ * θ ^ k := fun k => by
    obtain ⟨d, κ, ν, N, μ, e, s, -⟩ := exists_sq S
    refine le_of_tendsto (H _ d κ ν μ e s k).1.abs ((s.ev (max D₁ D₂) (lt_min δ10 δ20)).mono fun i hi => ?_)
    exact (one _ (d i) (κ i) (ν i) (s.par i) hi (μ i) (s.prob i) (s.stat i) (e i) (s.unit i)).2.2.2.1 k
  obtain ⟨C, hC⟩ : ∃ C, C = max C₂ (2 * C₂ / (1 - θ) ^ 2) := ⟨_, rfl⟩
  have m1 : C₂ ≤ C := by rw [hC]; exact le_max_left _ _
  have m2 : 2 * C₂ / (1 - θ) ^ 2 ≤ C := by rw [hC]; exact le_max_right _ _
  refine ⟨C, θ, max D₁ D₂, min δ₁ δ₂, C20.trans_le m1, θ0, θ1, lt_min δ10 δ20, fun k => (lb k).trans (by gcongr), ?_, fun ε hε => ?_⟩
  · intro E _ _ _ _ _ d κ ν P hd hν μ pμ hμ e he
    obtain ⟨a1, a2, a0, a3, a4⟩ := one E d κ ν P ⟨hd, hν⟩ μ pμ hμ e he
    refine ⟨a1, a2, a0, fun k => (a3 k).trans (by gcongr), fun K hK => (a4 K hK).trans ?_⟩
    have K0 : (0 : ℝ) < K := by exact_mod_cast Nat.pos_of_ne_zero hK
    gcongr
  · refine unif (h := h) (σ := σ) (T := T) (fun E _ _ _ _ _ d κ ν μ e => iat (ac h σ R d κ ν φ μ e))
      (fun E _ _ _ _ _ d κ ν μ e s => Metric.tendsto_atTop'.mpr fun ε hε => ?_) hε
    obtain ⟨n, δ, δ0, cl⟩ := IatMean.iat_close θ1 θ0.le C20.le (half_pos hε)
    have ev : ∀ᶠ i in atTop, ∀ k ∈ Finset.range n, |ac h σ R (d i) (κ i) (ν i) φ (μ i) (e i) k - r k| ≤ δ :=
      (Finset.eventually_all _).mpr fun k _ => by
        have := (Metric.tendsto_nhds.mp (H E d κ ν μ e s k).1) δ δ0
        exact this.mono fun i hi => by rw [← Real.dist_eq]; exact hi.le
    obtain ⟨i₀, hi⟩ := eventually_atTop.mp (ev.and (s.ev (max D₁ D₂) (lt_min δ10 δ20)))
    refine ⟨i₀, fun i hi' => ?_⟩
    obtain ⟨b1, b2⟩ := hi i hi'.le
    rw [Real.dist_eq]
    refine (cl _ _ ((one _ (d i) (κ i) (ν i) (s.par i) b2 (μ i) (s.prob i) (s.stat i) (e i) (s.unit i)).2.2.2.1) lb
      fun k hk => b1 k (Finset.mem_range.mpr hk)).trans_lt (by linarith)

end RTS.ObsTimes
