import RTS.Basics.LinearChains.ConvergenceInProbability
import RTS.Dynamics.LinearLangevin.LangevinAutocorrelation

/-!
# Correlations under convergence in law (paper: `thm:limit-chain`(iii), `thm:unadjusted`)

`mean_lim`: if laws converge weakly and `f²` has bounded means, the means of the continuous function `f` converge. `corr_lim`:
the correlation of two variables converges if their joint law converges weakly and their fourth moments are bounded.
-/

open MeasureTheory Measure ProbabilityTheory Filter Topology
open scoped ENNReal

namespace RTS.RadiusCorr

open Langevin

/-- The joint law of two variables. -/
noncomputable def pairL {Ξ : Type*} [MeasurableSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q] (X Y : Ξ → ℝ) :
    ProbabilityMeasure (ℝ × ℝ) := ⟨Q.map fun ω => (X ω, Y ω), inferInstance⟩

/-- The truncation at height `M`. -/
noncomputable def clip (M x : ℝ) : ℝ := max (-M) (min x M)

theorem clip_cont (M : ℝ) : Continuous (clip M) := by unfold clip; fun_prop

theorem clip_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |clip M x| ≤ M := by
  unfold clip
  rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩

theorem clip_sub {M : ℝ} (hM : 0 < M) (x : ℝ) : |x - clip M x| ≤ x ^ 2 / M := by
  unfold clip
  have q : 0 ≤ x ^ 2 / M := by positivity
  rcases le_total x M with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total (-M) x with h2 | h2
    · rw [max_eq_right h2, sub_self, abs_zero]; exact q
    · rw [max_eq_left h2, abs_of_nonpos (by linarith), le_div_iff₀ hM]; nlinarith
  · rw [min_eq_right h1, max_eq_right (by linarith), abs_of_nonneg (by linarith), le_div_iff₀ hM]; nlinarith

section mean

variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]

theorem trunc {P : Measure Z} [IsProbabilityMeasure P] {f : Z → ℝ} (hf : Continuous f) {B : ℝ} (B0 : 0 ≤ B)
    (hB : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P ≤ ENNReal.ofReal B) {M : ℝ} (hM : 0 < M) :
    Integrable f P ∧ |∫ z, f z ∂P - ∫ z, clip M (f z) ∂P| ≤ B / M := by
  have mf : AEStronglyMeasurable f P := hf.measurable.aestronglyMeasurable
  have I2 : Integrable (fun z => f z ^ 2) P := by
    refine ⟨(hf.pow 2).measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (lintegral_mono fun z => le_of_eq ?_) (hB.trans_lt ENNReal.ofReal_lt_top)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
  have I1 : Integrable f P := ((memLp_two_iff_integrable_sq mf).mpr I2).integrable (by norm_num)
  have Ic : Integrable (fun z => clip M (f z)) P :=
    Integrable.of_bound ((clip_cont M).comp hf).measurable.aestronglyMeasurable M (.of_forall fun z => by
      rw [Real.norm_eq_abs]; exact clip_le hM.le _)
  refine ⟨I1, ?_⟩
  rw [← integral_sub I1 Ic]
  have h1 : ∫ z, f z ^ 2 ∂P ≤ B := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun z => sq_nonneg _) (hf.pow 2).measurable.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal B0 hB
  calc |∫ z, (f z - clip M (f z)) ∂P| ≤ ∫ z, f z ^ 2 / M ∂P :=
        norm_integral_le_of_norm_le (I2.div_const M) (.of_forall fun z => by rw [Real.norm_eq_abs]; exact clip_sub hM _)
    _ = (∫ z, f z ^ 2 ∂P) / M := integral_div _ _
    _ ≤ B / M := by gcongr

/-- **Means under weak convergence.** -/
theorem mean_lim {π : ℕ → ProbabilityMeasure Z} {π₀ : ProbabilityMeasure Z} (h : Tendsto π atTop (𝓝 π₀)) {f : Z → ℝ}
    (hf : Continuous f) {B : ℝ} (hB : ∀ᶠ i in atTop, ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂(π i : Measure Z) ≤ ENNReal.ofReal B)
    (hB0 : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂(π₀ : Measure Z) ≤ ENNReal.ofReal B) :
    Tendsto (fun i => ∫ z, f z ∂(π i : Measure Z)) atTop (𝓝 (∫ z, f z ∂(π₀ : Measure Z))) := by
  wlog B0 : 0 ≤ B generalizing B
  · refine this (B := 0) ?_ ?_ le_rfl
    · rw [ENNReal.ofReal_of_nonpos (by linarith)] at hB; simpa using hB
    · rw [ENNReal.ofReal_of_nonpos (by linarith)] at hB0; simpa using hB0
  refine Metric.tendsto_atTop'.mpr fun ε hε => ?_
  obtain ⟨M, hM⟩ : ∃ M, M = 4 * (B + 1) / ε := ⟨_, rfl⟩
  have M0 : 0 < M := by rw [hM]; positivity
  have bm : B / M ≤ ε / 4 := by
    rw [hM, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  let g : BoundedContinuousFunction Z ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun z => clip M (f z))
    ((clip_cont M).comp hf) M fun z => by rw [Real.norm_eq_abs]; exact clip_le M0.le _
  have lim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) g
  obtain ⟨n1, h1⟩ := (Metric.tendsto_atTop.mp lim) (ε / 4) (by positivity)
  obtain ⟨n2, h2⟩ := eventually_atTop.mp hB
  refine ⟨max n1 n2, fun n hn => ?_⟩
  have a := h1 n ((le_max_left _ _).trans hn.le)
  have b := (trunc hf B0 (h2 n ((le_max_right _ _).trans hn.le)) M0).2
  have c := (trunc hf B0 hB0 M0).2
  rw [Real.dist_eq] at a ⊢
  have ga : ∀ P : Measure Z, ∫ z, g z ∂P = ∫ z, clip M (f z) ∂P := fun P => rfl
  rw [ga, ga] at a
  rw [abs_le] at b c
  rw [abs_lt] at a ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

end mean

/-- The bound of the second moments of the functions that are used for a correlation. -/
theorem poly_bound (x y : ℝ) : x ^ 2 ≤ 1 + x ^ 4 + y ^ 4 ∧ y ^ 2 ≤ 1 + x ^ 4 + y ^ 4 ∧ (x * y) ^ 2 ≤ 1 + x ^ 4 + y ^ 4 ∧
    (x ^ 2) ^ 2 ≤ 1 + x ^ 4 + y ^ 4 ∧ (y ^ 2) ^ 2 ≤ 1 + x ^ 4 + y ^ 4 := by
  have a : (x ^ 2) ^ 2 = x ^ 4 := by ring
  have b : (y ^ 2) ^ 2 = y ^ 4 := by ring
  have p := sq_nonneg (x ^ 2)
  have q := sq_nonneg (y ^ 2)
  refine ⟨?_, ?_, ?_, by linarith, by linarith⟩
  · nlinarith [sq_nonneg (x ^ 2 - 1)]
  · nlinarith [sq_nonneg (y ^ 2 - 1)]
  · nlinarith [sq_nonneg (x ^ 2 - y ^ 2)]

/-- The second moments of `x, y, x y, x², y²` are bounded by the fourth moments. -/
theorem bound {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] {B : ℝ} (B0 : 0 ≤ B)
    (hX : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.1 ^ 4) ∂P ≤ ENNReal.ofReal B)
        (hY : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.2 ^ 4) ∂P ≤ ENNReal.ofReal B)
    {f : ℝ × ℝ → ℝ} (hf : ∀ z, f z ^ 2 ≤ 1 + z.1 ^ 4 + z.2 ^ 4) :
    ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P ≤ ENNReal.ofReal (1 + B + B) := by
  have p1 : ∀ z : ℝ × ℝ, 0 ≤ z.1 ^ 4 := fun z => by positivity
  have p2 : ∀ z : ℝ × ℝ, 0 ≤ z.2 ^ 4 := fun z => by positivity
  calc ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P
      ≤ ∫⁻ z : ℝ × ℝ, (1 + ENNReal.ofReal (z.1 ^ 4) + ENNReal.ofReal (z.2 ^ 4)) ∂P := lintegral_mono fun z => by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (p1 z), ← ENNReal.ofReal_add (by linarith [p1 z]) (p2 z)]
        exact ENNReal.ofReal_le_ofReal (hf z)
    _ = 1 + ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.1 ^ 4) ∂P + ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.2 ^ 4) ∂P := by
        rw [lintegral_add_right _ (by fun_prop), lintegral_add_right _ (by fun_prop)]; simp
    _ ≤ _ := by
        rw [ENNReal.ofReal_add (by linarith) B0, ENNReal.ofReal_add zero_le_one B0, ENNReal.ofReal_one]
        gcongr

theorem memLp_two {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] {f : ℝ × ℝ → ℝ} (mf : Measurable f) {B : ℝ}
    (h : ∫⁻ z, ENNReal.ofReal (f z ^ 2) ∂P ≤ ENNReal.ofReal B) : MemLp f 2 P := by
  refine (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr ⟨(mf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  refine lt_of_le_of_lt (lintegral_mono fun z => le_of_eq ?_) (h.trans_lt ENNReal.ofReal_lt_top)
  rw [Real.norm_of_nonneg (sq_nonneg _)]

/-- The correlation of the two coordinates in terms of means. -/
theorem corr_eq {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P] {B : ℝ} (B0 : 0 ≤ B)
    (hX : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.1 ^ 4) ∂P ≤ ENNReal.ofReal B)
        (hY : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.2 ^ 4) ∂P ≤ ENNReal.ofReal B) :
    corr P Prod.fst Prod.snd = (∫ z, z.1 * z.2 ∂P - (∫ z, z.1 ∂P) * ∫ z, z.2 ∂P) /
      √((∫ z, z.1 ^ 2 ∂P - (∫ z, z.1 ∂P) ^ 2) * (∫ z, z.2 ^ 2 ∂P - (∫ z, z.2 ∂P) ^ 2)) := by
  have m1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P := memLp_two measurable_fst (bound B0 hX hY fun z => (poly_bound z.1 z.2).1)
  have m2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P := memLp_two measurable_snd (bound B0 hX hY fun z => (poly_bound z.1 z.2).2.1)
  rw [corr, covariance_eq_sub m1 m2, variance_eq_sub m1, variance_eq_sub m2]
  rfl

/-- The correlation depends on the joint law only. -/
theorem corr_map {Ξ : Type*} [MeasurableSpace Ξ] {Q : Measure Ξ} {X Y : Ξ → ℝ} (mX : Measurable X) (mY : Measurable Y) :
    corr (Q.map fun ω => (X ω, Y ω)) Prod.fst Prod.snd = corr Q X Y := by
  have m : AEMeasurable (fun ω => (X ω, Y ω)) Q := (mX.prodMk mY).aemeasurable
  rw [corr, corr, covariance_map measurable_fst.aestronglyMeasurable measurable_snd.aestronglyMeasurable m,
    variance_map measurable_fst.aemeasurable m, variance_map measurable_snd.aemeasurable m]
  rfl

/-- **Correlations under weak convergence.** -/
theorem corr_lim {Ξ : ℕ → Type*} [∀ i, MeasurableSpace (Ξ i)] {Q : ∀ i, Measure (Ξ i)} [∀ i, IsProbabilityMeasure (Q i)]
    {X Y : ∀ i, Ξ i → ℝ} (mX : ∀ i, Measurable (X i)) (mY : ∀ i, Measurable (Y i)) {π₀ : ProbabilityMeasure (ℝ × ℝ)}
    (h : Tendsto (fun i => pairL (Q i) (X i) (Y i)) atTop (𝓝 π₀)) {B : ℝ}
    (hX : ∀ᶠ i in atTop, ∫⁻ ω, ENNReal.ofReal (X i ω ^ 4) ∂Q i ≤ ENNReal.ofReal B)
    (hY : ∀ᶠ i in atTop, ∫⁻ ω, ENNReal.ofReal (Y i ω ^ 4) ∂Q i ≤ ENNReal.ofReal B)
    (hX0 : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.1 ^ 4) ∂(π₀ : Measure (ℝ × ℝ)) ≤ ENNReal.ofReal B)
    (hY0 : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.2 ^ 4) ∂(π₀ : Measure (ℝ × ℝ)) ≤ ENNReal.ofReal B)
    (v1 : 0 < ∫ z, z.1 ^ 2 ∂(π₀ : Measure (ℝ × ℝ)) - (∫ z, z.1 ∂(π₀ : Measure (ℝ × ℝ))) ^ 2)
    (v2 : 0 < ∫ z, z.2 ^ 2 ∂(π₀ : Measure (ℝ × ℝ)) - (∫ z, z.2 ∂(π₀ : Measure (ℝ × ℝ))) ^ 2) :
    Tendsto (fun i => corr (Q i) (X i) (Y i)) atTop (𝓝 (corr (π₀ : Measure (ℝ × ℝ)) Prod.fst Prod.snd)) := by
  wlog B0 : 0 ≤ B generalizing B
  · have e : ENNReal.ofReal B = ENNReal.ofReal 0 := by rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_zero]
    rw [e] at hX hY hX0 hY0
    exact this hX hY hX0 hY0 le_rfl
  obtain ⟨π, hπ⟩ : ∃ π : ℕ → ProbabilityMeasure (ℝ × ℝ), π = fun i => pairL (Q i) (X i) (Y i) := ⟨_, rfl⟩
  rw [← hπ] at h
  have eπ : ∀ i, (π i : Measure (ℝ × ℝ)) = (Q i).map fun ω => (X i ω, Y i ω) := fun i => by rw [hπ]; rfl
  have m : ∀ i, Measurable fun ω => (X i ω, Y i ω) := fun i => (mX i).prodMk (mY i)
  have hX' : ∀ᶠ i in atTop, ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.1 ^ 4) ∂(π i : Measure (ℝ × ℝ)) ≤ ENNReal.ofReal B :=
      hX.mono fun i hi => by
    rw [eπ, lintegral_map (by fun_prop) (m i)]; exact hi
  have hY' : ∀ᶠ i in atTop, ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (z.2 ^ 4) ∂(π i : Measure (ℝ × ℝ)) ≤ ENNReal.ofReal B :=
      hY.mono fun i hi => by
    rw [eπ, lintegral_map (by fun_prop) (m i)]; exact hi
  have lim : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → (∀ z, f z ^ 2 ≤ 1 + z.1 ^ 4 + z.2 ^ 4) →
      Tendsto (fun i => ∫ z, f z ∂(π i : Measure (ℝ × ℝ))) atTop (𝓝 (∫ z, f z ∂(π₀ : Measure (ℝ × ℝ)))) := fun {f} cf hf =>
    mean_lim h cf (B := 1 + B + B) (by filter_upwards [hX', hY'] with i a b; exact bound B0 a b hf) (bound B0 hX0 hY0 hf)
  have a1 := lim continuous_fst fun z => (poly_bound z.1 z.2).1
  have a2 := lim continuous_snd fun z => (poly_bound z.1 z.2).2.1
  have a3 := lim (continuous_fst.mul continuous_snd) fun z => (poly_bound z.1 z.2).2.2.1
  have a4 := lim (continuous_fst.pow 2) fun z => (poly_bound z.1 z.2).2.2.2.1
  have a5 := lim (continuous_snd.pow 2) fun z => (poly_bound z.1 z.2).2.2.2.2
  have fin := (a3.sub (a1.mul a2)).div (((a4.sub (a1.pow 2)).mul (a5.sub (a2.pow 2))).sqrt)
      (Real.sqrt_pos.mpr (mul_pos v1 v2)).ne'
  rw [corr_eq B0 hX0 hY0]
  refine fin.congr' ?_
  filter_upwards [hX', hY'] with i a b
  rw [← corr_map (mX i) (mY i), ← eπ, corr_eq B0 a b]
  rfl

end RTS.RadiusCorr
