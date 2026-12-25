import RTS.LargeData.AllTimes.AllTimesFromOneStep
import RTS.LargeData.AllTimes.LongLangevinLyapunov
import RTS.Accuracy.Contraction.ContractionAutocorrelation
/-!
# Long runs on strongly log-concave targets (paper: `thm:long-langevin`)

The ray tracer `rayP` with noisy scores and partial refreshes and the reference chain `refP`, which keeps the law `π ⊗ N(0, I)`, use the same random
input. The numbers `k` of the inequality for one step (`LngDefs.Num.Step`) are a hypothesis here.

* `long_of`: the mean of `min 1 gap` after `n` steps is at most `κ (cA (1/D + h²) + cB p · n h · (1/D + h²)^p)`, for every `n` and `p ≥ 1`.
* `Obs`: the test functions, `|f(x) - f(y)| ≤ min{1, |x - y|/√D}`. The mean of such a function over the coordinates is an example (`coord_mean`).
* `near_of`: the means of a test function under the two chains.
* `stat_of`: from the start `π ⊗ Unif` the mean of a test function stays close to its mean under `π`.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.LngMain
open Sampler GelScore GelRay GelPrRay LngDefs LngClose
open GelRun (run_joint run_pres)
open GelMain (start start_meas start_law)
open CostSequential (draws)
open GrowRuns (run)

/-! ### Means of test functions -/

section means
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}

/-- The mean of a function of a measure preserving map. -/
theorem mp_int {T : Ω → Ω'} (hT : MeasurePreserving T P Q) {g : Ω' → ℝ} (mg : Measurable g) : ∫ o, g (T o) ∂P = ∫ y, g y ∂Q := by
  rw [← hT.map_eq, integral_map hT.measurable.aemeasurable mg.aestronglyMeasurable]

/-- The squared difference of two means is at most the mean squared difference. -/
theorem two_means [IsProbabilityMeasure P] {A B : Ω → ℝ} (mA : Measurable A) (mB : Measurable B) (iA : Integrable A P) (iB : Integrable B P) :
    ENNReal.ofReal ((∫ o, A o ∂P - ∫ o, B o ∂P) ^ 2) ≤ ∫⁻ o, ENNReal.ofReal ((A o - B o) ^ 2) ∂P := by
  rw [← integral_sub iA iB]
  exact RateEss.jens (mA.sub mB)

end means

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- **The test functions**: measurable functions of the position with `|f(x) - f(y)| ≤ min{1, |x - y|/√D}`. -/
structure Obs [MeasurableSpace E] (f : E → ℝ) : Prop where
  meas : Measurable f
  lip : ∀ x y, |f x - f y| ≤ min 1 (‖x - y‖ / √dd)

/-- An average over the coordinates of a function of one variable is a test function. -/
theorem coord_mean {ι : Type*} [Fintype ι] [Nonempty ι] {g : ℝ → ℝ} (h : ∀ a b, |g a - g b| ≤ min 1 |a - b|) :
    Obs (E := EuclideanSpace ℝ ι) fun x => (∑ i, g (x i)) / Fintype.card ι := by
  have n0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have cg : Continuous g := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun a b => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]; exact (h a b).trans (min_le_right _ _)
  refine ⟨(Continuous.div_const (continuous_finsetSum _ fun i _ => cg.comp (by fun_prop)) _).measurable, fun x y => ?_⟩
  have e : (∑ i, g (x i)) / Fintype.card ι - (∑ i, g (y i)) / Fintype.card ι = (∑ i, (g (x i) - g (y i))) / Fintype.card ι := by
    rw [Finset.sum_sub_distrib]; ring
  have a : |∑ i, (g (x i) - g (y i))| ≤ ∑ i, |g (x i) - g (y i)| := Finset.abs_sum_le_sum_abs _ _
  rw [e, abs_div, abs_of_pos n0, finrank_euclideanSpace, div_le_iff₀ n0]
  refine le_trans a ?_
  rcases le_total 1 (‖x - y‖ / √(Fintype.card ι : ℝ)) with c | c
  · rw [min_eq_left c]
    refine (Finset.sum_le_sum fun i _ => (h _ _).trans (min_le_left _ _)).trans (le_of_eq ?_)
    simp
  · rw [min_eq_right c]
    have q : (∑ i, |g (x i) - g (y i)|) ^ 2 ≤ Fintype.card ι * ‖x - y‖ ^ 2 := by
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
      rw [Finset.card_univ, EuclideanSpace.norm_sq_eq]
      gcongr with i
      exact (h _ _).trans (min_le_right _ _)
    have r : ‖x - y‖ / √(Fintype.card ι : ℝ) * Fintype.card ι = √(Fintype.card ι : ℝ) * ‖x - y‖ := by
      have := sqrt_pos.mpr n0
      field_simp
      rw [sq_sqrt n0.le]
    rw [r]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, sq_sqrt n0.le]; exact q

section obs
variable [MeasurableSpace E] {f : E → ℝ}

theorem Obs.sq (hf : Obs f) (z : Phase E) (w : E × E) : (f z.1 - f w.1) ^ 2 ≤ min 1 (gap z w) := by
  have D0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  have a := hf.lip z.1 w.1
  have b : (f z.1 - f w.1) ^ 2 ≤ (min 1 (‖z.1 - w.1‖ / √dd)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) a 2
  have t0 : 0 ≤ ‖z.1 - w.1‖ / √dd := by positivity
  have c0 : 0 ≤ min 1 (‖z.1 - w.1‖ / √dd) := le_min zero_le_one t0
  refine b.trans (le_min ?_ ?_)
  · exact pow_le_one₀ c0 (min_le_left _ _)
  · refine (pow_le_pow_left₀ c0 (min_le_right _ _) 2).trans ?_
    rw [div_pow, sq_sqrt D0, gap]
    gcongr
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem Obs.bdd (hf : Obs f) (x : E) : ‖f x‖ ≤ |f 0| + 1 := by
  have a := (hf.lip x 0).trans (min_le_left _ _)
  have b := abs_sub_abs_le_abs_sub (f x) (f 0)
  rw [Real.norm_eq_abs]; linarith

theorem Obs.int (hf : Obs f) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → E} (mX : Measurable X) :
    Integrable (fun o => f (X o)) P :=
  .of_bound (hf.meas.comp mX).aestronglyMeasurable (|f 0| + 1) (.of_forall fun o => hf.bdd _)

end obs

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {m M γ h c₁ c₂ : ℝ} {k : LngDefs.Num}

theorem good (ok : k.Ok m M γ) (m0 : 0 < m) (M0 : 0 < M) (g0 : 0 < γ) : Good k := by
  obtain ⟨-, -, lo0, hi1⟩ := LngForm.ok_facts ok m0 M0 g0
  exact ⟨lo0, by linarith, ok.c0, ok.c1, ok.δ0, ok.C0⟩

/-- **The ray tracer follows the reference chain for a long time.** This is the statement for numbers `k` with the inequality for one step. -/
theorem long_of (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (st : k.Step.{u} m M γ) (h0 : 0 < h) (h1 : h ≤ 1)
    (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) {κ : ℝ≥0∞} {μ : Measure (Phase E)} [SFinite μ] (hμ : μ ≤ κ • (law U).prod (unif E)) {p : ℕ}
    (p1 : 1 ≤ p) (n : ℕ) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (min 1 (gap (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) q.1 ω n)
        (run (refP s γ h c₁ c₂) (start q) ω n))) ∂draws ((stdGaussian E).prod (stdGaussian E)) ∂μ.prod (stdGaussian E) ≤
      κ * ENNReal.ofReal (cA k M * (1 / dd + h ^ 2) + cB k M p * (n * h) * (1 / dd + h ^ 2) ^ p) := by
  have M0 := T.M0
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  exact close T.toTar hD h0 h1 (rayP_meas T.cont) (refP_meas T.toTar.fld) (refP_pres T.toTar g0.le h0.le hs) (good ok T.m0 M0 g0)
    (LngForm.lyap_ge ok T.m0 M0 g0 D0) (LngForm.lyap_le ok T.m0 M0 g0 D0)
    (fun z w hz q hq => st E U s T hD h c₁ c₂ h0 h1 hc hs z w hz q hq) hμ p1 n

/-- The means of a test function under two chains with coupled starts. -/
theorem near_of {N : Type*} [MeasurableSpace N] {η : Measure N} [IsProbabilityMeasure η] {F : Phase E → N → Phase E} {G : E × E → N → E × E}
    (mF : Measurable fun q : Phase E × N => F q.1 q.2) (mG : Measurable fun q : (E × E) × N => G q.1 q.2) {μ : Measure (Phase E)}
    [IsProbabilityMeasure μ] {f : E → ℝ} (hf : Obs f) (n : ℕ) :
    ENNReal.ofReal ((∫ q, f (run F q.1 q.2 n).1 ∂μ.prod (draws η) -
        ∫ o, f (run G (start o.1) o.2 n).1 ∂(μ.prod (stdGaussian E)).prod (draws η)) ^ 2) ≤
      ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (min 1 (gap (run F q.1 ω n) (run G (start q) ω n))) ∂draws η ∂μ.prod (stdGaussian E) := by
  have mA : Measurable fun o : (Phase E × E) × (ℕ → N) => (run F o.1.1 o.2 n).1 :=
    measurable_fst.comp ((run_joint mF n).comp (measurable_fst.fst.prodMk measurable_snd))
  have mB : Measurable fun o : (Phase E × E) × (ℕ → N) => (run G (start o.1) o.2 n).1 :=
    measurable_fst.comp ((run_joint mG n).comp ((start_meas.comp measurable_fst).prodMk measurable_snd))
  have eA : ∫ q, f (run F q.1 q.2 n).1 ∂μ.prod (draws η) = ∫ o, f (run F o.1.1 o.2 n).1 ∂(μ.prod (stdGaussian E)).prod (draws η) :=
    (mp_int (measurePreserving_fst.prod (MeasurePreserving.id _)) (g := fun q : Phase E × (ℕ → N) => f (run F q.1 q.2 n).1)
      (hf.meas.comp (measurable_fst.comp (run_joint mF n)))).symm
  rw [eA]
  refine (two_means (A := fun o : (Phase E × E) × (ℕ → N) => f (run F o.1.1 o.2 n).1)
    (B := fun o : (Phase E × E) × (ℕ → N) => f (run G (start o.1) o.2 n).1) (hf.meas.comp mA) (hf.meas.comp mB) (hf.int mA) (hf.int mB)).trans ?_
  have m : Measurable fun o : (Phase E × E) × (ℕ → N) => ENNReal.ofReal ((f (run F o.1.1 o.2 n).1 - f (run G (start o.1) o.2 n).1) ^ 2) :=
    (((hf.meas.comp mA).sub (hf.meas.comp mB)).pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ m.aemeasurable]
  exact lintegral_mono fun q => lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (hf.sq _ _)

/-- **The bias from a stationary start.** -/
theorem stat_of (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (st : k.Step.{u} m M γ) (h0 : 0 < h) (h1 : h ≤ 1)
    (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) {f : E → ℝ} (hf : Obs f) {p : ℕ} (p1 : 1 ≤ p) (n : ℕ) :
    (∫ q, f (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) q.1 q.2 n).1
        ∂((law U).prod (unif E)).prod (draws ((stdGaussian E).prod (stdGaussian E))) - ∫ x, f x ∂law U) ^ 2 ≤
      cA k M * (1 / dd + h ^ 2) + cB k M p * (n * h) * (1 / dd + h ^ 2) ^ p := by
  haveI := T.prob
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have M0 := T.M0
  have go := good ok T.m0 M0 g0
  have A0 := cA_nonneg go M0.le
  have B0 := cB_nonneg go M0.le p
  have mG : Measurable fun q : (E × E) × (E × E) => refP s γ h c₁ c₂ q.1 q.2 := refP_meas T.toTar.fld
  have L := long_of T hD g0 ok st h0 h1 hc hs (κ := 1) (μ := (law U).prod (unif E)) (by rw [one_smul]) p1 n
  rw [one_mul] at L
  have eB : ∫ x, f x ∂law U = ∫ o, f (run (refP s γ h c₁ c₂) (start o.1) o.2 n).1
      ∂(((law U).prod (unif E)).prod (stdGaussian E)).prod (draws ((stdGaussian E).prod (stdGaussian E))) := by
    have a := (start_law (law U)).prod (MeasurePreserving.id (draws ((stdGaussian E).prod (stdGaussian E))))
    have b := run_pres mG (refP_pres T.toTar g0.le h0.le hs) n
    exact (mp_int (measurePreserving_fst.comp (b.comp a)) hf.meas).symm
  rw [eB, ← ENNReal.ofReal_le_ofReal_iff (by positivity)]
  exact (near_of (rayP_meas T.cont) mG hf n).trans L

end RTS.LngMain
