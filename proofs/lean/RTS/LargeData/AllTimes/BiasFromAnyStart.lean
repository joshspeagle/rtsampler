import RTS.LargeData.AllTimes.LongLangevinTheorem
import RTS.LargeData.AllTimes.ReferenceForgetsStart
/-!
# The bias from any start (paper: `thm:long-langevin`)

The start of the ray tracer has a density of at most `κ` with respect to `π ⊗ Unif`.

* `ref_mean`: the mean of a test function under the reference chain approaches its mean under `π`.
* `start_of`: the same for the ray tracer, up to the error of `LngMain.long_of`.
* `large_step`: for steps above `hr` the bounds hold because test functions vary by at most one.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.LngCor
open Sampler GelScore GelRay GelPrRay LngDefs LngClose LngMain LngFor LngTwo
open GelRun (run_joint run_pres)
open GelMain (start start_meas start_law)
open CostSequential (draws)
open GrowRuns (run)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- A test function varies by at most the distance of the states. -/
theorem sq2 [MeasurableSpace E] {f : E → ℝ} (hf : Obs f) (w w' : E × E) : (f w.1 - f w'.1) ^ 2 ≤ dst w w' := by
  have D0 : (0 : ℝ) ≤ dd := Nat.cast_nonneg _
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) ((hf.lip w.1 w'.1).trans (min_le_right _ _)) 2).trans ?_
  rw [div_pow, sq_sqrt D0, dst]
  gcongr
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Two squares. -/
theorem split_sq {a b c : ℝ} {x y : ℝ≥0∞} (h1 : ENNReal.ofReal ((a - b) ^ 2) ≤ x) (h2 : ENNReal.ofReal ((b - c) ^ 2) ≤ y) :
    ENNReal.ofReal ((a - c) ^ 2) ≤ 2 * x + 2 * y := by
  have e : (a - c) ^ 2 ≤ 2 * (a - b) ^ 2 + 2 * (b - c) ^ 2 := by nlinarith [sq_nonneg ((a - b) - (b - c))]
  refine (ENNReal.ofReal_le_ofReal e).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  gcongr

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {m M γ h c₁ c₂ : ℝ} {k : LngDefs.Num}

/-- **The reference chain from any start.** The start has a density of at most `κ` with respect to `π ⊗ N(0, I)`. -/
theorem ref_mean (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (h0 : 0 < h) (hh : h ≤ hr m M γ k.ε)
    (hs : c₁ ^ 2 + c₂ ^ 2 = 1) {κ : ℝ≥0∞} {ρ : Measure (E × E)} [IsProbabilityMeasure ρ] (hρ : ρ ≤ κ • (law U).prod (stdGaussian E)) {f : E → ℝ}
    (hf : Obs f) (n : ℕ) :
    ENNReal.ofReal ((∫ q, f (run (refP s γ h c₁ c₂) q.1 q.2 n).1 ∂ρ.prod (draws ((stdGaussian E).prod (stdGaussian E))) - ∫ x, f x ∂law U) ^ 2) ≤
      κ * ENNReal.ofReal (cF k * cD m M * (1 - rt m M γ k.ε * h) ^ n) := by
  haveI := T.prob
  obtain ⟨G, hG⟩ : ∃ G, G = refP s γ h c₁ c₂ := ⟨_, rfl⟩
  have mG : Measurable fun q : (E × E) × (E × E) => G q.1 q.2 := by rw [hG]; exact refP_meas T.toTar.fld
  have L := forget (c₁ := c₁) (c₂ := c₂) T hD g0 ok h0 hh hρ n
  rw [← hG] at L ⊢
  have pG : MeasurePreserving (fun q : (E × E) × (E × E) => G q.1 q.2)
      (((law U).prod (stdGaussian E)).prod ((stdGaussian E).prod (stdGaussian E))) ((law U).prod (stdGaussian E)) := by
    rw [hG]; exact refP_pres T.toTar g0.le h0.le hs
  have mA : Measurable fun o : ((E × E) × (E × E)) × (ℕ → E × E) => (run G o.1.1 o.2 n).1 :=
    measurable_fst.comp ((run_joint mG n).comp (measurable_fst.fst.prodMk measurable_snd))
  have mB : Measurable fun o : ((E × E) × (E × E)) × (ℕ → E × E) => (run G o.1.2 o.2 n).1 :=
    measurable_fst.comp ((run_joint mG n).comp (measurable_fst.snd.prodMk measurable_snd))
  have eA : ∫ q, f (run G q.1 q.2 n).1 ∂ρ.prod (draws ((stdGaussian E).prod (stdGaussian E))) = ∫ o, f (run G o.1.1 o.2 n).1 ∂(ρ.prod ((law U).prod (stdGaussian E))).prod (draws ((stdGaussian E).prod (stdGaussian E))) :=
    (mp_int (measurePreserving_fst.prod (MeasurePreserving.id _)) (g := fun q : (E × E) × (ℕ → E × E) => f (run G q.1 q.2 n).1)
      (hf.meas.comp (measurable_fst.comp (run_joint mG n)))).symm
  have eB : ∫ x, f x ∂law U = ∫ o, f (run G o.1.2 o.2 n).1 ∂(ρ.prod ((law U).prod (stdGaussian E))).prod (draws ((stdGaussian E).prod (stdGaussian E))) := by
    have a : MeasurePreserving (Prod.map Prod.snd id : ((E × E) × (E × E)) × (ℕ → E × E) → (E × E) × (ℕ → E × E))
      ((ρ.prod ((law U).prod (stdGaussian E))).prod (draws ((stdGaussian E).prod (stdGaussian E)))) (((law U).prod (stdGaussian E)).prod (draws ((stdGaussian E).prod (stdGaussian E)))) :=
      measurePreserving_snd.prod (MeasurePreserving.id _)
    exact (mp_int (measurePreserving_fst.comp ((run_pres mG pG n).comp a)) hf.meas).symm
  rw [eA, eB]
  refine (two_means (A := fun o : ((E × E) × (E × E)) × (ℕ → E × E) => f (run G o.1.1 o.2 n).1)
    (B := fun o : ((E × E) × (E × E)) × (ℕ → E × E) => f (run G o.1.2 o.2 n).1) (hf.meas.comp mA) (hf.meas.comp mB) (hf.int mA) (hf.int mB)).trans
    (le_trans ?_ L)
  have m : Measurable fun o : ((E × E) × (E × E)) × (ℕ → E × E) => ENNReal.ofReal ((f (run G o.1.1 o.2 n).1 - f (run G o.1.2 o.2 n).1) ^ 2) :=
    (((hf.meas.comp mA).sub (hf.meas.comp mB)).pow_const 2).ennreal_ofReal
  rw [lintegral_prod _ m.aemeasurable]
  exact lintegral_mono fun q => lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (sq2 hf _ _)

/-- The start of the reference chain has the density of the start of the ray tracer. -/
theorem start_dens (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) {κ : ℝ≥0∞} {μ : Measure (Phase E)} [SFinite μ]
    (hμ : μ ≤ κ • (law U).prod (unif E)) : (μ.prod (stdGaussian E)).map start ≤ κ • (law U).prod (stdGaussian E) := by
  haveI := T.prob
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine (map_mono (Measure.prod_mono hμ le_rfl) start_meas).trans (le_of_eq ?_)
  rw [Measure.prod_smul_left, Measure.map_smul (hf := start_meas.aemeasurable), (start_law (law U)).map_eq]

/-- A probability measure with a density of at most `κ` has `κ ≥ 1`. -/
theorem one_le {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {κ : ℝ≥0∞} (h : μ ≤ κ • ν) :
    1 ≤ κ := by
  have := h Set.univ
  rwa [Measure.smul_apply, measure_univ, measure_univ, smul_eq_mul, mul_one] at this

/-- **Large steps.** Every number of at most one has the bound of the theorems if `h > hr`. -/
theorem large_step (ok : k.Ok m M γ) (m0 : 0 < m) (mM : m ≤ M) (hh : hr m M γ k.ε < h) {κ : ℝ≥0∞} (hκ : 1 ≤ κ) {x y : ℝ} (hx : x ≤ 1)
    (hy : 1 / hr m M γ k.ε ^ 2 * h ^ 2 ≤ y) : ENNReal.ofReal x ≤ κ * ENNReal.ofReal y := by
  obtain ⟨-, -, r0, -⟩ := consts m0 mM ok.ε0 ok.ε1
  have a : 1 ≤ 1 / hr m M γ k.ε ^ 2 * h ^ 2 := by
    rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]
    exact pow_le_pow_left₀ r0.le hh.le 2
  calc ENNReal.ofReal x ≤ 1 * ENNReal.ofReal y := by rw [one_mul]; exact ENNReal.ofReal_le_ofReal (hx.trans (a.trans hy))
    _ ≤ _ := mul_le_mul_left hκ _

/-- The constant of the stationary error in `start_of`. -/
noncomputable def cT (k : LngDefs.Num) (m M γ : ℝ) : ℝ := 2 * cA k M + 1 / hr m M γ k.ε ^ 2

/-- The difference of two means of a test function is at most one. -/
theorem means_one {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {f : E → ℝ} (hf : Obs f) {X : Ω → E} {Y : Ω' → E} (mX : Measurable X) (mY : Measurable Y) :
    (∫ o, f (X o) ∂P - ∫ o, f (Y o) ∂Q) ^ 2 ≤ 1 := by
  have iX := hf.int (P := P) mX
  have iY := hf.int (P := Q) mY
  have a : ∀ y, |∫ o, f (X o) ∂P - f y| ≤ 1 := fun y => by
    have e : ∫ o, f (X o) ∂P - f y = ∫ o, (f (X o) - f y) ∂P := by rw [integral_sub iX (integrable_const _)]; simp
    rw [e]
    refine (norm_integral_le_of_norm_le_const (μ := P) (f := fun o => f (X o) - f y) (C := 1) (.of_forall fun o => ?_)).trans
      (le_of_eq (by rw [one_mul, probReal_univ]))
    exact (hf.lip _ _).trans (min_le_left _ _)
  have b : |∫ o, f (X o) ∂P - ∫ o, f (Y o) ∂Q| ≤ 1 := by
    have e : ∫ o, f (X o) ∂P - ∫ o, f (Y o) ∂Q = ∫ y, (∫ o, f (X o) ∂P - f (Y y)) ∂Q := by rw [integral_sub (integrable_const _) iY]; simp
    rw [e]
    exact (norm_integral_le_of_norm_le_const (μ := Q) (f := fun y => ∫ o, f (X o) ∂P - f (Y y)) (C := 1) (.of_forall fun o => a (Y o))).trans
      (le_of_eq (by rw [one_mul, probReal_univ]))
  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) b

/-- **The bias from any start.** The start has a density of at most `κ` with respect to `π ⊗ Unif`. The first two terms are the error of
`LngMain.long_of`, and the last one is the memory of the start. -/
theorem start_of (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (st : k.Step.{u} m M γ) (h0 : 0 < h) (h1 : h ≤ 1)
    (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) {κ : ℝ≥0∞} {μ : Measure (Phase E)} [IsProbabilityMeasure μ] (hμ : μ ≤ κ • (law U).prod (unif E))
    {f : E → ℝ} (hf : Obs f) {p : ℕ} (p1 : 1 ≤ p) (n : ℕ) :
    ENNReal.ofReal ((∫ q, f (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) q.1 q.2 n).1
        ∂μ.prod (draws ((stdGaussian E).prod (stdGaussian E))) - ∫ x, f x ∂law U) ^ 2) ≤
      κ * ENNReal.ofReal (cT k m M γ * (1 / dd + h ^ 2) + 2 * cB k M p * (n * h) * (1 / dd + h ^ 2) ^ p +
        2 * (cF k * cD m M) * exp (-(rt m M γ k.ε * (n * h)))) := by
  haveI := T.prob
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have M0 := T.M0
  have go := good ok T.m0 M0 g0
  have A0 := cA_nonneg go M0.le
  have B0 := cB_nonneg go M0.le p
  have F0 := cF_pos ok T.m0 M0 g0
  have D1 := cD_pos T.m0 M0
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨-, -, r0, -⟩ := consts T.m0 T.mM ok.ε0 ok.ε1
  have mF : Measurable fun q : Phase E × (E × E) => rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd)) q.1 q.2 := rayP_meas T.cont
  have mG : Measurable fun q : (E × E) × (E × E) => refP s γ h c₁ c₂ q.1 q.2 := refP_meas T.toTar.fld
  rcases lt_or_ge (hr m M γ k.ε) h with hh | hh
  · refine large_step ok T.m0 T.mM hh (one_le hμ) (means_one hf (measurable_fst.comp (run_joint mF n)) measurable_id) ?_
    have x1 : 0 ≤ 2 * cA k M * (1 / dd + h ^ 2) + 1 / hr m M γ k.ε ^ 2 * (1 / dd) := by positivity
    have x2 : 0 ≤ 2 * cB k M p * (n * h) * (1 / dd + h ^ 2) ^ p + 2 * (cF k * cD m M) * exp (-(rt m M γ k.ε * (n * h))) := by positivity
    rw [cT]
    calc _ ≤ 1 / hr m M γ k.ε ^ 2 * h ^ 2 + (2 * cA k M * (1 / dd + h ^ 2) + 1 / hr m M γ k.ε ^ 2 * (1 / dd)) +
          (2 * cB k M p * (n * h) * (1 / dd + h ^ 2) ^ p + 2 * (cF k * cD m M) * exp (-(rt m M γ k.ε * (n * h)))) := by linarith
      _ = _ := by ring
  · obtain ⟨t0, t1⟩ := rate_le ok T.m0 T.mM h0 hh
    haveI : IsProbabilityMeasure ((μ.prod (stdGaussian E)).map start) :=
      (isProbabilityMeasure_map_iff start_meas.aemeasurable).mpr inferInstance
    have L := (near_of (F := rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) (η := (stdGaussian E).prod (stdGaussian E)) mF mG
      (μ := μ) hf n).trans (long_of T hD g0 ok st h0 h1 hc hs hμ p1 n)
    have R := ref_mean T hD g0 ok h0 hh hs (start_dens T hD hμ) hf n
    have e : ∫ q, f (run (refP s γ h c₁ c₂) q.1 q.2 n).1 ∂((μ.prod (stdGaussian E)).map start).prod (draws ((stdGaussian E).prod (stdGaussian E))) =
        ∫ o, f (run (refP s γ h c₁ c₂) (start o.1) o.2 n).1 ∂(μ.prod (stdGaussian E)).prod (draws ((stdGaussian E).prod (stdGaussian E))) := by
      have a : MeasurePreserving (start : Phase E × E → E × E) (μ.prod (stdGaussian E)) ((μ.prod (stdGaussian E)).map start) := ⟨start_meas, rfl⟩
      exact (mp_int (a.prod (MeasurePreserving.id _)) (g := fun q : (E × E) × (ℕ → E × E) => f (run (refP s γ h c₁ c₂) q.1 q.2 n).1)
        (hf.meas.comp (measurable_fst.comp (run_joint mG n)))).symm
    rw [e] at R
    refine (split_sq L R).trans ?_
    have ex : (1 - rt m M γ k.ε * h) ^ n ≤ exp (-(rt m M γ k.ε * (n * h))) := by
      refine (pow_le_pow_left₀ (by linarith) (one_sub_le_exp_neg _) n).trans (le_of_eq ?_)
      rw [← exp_nat_mul]; congr 1; ring
    have p0 : 0 ≤ (1 - rt m M γ k.ε * h) ^ n := pow_nonneg (by linarith) n
    have two : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by simp
    rw [mul_left_comm 2 κ, mul_left_comm 2 κ, ← mul_add, two, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ
    have y1 := mul_le_mul_of_nonneg_left ex (by positivity : 0 ≤ 2 * (cF k * cD m M))
    have y2 : 0 ≤ 1 / hr m M γ k.ε ^ 2 * (1 / dd + h ^ 2) := by positivity
    rw [cT]
    linarith

end RTS.LngCor
