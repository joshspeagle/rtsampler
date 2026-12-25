import RTS.LargeData.AllTimes.BiasFromAnyStart
import RTS.LargeData.AllTimes.StationaryRunSums
import RTS.LargeData.GaussianRates.NearGaussianExistence
/-!
# Averages along a run (paper: `thm:long-langevin`)

The average of a test function over the positions `x_1, …, x_N` of the ray tracer, from a start with a density of at most `κ`.

* `near`, `sum_sq`: two copies of the reference chain come together, so the second moment of a sum along its stationary run grows only
  linearly with the number of steps (`LngSum.stat_sum`).
* `avg_of`: the mean squared error of the average is at most
  `κ (cT (1/D + h²) + 2 cB p · N h · (1/D + h²)^p + cV / (N h))`.
-/
open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ENNReal Nat

namespace RTS.LngAvg
open Sampler GelScore GelRay GelPrRay LngDefs LngClose LngMain LngFor LngTwo LngCor LngRec BigCostPath LngSum RandomStep
open GelRun (run_joint run_pres)
open GelMain (start start_meas start_law)
open CostSequential (draws)
open GrowRuns (run)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "dd" => (Module.finrank ℝ E : ℝ)

section numbers

/-- The error of an average, split into the distance of two sequences and the error of the second one. -/
theorem avg_split {N : ℕ} (hN : 1 ≤ N) (A B g : ℕ → ℝ) (a : ℝ) (h : ∀ j, (A j - B j) ^ 2 ≤ g j) :
    ((∑ j ∈ range N, A j) / N - a) ^ 2 ≤ 2 / N * ∑ j ∈ range N, g j + 2 / N ^ 2 * (∑ j ∈ range N, (B j - a)) ^ 2 := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (∑ j ∈ range N, A j) / N - a = (∑ j ∈ range N, (A j - B j)) / N + (∑ j ∈ range N, (B j - a)) / N := by
    rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; field_simp; ring
  have c : (∑ j ∈ range N, (A j - B j)) ^ 2 ≤ N * ∑ j ∈ range N, g j := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    rw [card_range]
    gcongr with j
    exact h j
  have d : ((∑ j ∈ range N, (A j - B j)) / N) ^ 2 ≤ (∑ j ∈ range N, g j) / N := by
    rw [div_pow, div_le_div_iff₀ (by positivity) n0]
    calc _ ≤ (N * ∑ j ∈ range N, g j) * N := by gcongr
      _ = _ := by ring
  rw [e]
  calc _ ≤ 2 * ((∑ j ∈ range N, (A j - B j)) / N) ^ 2 + 2 * ((∑ j ∈ range N, (B j - a)) / N) ^ 2 := by
        nlinarith [sq_nonneg ((∑ j ∈ range N, (A j - B j)) / N - (∑ j ∈ range N, (B j - a)) / N)]
    _ ≤ 2 * ((∑ j ∈ range N, g j) / N) + 2 * ((∑ j ∈ range N, (B j - a)) / N) ^ 2 := by gcongr
    _ = _ := by ring

end numbers

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {m M γ h c₁ c₂ : ℝ} {k : LngDefs.Num}

/-- The two copies of `BigCostPath.Near` for the reference chain. -/
theorem near (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (h0 : 0 < h) (hh : h ≤ hr m M γ k.ε)
    {f : E → ℝ} (hf : Obs f) (a : ℝ) :
    Near ((stdGaussian E).prod (stdGaussian E)) (refP s γ h c₁ c₂) (fun w => f w.1 - a) √(cF k * cD m M) (rt m M γ k.ε * h)
      (((law U).prod (stdGaussian E)).prod ((law U).prod (stdGaussian E))) := by
  haveI := T.prob
  intro j
  have mG : Measurable fun q : (E × E) × (E × E) => refP s γ h c₁ c₂ q.1 q.2 := refP_meas T.toTar.fld
  have mT := two_meas mG mG
  have c0 := mul_pos (cF_pos ok T.m0 T.M0 g0) (cD_pos T.m0 T.M0)
  have e : (Pk2 ((stdGaussian E).prod (stdGaussian E)) (refP s γ h c₁ c₂) ^ j : Kernel ((E × E) × (E × E)) ((E × E) × (E × E))) ∘ₘ
      (((law U).prod (stdGaussian E)).prod ((law U).prod (stdGaussian E))) =
        ((((law U).prod (stdGaussian E)).prod ((law U).prod (stdGaussian E))).prod (draws ((stdGaussian E).prod (stdGaussian E)))).map
          (fun o => run (two (refP s γ h c₁ c₂) (refP s γ h c₁ c₂)) o.1 o.2 j) := (BigWinGlue.law_run mT _ j).symm
  have mg : Measurable fun q : (E × E) × (E × E) => ENNReal.ofReal ((f q.1.1 - a - (f q.2.1 - a)) ^ 2) :=
    ((((hf.meas.comp measurable_fst.fst).sub_const a).sub ((hf.meas.comp measurable_snd.fst).sub_const a)).pow_const 2).ennreal_ofReal
  have mr := run_joint mT j
  have mgr : Measurable fun o : ((E × E) × (E × E)) × (ℕ → E × E) =>
      ENNReal.ofReal ((f (run (two (refP s γ h c₁ c₂) (refP s γ h c₁ c₂)) o.1 o.2 j).1.1 - a -
        (f (run (two (refP s γ h c₁ c₂) (refP s γ h c₁ c₂)) o.1 o.2 j).2.1 - a)) ^ 2) := mg.comp mr
  rw [e, lintegral_map mg mr, sq_sqrt c0.le, lintegral_prod _ mgr.aemeasurable]
  have L := forget (c₁ := c₁) (c₂ := c₂) T hD g0 ok h0 hh (κ := 1) (ρ := (law U).prod (stdGaussian E)) (by rw [one_smul]) j
  rw [one_mul] at L
  refine le_trans (lintegral_mono fun q => lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_) L
  rw [run_two, sub_sub_sub_cancel_right]
  exact sq2 hf _ _

/-- **The second moment of a sum along a stationary run of the reference chain.** -/
theorem sum_sq (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (h0 : 0 < h) (hh : h ≤ hr m M γ k.ε)
    (hs : c₁ ^ 2 + c₂ ^ 2 = 1) {f : E → ℝ} (hf : Obs f) (N : ℕ) :
    ∫⁻ q, ENNReal.ofReal ((∑ j ∈ range N, (f (run (refP s γ h c₁ c₂) q.1 q.2 (j + 1)).1 - ∫ x, f x ∂law U)) ^ 2)
        ∂((law U).prod (stdGaussian E)).prod (draws ((stdGaussian E).prod (stdGaussian E))) ≤
      ENNReal.ofReal (N * (4 * (cF k * cD m M) / (rt m M γ k.ε * h))) := by
  haveI := T.prob
  obtain ⟨t0, t1⟩ := rate_le ok T.m0 T.mM h0 hh
  have c0 := mul_pos (cF_pos ok T.m0 T.M0 g0) (cD_pos T.m0 T.M0)
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ x, f x ∂law U := ⟨_, rfl⟩
  have mG : Measurable fun q : (E × E) × (E × E) => refP s γ h c₁ c₂ q.1 q.2 := refP_meas T.toTar.fld
  have mf : Measurable fun w : E × E => f w.1 - a := (hf.meas.comp measurable_fst).sub_const a
  have bd : ∀ w : E × E, ‖f w.1 - a‖ ≤ |f 0| + 1 + |a| := fun w => (norm_sub_le _ _).trans (add_le_add (hf.bdd _) le_rfl)
  have f2 : MemLp (fun w : E × E => f w.1 - a) 2 ((law U).prod (stdGaussian E)) := .of_bound mf.aestronglyMeasurable _ (.of_forall bd)
  have f0 : ∫ w : E × E, (f w.1 - a) ∂(law U).prod (stdGaussian E) = 0 := by
    have e : ∫ w : E × E, f w.1 ∂(law U).prod (stdGaussian E) = a := by rw [ha]; exact mp_int measurePreserving_fst hf.meas
    rw [integral_sub (hf.int measurable_fst) (integrable_const _), e]; simp
  have inv := GsrDrift.stat_rk mG (refP_pres (c₁ := c₁) (c₂ := c₂) T.toTar g0.le h0.le hs).map_eq
  have H := near (c₁ := c₁) (c₂ := c₂) T hD g0 ok h0 hh hf a
  obtain ⟨L, R⟩ := stat_sum mG mf inv f2 f0 (sqrt_nonneg _) t0 t1 H
  have K := R N
  rw [sq_sqrt c0.le] at K
  have S2 : MemLp (fun o : (E × E) × (ℕ → E × E) => ∑ j ∈ range N, (f (run (refP s γ h c₁ c₂) o.1 o.2 (j + 1)).1 - a)) 2
      (((law U).prod (stdGaussian E)).prod (draws ((stdGaussian E).prod (stdGaussian E)))) := memLp_finsetSum _ fun j _ => L (j + 1)
  rw [← ha, ← ofReal_integral_eq_lintegral_ofReal S2.integrable_sq (.of_forall fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal K

/-- The constant of the statistical error of an average. -/
noncomputable def cV (k : LngDefs.Num) (m M γ : ℝ) : ℝ := 8 * (cF k * cD m M) / rt m M γ k.ε

/-- A test function differs from its mean by at most one. -/
theorem dev_one (T : CTar U s m M) {f : E → ℝ} (hf : Obs f) (x : E) : |f x - ∫ y, f y ∂law U| ≤ 1 := by
  haveI := T.prob
  have a := means_one (P := dirac x) (Q := law U) hf (X := id) (Y := id) measurable_id measurable_id
  simp only [id] at a
  rw [integral_dirac' _ _ hf.meas.stronglyMeasurable, ← sq_abs] at a
  exact abs_le_of_sq_le_sq' (by rw [one_pow]; exact a) zero_le_one |>.2

/-- The squared error of an average is at most one. -/
theorem avg_one (T : CTar U s m M) {f : E → ℝ} (hf : Obs f) {N : ℕ} (hN : 1 ≤ N) (x : ℕ → E) :
    ((∑ j ∈ range N, f (x j)) / N - ∫ y, f y ∂law U) ^ 2 ≤ 1 := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (∑ j ∈ range N, f (x j)) / N - ∫ y, f y ∂law U = (∑ j ∈ range N, (f (x j) - ∫ y, f y ∂law U)) / N := by
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; field_simp
  have b : |∑ j ∈ range N, (f (x j) - ∫ y, f y ∂law U)| ≤ N := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => dev_one T hf (x j)).trans (le_of_eq ?_))
    simp
  rw [e, ← sq_abs, abs_div, abs_of_pos n0]
  exact pow_le_one₀ (by positivity) ((div_le_one n0).mpr b)

/-- **The error of the average over the reference chain** from any start with a density of at most `κ`. -/
theorem ref_avg (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (h0 : 0 < h) (hh : h ≤ hr m M γ k.ε)
    (hs : c₁ ^ 2 + c₂ ^ 2 = 1) {κ : ℝ≥0∞} {ρ : Measure (E × E)} [SFinite ρ] (hρ : ρ ≤ κ • (law U).prod (stdGaussian E)) {f : E → ℝ}
    (hf : Obs f) {N : ℕ} (hN : 1 ≤ N) :
    ENNReal.ofReal (2 / N ^ 2) * ∫⁻ q, ENNReal.ofReal ((∑ j ∈ range N, (f (run (refP s γ h c₁ c₂) q.1 q.2 (j + 1)).1 - ∫ x, f x ∂law U)) ^ 2)
        ∂ρ.prod (draws ((stdGaussian E).prod (stdGaussian E))) ≤ κ * ENNReal.ofReal (cV k m M γ / (N * h)) := by
  haveI := T.prob
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have c0 := mul_pos (cF_pos ok T.m0 T.M0 g0) (cD_pos T.m0 T.M0)
  obtain ⟨-, -, -, -, r0, -⟩ := consts T.m0 T.mM ok.ε0 ok.ε1
  have a : ∫⁻ q, ENNReal.ofReal ((∑ j ∈ range N, (f (run (refP s γ h c₁ c₂) q.1 q.2 (j + 1)).1 - ∫ x, f x ∂law U)) ^ 2)
      ∂ρ.prod (draws ((stdGaussian E).prod (stdGaussian E))) ≤
        κ * ENNReal.ofReal (N * (4 * (cF k * cD m M) / (rt m M γ k.ε * h))) := by
    refine (lintegral_mono' (Measure.prod_mono hρ le_rfl) le_rfl).trans ?_
    rw [Measure.prod_smul_left, lintegral_smul_measure, smul_eq_mul]
    exact mul_le_mul_right (sum_sq T hD g0 ok h0 hh hs hf N) κ
  refine (mul_le_mul_right a _).trans ?_
  rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) κ
  rw [cV]
  field_simp; ring

section pair

/-- The mean of the squared error of an average. The sequences `A` and `B` are close, and `K` bounds the means of the squared distances. -/
theorem avg_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {A B g : ℕ → Ω → ℝ} (mB : ∀ j, Measurable (B j)) (mg : ∀ j, Measurable (g j))
    (g0 : ∀ j o, 0 ≤ g j o) (h : ∀ j o, (A j o - B j o) ^ 2 ≤ g j o) {N : ℕ} (hN : 1 ≤ N) (a : ℝ) {K : ℝ≥0∞}
    (L : ∀ j ∈ range N, ∫⁻ o, ENNReal.ofReal (g j o) ∂P ≤ K) :
    ∫⁻ o, ENNReal.ofReal (((∑ j ∈ range N, A j o) / N - a) ^ 2) ∂P ≤
      2 * K + ENNReal.ofReal (2 / N ^ 2) * ∫⁻ o, ENNReal.ofReal ((∑ j ∈ range N, (B j o - a)) ^ 2) ∂P := by
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have mG : ∀ j, Measurable fun o => ENNReal.ofReal (g j o) := fun j => (mg j).ennreal_ofReal
  have m1 : Measurable fun o => ∑ j ∈ range N, ENNReal.ofReal (g j o) := Finset.measurable_sum _ fun j _ => mG j
  have m2 : Measurable fun o => ENNReal.ofReal ((∑ j ∈ range N, (B j o - a)) ^ 2) :=
    ((Finset.measurable_sum _ fun j _ => (mB j).sub_const a).pow_const 2).ennreal_ofReal
  have pt : ∀ o, ENNReal.ofReal (((∑ j ∈ range N, A j o) / N - a) ^ 2) ≤ ENNReal.ofReal (2 / N) * ∑ j ∈ range N, ENNReal.ofReal (g j o) +
      ENNReal.ofReal (2 / N ^ 2) * ENNReal.ofReal ((∑ j ∈ range N, (B j o - a)) ^ 2) := fun o => by
    rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => g0 j o, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) (sum_nonneg fun j _ => g0 j o)) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (avg_split hN (fun j => A j o) (fun j => B j o) (fun j => g j o) a fun j => h j o)
  have c : ENNReal.ofReal (2 / N) * ∑ _j ∈ range N, K = 2 * K := by
    rw [sum_const, card_range, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ n0.ne',
      ENNReal.ofReal_ofNat]
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_const_mul _ m2, lintegral_finsetSum _ fun j _ => mG j, ← c]
  exact add_le_add (mul_le_mul_right (sum_le_sum L) _) le_rfl

omit [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The same for sequences on two spaces that are joined by a common space. -/
theorem avg_join {Ω Ω₁ Ω₂ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P : Measure Ω} {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {t₁ : Ω → Ω₁} {t₂ : Ω → Ω₂} (h₁ : MeasurePreserving t₁ P P₁) (h₂ : MeasurePreserving t₂ P P₂) {f : E → ℝ} (mf : Measurable f) {X : ℕ → Ω₁ → E}
    {Y : ℕ → Ω₂ → E} (mX : ∀ j, Measurable (X j)) (mY : ∀ j, Measurable (Y j)) {g : ℕ → Ω → ℝ} (mg : ∀ j, Measurable (g j)) (g0 : ∀ j o, 0 ≤ g j o)
    (h : ∀ j o, (f (X j (t₁ o)) - f (Y j (t₂ o))) ^ 2 ≤ g j o) {N : ℕ} (hN : 1 ≤ N) (a : ℝ) {K : ℝ≥0∞}
    (L : ∀ j ∈ range N, ∫⁻ o, ENNReal.ofReal (g j o) ∂P ≤ K) :
    ∫⁻ o, ENNReal.ofReal (((∑ j ∈ range N, f (X j o)) / N - a) ^ 2) ∂P₁ ≤
      2 * K + ENNReal.ofReal (2 / N ^ 2) * ∫⁻ o, ENNReal.ofReal ((∑ j ∈ range N, (f (Y j o) - a)) ^ 2) ∂P₂ := by
  have mA : Measurable fun o => ENNReal.ofReal (((∑ j ∈ range N, f (X j o)) / N - a) ^ 2) :=
    ((((Finset.measurable_sum _ fun j _ => mf.comp (mX j)).div_const _).sub_const a).pow_const 2).ennreal_ofReal
  have mS : Measurable fun o => ENNReal.ofReal ((∑ j ∈ range N, (f (Y j o) - a)) ^ 2) :=
    ((Finset.measurable_sum _ fun j _ => (mf.comp (mY j)).sub_const a).pow_const 2).ennreal_ofReal
  rw [← h₁.lintegral_comp mA, ← h₂.lintegral_comp mS]
  exact avg_mean (A := fun j o => f (X j (t₁ o))) (B := fun j o => f (Y j (t₂ o))) (fun j => mf.comp ((mY j).comp h₂.measurable)) mg g0 h hN a L

variable {R : Type*} [MeasurableSpace R] {η : Measure R} [IsProbabilityMeasure η] {F : Phase E → R → Phase E} {G : E × E → R → E × E}

omit [IsProbabilityMeasure η] in
theorem gap_run_meas (mF : Measurable fun q : Phase E × R => F q.1 q.2) (mG : Measurable fun q : (E × E) × R => G q.1 q.2) (j : ℕ) :
    Measurable fun o : (Phase E × E) × (ℕ → R) => min 1 (gap (run F o.1.1 o.2 j) (run G (start o.1) o.2 j)) := by
  have a : Measurable fun o : (Phase E × E) × (ℕ → R) => (o.1.1, o.2) := measurable_fst.fst.prodMk measurable_snd
  have b : Measurable fun o : (Phase E × E) × (ℕ → R) => (start o.1, o.2) := (start_meas.comp measurable_fst).prodMk measurable_snd
  have c := ((run_joint mF j).comp a).prodMk ((run_joint mG j).comp b)
  have m : Measurable fun x : Phase E × (E × E) => min 1 (gap x.1 x.2) := measurable_const.min GelRun.gap_meas
  have d := m.comp c
  exact d

/-- The error of an average for two chains with coupled starts. `K` bounds the mean distance of the chains at the times `1, …, N`. -/
theorem avg_pair (mF : Measurable fun q : Phase E × R => F q.1 q.2) (mG : Measurable fun q : (E × E) × R => G q.1 q.2) {μ : Measure (Phase E)}
    [SFinite μ] {f : E → ℝ} (hf : Obs f) {N : ℕ} (hN : 1 ≤ N) (a : ℝ) {K : ℝ≥0∞}
    (L : ∀ j ∈ range N, ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (min 1 (gap (run F q.1 ω (j + 1)) (run G (start q) ω (j + 1)))) ∂draws η
      ∂μ.prod (stdGaussian E) ≤ K) :
    ∫⁻ q, ENNReal.ofReal (((∑ j ∈ range N, f (run F q.1 q.2 (j + 1)).1) / N - a) ^ 2) ∂μ.prod (draws η) ≤ 2 * K +
      ENNReal.ofReal (2 / N ^ 2) * ∫⁻ q, ENNReal.ofReal ((∑ j ∈ range N, (f (run G q.1 q.2 (j + 1)).1 - a)) ^ 2)
        ∂((μ.prod (stdGaussian E)).map start).prod (draws η) := by
  have t₀ : MeasurePreserving (start : Phase E × E → E × E) (μ.prod (stdGaussian E)) ((μ.prod (stdGaussian E)).map start) := ⟨start_meas, rfl⟩
  have t₁ : MeasurePreserving (Prod.map Prod.fst id : (Phase E × E) × (ℕ → R) → Phase E × (ℕ → R)) ((μ.prod (stdGaussian E)).prod (draws η))
      (μ.prod (draws η)) := measurePreserving_fst.prod (MeasurePreserving.id _)
  have t₂ : MeasurePreserving (Prod.map start id : (Phase E × E) × (ℕ → R) → (E × E) × (ℕ → R)) ((μ.prod (stdGaussian E)).prod (draws η))
      (((μ.prod (stdGaussian E)).map start).prod (draws η)) := t₀.prod (MeasurePreserving.id _)
  refine avg_join t₁ t₂ hf.meas (X := fun j q => (run F q.1 q.2 (j + 1)).1) (Y := fun j q => (run G q.1 q.2 (j + 1)).1)
    (fun j => (run_joint mF (j + 1)).fst) (fun j => (run_joint mG (j + 1)).fst)
    (g := fun j o => min 1 (gap (run F o.1.1 o.2 (j + 1)) (run G (start o.1) o.2 (j + 1)))) (fun j => gap_run_meas mF mG (j + 1))
    (fun j o => le_min zero_le_one (gap_nonneg _ _)) (fun j o => hf.sq _ _) hN a fun j hj => ?_
  rw [lintegral_prod _ (gap_run_meas mF mG (j + 1)).ennreal_ofReal.aemeasurable]
  exact L j hj

end pair

/-- **Averages along a run of the ray tracer.** The start has a density of at most `κ` with respect to `π ⊗ Unif`. The mean squared error of the
average of a test function over the positions after the steps `1, …, N` has a bias part, which is the error of `LngMain.long_of`, and a statistical
part of the order `1/(N h)`. -/
theorem avg_of (T : CTar U s m M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 < γ) (ok : k.Ok m M γ) (st : k.Step.{u} m M γ) (h0 : 0 < h) (h1 : h ≤ 1)
    (hc : 0 ≤ c₁) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) {κ : ℝ≥0∞} {μ : Measure (Phase E)} [IsProbabilityMeasure μ] (hμ : μ ≤ κ • (law U).prod (unif E))
    {f : E → ℝ} (hf : Obs f) {p : ℕ} (p1 : 1 ≤ p) {N : ℕ} (hN : 1 ≤ N) :
    ∫⁻ q, ENNReal.ofReal (((∑ j ∈ range N, f (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) q.1 q.2 (j + 1)).1) / N -
        ∫ x, f x ∂law U) ^ 2) ∂μ.prod (draws ((stdGaussian E).prod (stdGaussian E))) ≤
      κ * ENNReal.ofReal (cT k m M γ * (1 / dd + h ^ 2) + 2 * cB k M p * (N * h) * (1 / dd + h ^ 2) ^ p + cV k m M γ / (N * h)) := by
  haveI := T.prob
  have n0 : (0 : ℝ) < N := by exact_mod_cast hN
  have M0 := T.M0
  have go := good ok T.m0 M0 g0
  have A0 := cA_nonneg go M0.le
  have B0 := cB_nonneg go M0.le p
  have c0 := mul_pos (cF_pos ok T.m0 T.M0 g0) (cD_pos T.m0 T.M0)
  have D0 : (0 : ℝ) < dd := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)
  obtain ⟨-, -, r0, -, t0, -⟩ := consts T.m0 T.mM ok.ε0 ok.ε1
  have V0 : 0 < cV k m M γ := by unfold cV; positivity
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have κ1 := LngCor.one_le hμ
  have x1 : 0 ≤ 2 * cA k M * (1 / dd + h ^ 2) + 1 / hr m M γ k.ε ^ 2 * (1 / dd) := by positivity
  have x2 : 0 ≤ 2 * cB k M p * (N * h) * (1 / dd + h ^ 2) ^ p := by positivity
  have x3 : 0 ≤ cV k m M γ / (N * h) := by positivity
  have x4 : 0 ≤ 1 / hr m M γ k.ε ^ 2 * h ^ 2 := by positivity
  have e0 : cT k m M γ * (1 / dd + h ^ 2) = 2 * cA k M * (1 / dd + h ^ 2) + 1 / hr m M γ k.ε ^ 2 * (1 / dd) + 1 / hr m M γ k.ε ^ 2 * h ^ 2 := by
    rw [cT]; ring
  -- the error is at most one
  have triv : ∀ F : Phase E → E × E → Phase E, ∫⁻ q, ENNReal.ofReal (((∑ j ∈ range N, f (run F q.1 q.2 (j + 1)).1) / N - ∫ x, f x ∂law U) ^ 2)
      ∂μ.prod (draws ((stdGaussian E).prod (stdGaussian E))) ≤ ENNReal.ofReal 1 := fun F => by
    refine (lintegral_mono fun q => ENNReal.ofReal_le_ofReal (avg_one T hf hN _)).trans (le_of_eq ?_)
    rw [lintegral_const, measure_univ, mul_one]
  rcases lt_or_ge (hr m M γ k.ε) h with hh | hh
  · refine (triv _).trans (large_step ok T.m0 T.mM hh κ1 le_rfl ?_)
    rw [e0]; linarith
  -- the main case
  have R := ref_avg T hD g0 ok h0 hh hs (start_dens T hD hμ) hf hN
  have L : ∀ j ∈ range N, ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (min 1 (gap (run (rayP s h √(2 * (c₁ ^ 2 * γ) / h) (c₂ * (√(2 * γ * h) / √dd))) q.1 ω (j + 1))
      (run (refP s γ h c₁ c₂) (start q) ω (j + 1)))) ∂draws ((stdGaussian E).prod (stdGaussian E)) ∂μ.prod (stdGaussian E) ≤
        κ * ENNReal.ofReal (cA k M * (1 / dd + h ^ 2) + cB k M p * (N * h) * (1 / dd + h ^ 2) ^ p) := fun j hj => by
    refine (long_of T hD g0 ok st h0 h1 hc hs hμ p1 (j + 1)).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ)
    have : ((j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast mem_range.mp hj
    gcongr
  refine (avg_pair (rayP_meas T.cont) (refP_meas T.toTar.fld) hf hN _ L).trans ((add_le_add le_rfl R).trans ?_)
  have two : (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) := by simp
  rw [mul_left_comm 2 κ, ← mul_add, two, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) κ
  have e3 : 0 ≤ 1 / LngTwo.hr m M γ k.ε ^ 2 * (1 / dd) := by positivity
  rw [e0]
  linarith

end RTS.LngAvg
