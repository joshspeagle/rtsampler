import RTS.Basics.Gaussian.CramerRaoCore

/-!
# Chi-square information of an adaptive run (paper: `lem:chi2`, `prop:cramer-rao`)

`ℱ k` is the information after `k` oracle answers, `ζ k` the fresh noise of query `k + 1`, and
`s k = √(B_{k+1}) / σ₁` its (adaptive) precision, set to zero once the run has stopped. The cost
in units of `σ₁²` is `N = ∑ s k²`. The factor `r t` is the likelihood ratio of the starting state.
-/

open MeasureTheory Filter Topology ProbabilityTheory Real Finset
open scoped ENNReal

namespace RTS

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- A run with predictable precisions and fresh standard normal noise. -/
structure AdaptiveRun (P : Measure Ω) (ℱ : Filtration ℕ m0) (s ζ : ℕ → Ω → ℝ) : Prop where
  pred : ∀ k, Measurable[ℱ k] (s k)
  adapt : ∀ k, Measurable[ℱ (k + 1)] (ζ k)
  law : ∀ k, P.map (ζ k) = gaussianReal 0 1
  indep : ∀ k, Indep (ℱ k) (MeasurableSpace.comap (ζ k) inferInstance) P

theorem lintegral_exp_gaussian (a : ℝ) :
    ∫⁻ z, ENNReal.ofReal (exp (a * z - a ^ 2 / 2)) ∂(gaussianReal 0 1) = 1 := by
  have hi : Integrable (fun z => exp (a * z)) (gaussianReal 0 1) :=
    integrable_exp_mul_gaussianReal a
  have hm : ∫ z, exp (a * z) ∂(gaussianReal 0 1) = exp (a ^ 2 / 2) := by
    have := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) a
    simpa [mgf] using this
  have e : ∀ z, exp (a * z - a ^ 2 / 2) = exp (a * z) * exp (-(a ^ 2 / 2)) := fun z => by
    rw [← exp_add, sub_eq_add_neg]
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mul_const _)
    (.of_forall fun _ => by positivity), integral_mul_const, hm, ← exp_add]
  simp

/-- One fresh Gaussian factor integrates to one given the past. -/
theorem gaussian_factor {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ m0)
    {X : Ω → ℝ≥0∞} {a z : Ω → ℝ}
    (hX : Measurable[m] X) (ha : Measurable[m] a) (hz : Measurable z)
    (hlaw : P.map z = gaussianReal 0 1) (hind : Indep m (MeasurableSpace.comap z inferInstance) P) :
    ∫⁻ ω, X ω * ENNReal.ofReal (exp (a ω * z ω - a ω ^ 2 / 2)) ∂P = ∫⁻ ω, X ω ∂P := by
  have hV : Measurable[m] fun ω => (X ω, a ω) := hX.prodMk ha
  have hV0 : Measurable fun ω => (X ω, a ω) := hV.mono hm le_rfl
  have hI : IndepFun (fun ω => (X ω, a ω)) z P :=
    indep_of_indep_of_le_left hind hV.comap_le
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map hV0.aemeasurable hz.aemeasurable).mp hI
  have hφ : Measurable fun p : (ℝ≥0∞ × ℝ) × ℝ =>
      p.1.1 * ENNReal.ofReal (exp (p.1.2 * p.2 - p.1.2 ^ 2 / 2)) := by fun_prop
  calc _ = ∫⁻ p, p.1.1 * ENNReal.ofReal (exp (p.1.2 * p.2 - p.1.2 ^ 2 / 2))
            ∂(P.map fun ω => ((X ω, a ω), z ω)) := (lintegral_map hφ (hV0.prodMk hz)).symm
    _ = ∫⁻ v, v.1 ∂(P.map fun ω => (X ω, a ω)) := by
        rw [hmap, hlaw, lintegral_prod _ hφ.aemeasurable]
        refine lintegral_congr fun v => ?_
        have : Measurable fun z : ℝ => ENNReal.ofReal (exp (v.2 * z - v.2 ^ 2 / 2)) := by fun_prop
        exact (lintegral_const_mul v.1 this).trans (by rw [lintegral_exp_gaussian, mul_one])
    _ = _ := lintegral_map measurable_fst hV0

/-- `∏_{k < n} exp (u s_k ζ_k - u² s_k² / 2)`. -/
noncomputable def mart (s ζ : ℕ → Ω → ℝ) (n : ℕ) (u : ℝ) (ω : Ω) : ℝ :=
  ∏ k ∈ range n, exp (u * s k ω * ζ k ω - (u * s k ω) ^ 2 / 2)

/-- The cost `N = ∑ s_k²` in units of `σ₁²`. -/
def cost (s : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ k ∈ range n, s k ω ^ 2

omit m0 in
theorem mart_pos {s ζ : ℕ → Ω → ℝ} (n : ℕ) (u : ℝ) (ω : Ω) : 0 < mart s ζ n u ω :=
  prod_pos fun _ _ => exp_pos _

omit m0 in
theorem mart_sq {s ζ : ℕ → Ω → ℝ} (n : ℕ) (u : ℝ) (ω : Ω) :
    mart s ζ n u ω ^ 2 = mart s ζ n (2 * u) ω * exp (u ^ 2 * cost s n ω) := by
  unfold mart cost
  rw [← prod_pow, mul_sum, exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  rw [← exp_natCast_mul, ← exp_add]
  congr 1; push_cast; ring

variable {ℱ : Filtration ℕ m0} {s ζ : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem AdaptiveRun.measurable_mart (h : AdaptiveRun P ℱ s ζ) (n : ℕ) (u : ℝ) :
    Measurable[ℱ n] (mart s ζ n u) := by
  unfold mart
  refine Finset.measurable_fun_prod _ fun k hk => ?_
  have hk : k < n := mem_range.mp hk
  have h1 : Measurable[ℱ n] (s k) := (h.pred k).mono (ℱ.mono hk.le) le_rfl
  have h2 : Measurable[ℱ n] (ζ k) := (h.adapt k).mono (ℱ.mono hk) le_rfl
  exact measurable_exp.comp (((h1.const_mul u).mul h2).sub (((h1.const_mul u).pow_const 2).div_const 2))

/-- `E[X M] = E[X]` for `X ≥ 0` known at the start. -/
theorem AdaptiveRun.lintegral_mart (h : AdaptiveRun P ℱ s ζ) (n : ℕ) (u : ℝ) {X : Ω → ℝ≥0∞}
    (hX : Measurable[ℱ 0] X) :
    ∫⁻ ω, X ω * ENNReal.ofReal (mart s ζ n u ω) ∂P = ∫⁻ ω, X ω ∂P := by
  induction n with
  | zero => simp [mart]
  | succ n ih =>
    have hY : Measurable[ℱ n] fun ω => X ω * ENNReal.ofReal (mart s ζ n u ω) :=
      (hX.mono (ℱ.mono (Nat.zero_le n)) le_rfl).mul (h.measurable_mart n u).ennreal_ofReal
    rw [← ih, ← gaussian_factor (ℱ.le n) hY ((h.pred n).const_mul u)
      ((h.adapt n).mono (ℱ.le _) le_rfl) (h.law n) (h.indep n)]
    refine lintegral_congr fun ω => ?_
    have : mart s ζ (n + 1) u ω =
        mart s ζ n u ω * exp (u * s n ω * ζ n ω - (u * s n ω) ^ 2 / 2) := prod_range_succ _ _
    rw [this, ENNReal.ofReal_mul (mart_pos n u ω).le]
    exact (mul_assoc _ _ _).symm

/-- Real-valued form for `Y ≥ 0` integrable. -/
theorem AdaptiveRun.integral_mart (h : AdaptiveRun P ℱ s ζ) (n : ℕ) (u : ℝ) {Y : Ω → ℝ}
    (hY : Measurable[ℱ 0] Y) (hY0 : ∀ ω, 0 ≤ Y ω) (hi : Integrable Y P) :
    Integrable (fun ω => Y ω * mart s ζ n u ω) P ∧
      ∫ ω, Y ω * mart s ζ n u ω ∂P = ∫ ω, Y ω ∂P := by
  have mY : Measurable Y := hY.mono (ℱ.le 0) le_rfl
  have mM : Measurable (mart s ζ n u) := (h.measurable_mart n u).mono (ℱ.le n) le_rfl
  have hp : ∀ ω, 0 ≤ Y ω * mart s ζ n u ω := fun ω => mul_nonneg (hY0 ω) (mart_pos n u ω).le
  have e : ∫⁻ ω, ENNReal.ofReal (Y ω * mart s ζ n u ω) ∂P = ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P := by
    rw [← h.lintegral_mart n u hY.ennreal_ofReal]
    exact lintegral_congr fun ω => ENNReal.ofReal_mul (hY0 ω)
  refine ⟨⟨(mY.mul mM).aestronglyMeasurable, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal (.of_forall hp), e,
      ← hasFiniteIntegral_iff_ofReal (.of_forall hY0)]
    exact hi.2
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hp) (mY.mul mM).aestronglyMeasurable, e,
      integral_eq_lintegral_of_nonneg_ae (.of_forall hY0) mY.aestronglyMeasurable]

theorem integral_abs_le_sqrt {X : Ω → ℝ} (hX : MemLp X 2 P) :
    ∫ ω, |X ω| ∂P ≤ √(∫ ω, X ω ^ 2 ∂P) := by
  have h1 : MemLp (fun ω => |X ω|) 2 P := hX.abs
  have h2 := variance_nonneg (fun ω => |X ω|) P
  rw [variance_eq_sub h1] at h2
  refine le_sqrt_of_sq_le ?_
  have : ∫ ω, ((fun ω => |X ω|) ^ 2) ω ∂P = ∫ ω, X ω ^ 2 ∂P :=
    integral_congr_ae (.of_forall fun ω => by simp)
  linarith [this]

theorem exp_sub_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ exp x - 1 - x ∧ exp x - 1 - x ≤ x ^ 2 * exp x := by
  have h1 := add_one_le_exp x
  have h2 : exp x - 1 ≤ x * exp x := by
    have := add_one_le_exp (-x)
    have h3 : exp (-x) * exp x = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos x]
  constructor
  · linarith
  · nlinarith

/-- The error bound behind `lem:chi2`, with `v = E r² - 1`. -/
theorem AdaptiveRun.chi_square_bound (h : AdaptiveRun P ℱ s ζ) (n : ℕ) {B : ℝ}
    (hB : ∀ ω, cost s n ω ≤ B) {r : Ω → ℝ} (hr : Measurable[ℱ 0] r)
    (hr2 : MemLp r 2 P) (hr1 : ∫ ω, r ω ∂P = 1) {t : ℝ} (ht : t ≠ 0) :
    let v := ∫ ω, r ω ^ 2 ∂P - 1
    MemLp (fun ω => r ω * mart s ζ n t ω) 2 P ∧ 0 ≤ v ∧
    |(∫ ω, (r ω * mart s ζ n t ω) ^ 2 ∂P - 1) / t ^ 2 - v / t ^ 2 - ∫ ω, cost s n ω ∂P| ≤
      t ^ 2 * B ^ 2 * exp (t ^ 2 * B) * (1 + v) + B * (v + 2 * √v) +
        B * √(exp (4 * t ^ 2 * B) - 1) := by
  intro v
  set N := cost s n with hN
  set M := mart s ζ n (2 * t) with hM
  have mr : Measurable r := hr.mono (ℱ.le 0) le_rfl
  have ms : ∀ k, Measurable (s k) := fun k => (h.pred k).mono (ℱ.le k) le_rfl
  have mN : Measurable N := Finset.measurable_fun_sum _ fun k _ => (ms k).pow_const 2
  have mMu : ∀ u, Measurable (mart s ζ n u) := fun u => (h.measurable_mart n u).mono (ℱ.le n) le_rfl
  have hN0 : ∀ ω, 0 ≤ N ω := fun ω => sum_nonneg fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := by
    obtain ⟨ω⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    exact (hN0 ω).trans (hB ω)
  have hM0 : ∀ ω, 0 < M ω := mart_pos n _
  have ht2 : 0 < t ^ 2 := by positivity
  have iq : Integrable (fun ω => r ω ^ 2) P := hr2.integrable_sq
  have ir : Integrable r P := hr2.integrable one_le_two
  obtain ⟨iqM, eqM⟩ := h.integral_mart n (2 * t) (hr.pow_const 2) (fun ω => sq_nonneg (r ω)) iq
  obtain ⟨iM', eM'⟩ := h.integral_mart n (2 * t) (Y := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (integrable_const 1)
  have iM : Integrable M P := by simpa using iM'
  have eM : ∫ ω, M ω ∂P = 1 := by simpa using eM'
  have mabs : Measurable[ℱ 0] fun ω => |r ω ^ 2 - 1| :=
    continuous_abs.measurable.comp ((hr.pow_const 2).sub_const 1)
  obtain ⟨iaM, eaM⟩ := h.integral_mart n (2 * t) mabs (fun ω => abs_nonneg _)
    (iq.sub (integrable_const 1)).abs
  -- `v = E (r - 1)²`
  have hr' : MemLp (fun ω => r ω - 1) 2 P := hr2.sub (memLp_const 1)
  have ev : ∫ ω, (r ω - 1) ^ 2 ∂P = v := by
    have e : ∀ ω, (r ω - 1) ^ 2 = r ω ^ 2 - (2 * r ω - 1) := fun ω => by ring
    have j : Integrable (fun ω => 2 * r ω - 1) P := (ir.const_mul 2).sub (integrable_const 1)
    simp_rw [e]
    rw [integral_sub iq j, integral_sub (ir.const_mul 2) (integrable_const 1), integral_const_mul,
      hr1]
    simp [v]; norm_num
  have hv0 : 0 ≤ v := by rw [← ev]; exact integral_nonneg fun ω => sq_nonneg _
  have hq1 : ∫ ω, |r ω ^ 2 - 1| ∂P ≤ v + 2 * √v := by
    have hb := integral_abs_le_sqrt hr'
    rw [ev] at hb
    have j1 := hr'.integrable_sq
    have j2 : Integrable (fun ω => 2 * |r ω - 1|) P := (hr'.integrable one_le_two).abs.const_mul 2
    calc ∫ ω, |r ω ^ 2 - 1| ∂P ≤ ∫ ω, ((r ω - 1) ^ 2 + 2 * |r ω - 1|) ∂P := by
          refine integral_mono (iq.sub (integrable_const 1)).abs (j1.add j2) fun ω => ?_
          have : r ω ^ 2 - 1 = (r ω - 1) ^ 2 + 2 * (r ω - 1) := by ring
          simp only [this]
          refine (abs_add_le _ _).trans (le_of_eq ?_)
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
      _ = v + 2 * ∫ ω, |r ω - 1| ∂P := by rw [integral_add j1 j2, integral_const_mul, ev]
      _ ≤ _ := by linarith
  -- `E M² ≤ exp (4 t² B)`
  obtain ⟨iM4', eM4'⟩ := h.integral_mart n (2 * (2 * t)) (Y := fun _ => 1) measurable_const
    (fun _ => zero_le_one) (integrable_const 1)
  have iM4 : Integrable (mart s ζ n (2 * (2 * t))) P := by simpa using iM4'
  have eM4 : ∫ ω, mart s ζ n (2 * (2 * t)) ω ∂P = 1 := by simpa using eM4'
  have bM2 : ∀ ω, M ω ^ 2 ≤ mart s ζ n (2 * (2 * t)) ω * exp (4 * t ^ 2 * B) := by
    intro ω
    rw [hM, mart_sq]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (mart_pos n _ ω).le
    have := hB ω; have h4 : (2 * t) ^ 2 = 4 * t ^ 2 := by ring
    rw [h4]; exact mul_le_mul_of_nonneg_left this (by positivity)
  have iM2 : Integrable (fun ω => M ω ^ 2) P :=
    (iM4.mul_const _).mono' ((mMu _).pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact bM2 ω)
  have LM : MemLp M 2 P := (memLp_two_iff_integrable_sq (mMu _).aestronglyMeasurable).mpr iM2
  have LM' : MemLp (fun ω => M ω - 1) 2 P := LM.sub (memLp_const 1)
  have hM1 : ∫ ω, |M ω - 1| ∂P ≤ √(exp (4 * t ^ 2 * B) - 1) := by
    refine (integral_abs_le_sqrt LM').trans (sqrt_le_sqrt ?_)
    have e : ∀ ω, (M ω - 1) ^ 2 = M ω ^ 2 - (2 * M ω - 1) := fun ω => by ring
    have j : Integrable (fun ω => 2 * M ω - 1) P := (iM.const_mul 2).sub (integrable_const 1)
    have b := integral_mono iM2 (iM4.mul_const _) bM2
    rw [integral_mul_const, eM4, one_mul] at b
    simp_rw [e]
    rw [integral_sub iM2 j, integral_sub (iM.const_mul 2) (integrable_const 1), integral_const_mul,
      eM]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
    linarith
  -- the squared likelihood ratio
  have eL : ∀ ω, (r ω * mart s ζ n t ω) ^ 2 = r ω ^ 2 * M ω * exp (t ^ 2 * N ω) := by
    intro ω; rw [mul_pow, mart_sq]; ring
  have bE : ∀ ω, exp (t ^ 2 * N ω) ≤ exp (t ^ 2 * B) := fun ω =>
    exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hB ω) ht2.le)
  have hqM0 : ∀ ω, 0 ≤ r ω ^ 2 * M ω := fun ω => mul_nonneg (sq_nonneg _) (hM0 ω).le
  have mL : Measurable fun ω => r ω * mart s ζ n t ω := mr.mul (mMu t)
  have iL : Integrable (fun ω => (r ω * mart s ζ n t ω) ^ 2) P := by
    refine (iqM.mul_const (exp (t ^ 2 * B))).mono' (mL.pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), eL]
    exact mul_le_mul_of_nonneg_left (bE ω) (hqM0 ω)
  refine ⟨(memLp_two_iff_integrable_sq mL.aestronglyMeasurable).mpr iL, hv0, ?_⟩
  have iN : Integrable N P := (integrable_const B).mono' mN.aestronglyMeasurable
    (.of_forall fun ω => by rw [Real.norm_of_nonneg (hN0 ω)]; exact hB ω)
  -- pointwise bound
  set c1 := t ^ 2 * B ^ 2 * exp (t ^ 2 * B) with hc1
  have key : ∀ ω, |((r ω * mart s ζ n t ω) ^ 2 - r ω ^ 2 * M ω) / t ^ 2 - N ω| ≤
      c1 * (r ω ^ 2 * M ω) + B * (|r ω ^ 2 - 1| * M ω) + B * |M ω - 1| := by
    intro ω
    have hx : 0 ≤ t ^ 2 * N ω := mul_nonneg ht2.le (hN0 ω)
    obtain ⟨l1, l2⟩ := exp_sub_bounds hx
    have e : ((r ω * mart s ζ n t ω) ^ 2 - r ω ^ 2 * M ω) / t ^ 2 - N ω =
        r ω ^ 2 * M ω * ((exp (t ^ 2 * N ω) - 1 - t ^ 2 * N ω) / t ^ 2) +
          (r ω ^ 2 - 1) * M ω * N ω + (M ω - 1) * N ω := by
      rw [eL]; field_simp; ring
    have g1 : (exp (t ^ 2 * N ω) - 1 - t ^ 2 * N ω) / t ^ 2 ≤ c1 := by
      rw [div_le_iff₀ ht2]
      calc _ ≤ (t ^ 2 * N ω) ^ 2 * exp (t ^ 2 * N ω) := l2
        _ ≤ (t ^ 2 * B) ^ 2 * exp (t ^ 2 * B) := by
            refine mul_le_mul ?_ (bE ω) (exp_pos _).le (sq_nonneg _)
            exact pow_le_pow_left₀ hx (mul_le_mul_of_nonneg_left (hB ω) ht2.le) 2
        _ = c1 * t ^ 2 := by rw [hc1]; ring
    have g0 : 0 ≤ (exp (t ^ 2 * N ω) - 1 - t ^ 2 * N ω) / t ^ 2 := div_nonneg l1 ht2.le
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_of_nonneg (mul_nonneg (hqM0 ω) g0), mul_comm c1]
      exact mul_le_mul_of_nonneg_left g1 (hqM0 ω)
    · rw [abs_mul, abs_mul, abs_of_pos (hM0 ω), abs_of_nonneg (hN0 ω), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB ω) (mul_nonneg (abs_nonneg _) (hM0 ω).le)
    · rw [abs_mul, abs_of_nonneg (hN0 ω), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hB ω) (abs_nonneg _)
  have jd : Integrable (fun ω => ((r ω * mart s ζ n t ω) ^ 2 - r ω ^ 2 * M ω) / t ^ 2) P :=
    (iL.sub iqM).div_const _
  have total : (∫ ω, (r ω * mart s ζ n t ω) ^ 2 ∂P - 1) / t ^ 2 - v / t ^ 2 - ∫ ω, N ω ∂P =
      ∫ ω, (((r ω * mart s ζ n t ω) ^ 2 - r ω ^ 2 * M ω) / t ^ 2 - N ω) ∂P := by
    rw [integral_sub jd iN, integral_div, integral_sub iL iqM, eqM]
    simp only [v]; ring
  rw [total]
  have k1 : Integrable (fun ω => c1 * (r ω ^ 2 * M ω)) P := iqM.const_mul _
  have k2 : Integrable (fun ω => B * (|r ω ^ 2 - 1| * M ω)) P := iaM.const_mul _
  have k3 : Integrable (fun ω => B * |M ω - 1|) P := (LM'.integrable one_le_two).abs.const_mul _
  have k12 : Integrable (fun ω => c1 * (r ω ^ 2 * M ω) + B * (|r ω ^ 2 - 1| * M ω)) P := k1.add k2
  refine (abs_integral_le_integral_abs).trans
    ((integral_mono (jd.sub iN).abs (k12.add k3) key).trans ?_)
  have : ∫ ω, ((c1 * (r ω ^ 2 * M ω) + B * (|r ω ^ 2 - 1| * M ω)) + B * |M ω - 1|) ∂P =
      c1 * (1 + v) + B * ∫ ω, |r ω ^ 2 - 1| ∂P + B * ∫ ω, |M ω - 1| ∂P := by
    rw [integral_add k12 k3, integral_add k1 k2, integral_const_mul, integral_const_mul,
      integral_const_mul, eqM, eaM]
    simp only [v]; ring
  refine this.le.trans ?_
  have := mul_le_mul_of_nonneg_left hq1 hB0
  have := mul_le_mul_of_nonneg_left hM1 hB0
  linarith

/-- `lem:chi2`: `t⁻² (E L_t² - 1) → I₀ + E N`, with `N` the cost in units of `σ₁²`. -/
theorem AdaptiveRun.chi_square (h : AdaptiveRun P ℱ s ζ) (n : ℕ) {B : ℝ}
    (hB : ∀ ω, cost s n ω ≤ B) {r : ℝ → Ω → ℝ} (hr : ∀ t, Measurable[ℱ 0] (r t))
    (hr2 : ∀ t, MemLp (r t) 2 P) (hr1 : ∀ t, ∫ ω, r t ω ∂P = 1) {I₀ : ℝ}
    (hI : Tendsto (fun t => (∫ ω, r t ω ^ 2 ∂P - 1) / t ^ 2) (𝓝[≠] 0) (𝓝 I₀)) :
    Tendsto (fun t => (∫ ω, (r t ω * mart s ζ n t ω) ^ 2 ∂P - 1) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (I₀ + ∫ ω, cost s n ω ∂P)) := by
  have t0 : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hv : Tendsto (fun t => ∫ ω, r t ω ^ 2 ∂P - 1) (𝓝[≠] 0) (𝓝 0) := by
    have := hI.mul (t0.pow 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at this
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (pow_ne_zero 2 ht)
  have hbound : Tendsto (fun t : ℝ => t ^ 2 * B ^ 2 * exp (t ^ 2 * B) *
      (1 + (∫ ω, r t ω ^ 2 ∂P - 1)) + B * ((∫ ω, r t ω ^ 2 ∂P - 1) + 2 * √(∫ ω, r t ω ^ 2 ∂P - 1)) +
        B * √(exp (4 * t ^ 2 * B) - 1)) (𝓝[≠] 0) (𝓝 0) := by
    have a1 := (((t0.pow 2).mul_const (B ^ 2)).mul
      ((continuous_exp.tendsto _).comp ((t0.pow 2).mul_const B))).mul (hv.const_add 1)
    have a2 := (hv.add ((hv.sqrt).const_mul 2)).const_mul B
    have a3 := (((continuous_exp.tendsto _).comp
      (((t0.pow 2).const_mul 4).mul_const B)).sub_const 1).sqrt.const_mul B
    simpa using (a1.add a2).add a3
  have hd : Tendsto (fun t => (∫ ω, (r t ω * mart s ζ n t ω) ^ 2 ∂P - 1) / t ^ 2 -
      (∫ ω, r t ω ^ 2 ∂P - 1) / t ^ 2 - ∫ ω, cost s n ω ∂P) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (h.chi_square_bound n hB (hr t) (hr2 t) (hr1 t) ht).2.2
  have := (hd.add hI).add_const (∫ ω, cost s n ω ∂P)
  rw [zero_add] at this
  refine this.congr fun t => ?_
  ring

/-- `prop:cramer-rao`(i),(ii): `(d E_t T / dt)² ≤ Var T · (I₀ + E N)`. Here `E[T L_t]` is the mean
of `T` when the location is shifted by `t`. -/
theorem AdaptiveRun.cramer_rao (h : AdaptiveRun P ℱ s ζ) (n : ℕ) {B : ℝ}
    (hB : ∀ ω, cost s n ω ≤ B) {r : ℝ → Ω → ℝ} (hr : ∀ t, Measurable[ℱ 0] (r t))
    (hr0 : ∀ t ω, 0 ≤ r t ω) (hr2 : ∀ t, MemLp (r t) 2 P) (hr1 : ∀ t, ∫ ω, r t ω ∂P = 1) {I₀ : ℝ}
    (hI : Tendsto (fun t => (∫ ω, r t ω ^ 2 ∂P - 1) / t ^ 2) (𝓝[≠] 0) (𝓝 I₀))
    {T : Ω → ℝ} (hT : MemLp T 2 P) {d : ℝ}
    (hd : Tendsto (fun t => (∫ ω, T ω * (r t ω * mart s ζ n t ω) ∂P - ∫ ω, T ω ∂P) / t)
      (𝓝[≠] 0) (𝓝 d)) :
    d ^ 2 ≤ (∫ ω, (T ω - ∫ ω, T ω ∂P) ^ 2 ∂P) * (I₀ + ∫ ω, cost s n ω ∂P) := by
  refine le_of_tendsto_of_tendsto (hd.pow 2)
    ((h.chi_square n hB hr hr2 hr1 hI).const_mul _) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht : t ≠ 0 := ht
  have h1 := (h.integral_mart n t (hr t) (hr0 t) ((hr2 t).integrable one_le_two)).2
  have h2 := likelihood_ratio_bound hT
    (h.chi_square_bound n hB (hr t) (hr2 t) (hr1 t) ht).1 (h1.trans (hr1 t))
  rw [div_pow, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h2 (sq_nonneg t)

/-- `prop:cramer-rao`(iii): the location `θ` has a prior, `r t` is the prior ratio, and `r t * mart`
is the likelihood ratio of the joint shift, under which `T - θ` gains the mean `t`. No equivariance
of the sampler is used. -/
theorem AdaptiveRun.bayes (h : AdaptiveRun P ℱ s ζ) (n : ℕ) {B : ℝ}
    (hB : ∀ ω, cost s n ω ≤ B) {r : ℝ → Ω → ℝ} (hr : ∀ t, Measurable[ℱ 0] (r t))
    (hr0 : ∀ t ω, 0 ≤ r t ω) (hr2 : ∀ t, MemLp (r t) 2 P) (hr1 : ∀ t, ∫ ω, r t ω ∂P = 1) {I₀ : ℝ}
    (hI : Tendsto (fun t => (∫ ω, r t ω ^ 2 ∂P - 1) / t ^ 2) (𝓝[≠] 0) (𝓝 I₀))
    {T θ : Ω → ℝ} (hT : MemLp (fun ω => T ω - θ ω) 2 P)
    (hshift : ∀ t, ∫ ω, (T ω - θ ω) * (r t ω * mart s ζ n t ω) ∂P = ∫ ω, (T ω - θ ω) ∂P + t) :
    1 ≤ (∫ ω, (T ω - θ ω) ^ 2 ∂P) * (I₀ + ∫ ω, cost s n ω ∂P) := by
  have hd : Tendsto (fun t => (∫ ω, (T ω - θ ω) * (r t ω * mart s ζ n t ω) ∂P -
      ∫ ω, (T ω - θ ω) ∂P) / t) (𝓝[≠] 0) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [hshift, add_sub_cancel_left, div_self ht]
  have h1 := h.cramer_rao n hB hr hr0 hr2 hr1 hI hT hd
  have hN : 0 ≤ I₀ + ∫ ω, cost s n ω ∂P := by
    refine ge_of_tendsto (h.chi_square n hB hr hr2 hr1 hI) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : t ≠ 0 := ht
    have hm := (h.integral_mart n t (hr t) (hr0 t) ((hr2 t).integrable one_le_two)).2
    have hL := (h.chi_square_bound n hB (hr t) (hr2 t) (hr1 t) ht).1
    have hv := variance_nonneg (fun ω => r t ω * mart s ζ n t ω) P
    rw [variance_eq_sub hL, hm.trans (hr1 t)] at hv
    simp only [Pi.pow_apply] at hv
    exact div_nonneg (by linarith) (sq_nonneg t)
  have hv : ∫ ω, (T ω - θ ω - ∫ ω, (T ω - θ ω) ∂P) ^ 2 ∂P ≤ ∫ ω, (T ω - θ ω) ^ 2 ∂P := by
    have e1 := variance_eq_integral hT.aestronglyMeasurable.aemeasurable
    have e2 := variance_eq_sub hT
    simp only [Pi.pow_apply] at e2
    rw [← e1, e2]
    linarith [sq_nonneg (∫ ω, (T ω - θ ω) ∂P)]
  rw [one_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hv hN)

end RTS
