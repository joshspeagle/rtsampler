import RTS.Dynamics.PolarGaussian.GaussianPolarStart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-!
# A radial map close to a multiple of the identity, in total variation (paper: `thm:limit-chain`(ii))

For `t ∼ N(0, I_k)` the law of `a t / √(1 + b |t|²)` has an explicit density (`lint_psi`, by the change of variables with the
inverse map). As `(a, b) → (a₀, 0)` the densities converge pointwise, hence in `L¹` (Scheffé's argument), so the laws converge to
`N(0, a₀² I_k)` uniformly over all measurable sets (`tv_near`). A rotation-invariant law in high dimension has marginals that are
mixtures of such laws.
-/

open MeasureTheory Measure Real Filter Topology Set ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RadiusTV

open GaussianStart

section map

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The radial map, with parameters `p = (a, b)`. -/
noncomputable def psi (p : ℝ × ℝ) (t : V) : V := (p.1 / √(1 + p.2 * ‖t‖ ^ 2)) • t

/-- Its inverse on the ball `dom p`. -/
noncomputable def chi (p : ℝ × ℝ) (y : V) : V := (√(p.1 ^ 2 - p.2 * ‖y‖ ^ 2))⁻¹ • y

def dom (p : ℝ × ℝ) : Set V := {y | p.2 * ‖y‖ ^ 2 < p.1 ^ 2}

/-- The derivative of the inverse. -/
noncomputable def dchi (p : ℝ × ℝ) (y : V) : V →L[ℝ] V :=
  (√(p.1 ^ 2 - p.2 * ‖y‖ ^ 2))⁻¹ • ContinuousLinearMap.id ℝ V +
    (p.2 * (√(p.1 ^ 2 - p.2 * ‖y‖ ^ 2))⁻¹ ^ 3) • StrongDual.smulRightL ℝ V V (innerSL ℝ y) y

theorem psi_zero (a : ℝ) (t : V) : psi (a, 0) t = a • t := by simp [psi]

variable {p : ℝ × ℝ}

theorem psi_chi (ha : 0 < p.1) {y : V} (hy : y ∈ dom p) : psi p (chi p y) = y := by
  have q0 : 0 < p.1 ^ 2 - p.2 * ‖y‖ ^ 2 := sub_pos.mpr hy
  have s0 := sqrt_pos.mpr q0
  have ss := sq_sqrt q0.le
  have e : 1 + p.2 * ‖chi p y‖ ^ 2 = (p.1 / √(p.1 ^ 2 - p.2 * ‖y‖ ^ 2)) ^ 2 := by
    rw [chi, norm_smul, norm_inv, Real.norm_of_nonneg s0.le, mul_pow, inv_pow, div_pow, ss]
    field_simp; ring
  rw [psi, e, sqrt_sq (by positivity), chi, smul_smul]
  have : p.1 / (p.1 / √(p.1 ^ 2 - p.2 * ‖y‖ ^ 2)) * (√(p.1 ^ 2 - p.2 * ‖y‖ ^ 2))⁻¹ = 1 := by field_simp
  rw [this, one_smul]

theorem chi_psi (ha : 0 < p.1) (hb : 0 ≤ p.2) (t : V) : psi p t ∈ (dom p : Set V) ∧ chi p (psi p t) = t := by
  have q0 : 0 < 1 + p.2 * ‖t‖ ^ 2 := by positivity
  have s0 := sqrt_pos.mpr q0
  have ss := sq_sqrt q0.le
  have n : ‖psi p t‖ ^ 2 = p.1 ^ 2 * ‖t‖ ^ 2 / (1 + p.2 * ‖t‖ ^ 2) := by
    rw [psi, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow, ss]; ring
  have e : p.1 ^ 2 - p.2 * ‖psi p t‖ ^ 2 = (p.1 / √(1 + p.2 * ‖t‖ ^ 2)) ^ 2 := by
    rw [n, div_pow, ss]; field_simp; ring
  have f0 : 0 < p.1 / √(1 + p.2 * ‖t‖ ^ 2) := by positivity
  refine ⟨?_, ?_⟩
  · have : 0 < p.1 ^ 2 - p.2 * ‖psi p t‖ ^ 2 := by rw [e]; positivity
    exact sub_pos.mp this
  · rw [chi, e, sqrt_sq f0.le, psi, smul_smul, inv_mul_cancel₀ f0.ne', one_smul]

theorem chi_deriv {y : V} (hy : y ∈ dom p) : HasFDerivAt (chi p) (dchi p y) y := by
  have q0 : 0 < p.1 ^ 2 - p.2 * ‖y‖ ^ 2 := sub_pos.mpr hy
  have s0 := sqrt_pos.mpr q0
  have ss := sq_sqrt q0.le
  have h1 : HasFDerivAt (fun x : V => p.1 ^ 2 - p.2 * ‖x‖ ^ 2) (-(p.2 • (2 • innerSL ℝ y))) y :=
    ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.const_mul p.2).const_sub _
  have h2 := ((hasDerivAt_sqrt q0.ne').inv s0.ne').comp_hasFDerivAt y h1
  have h3 := h2.smul (hasFDerivAt_id y)
  refine h3.congr_fderiv ?_
  ext v
  unfold dchi
  change (√(p.1 ^ 2 - p.2 * ‖y‖ ^ 2))⁻¹ • v + ((-(1 / (2 * √(p.1 ^ 2 - p.2 * ‖y‖ ^ 2))) / √(p.1 ^ 2 - p.2 * ‖y‖ ^ 2) ^ 2) *
    -(p.2 * (2 • ⟪y, v⟫))) • y = (√(p.1 ^ 2 - p.2 * ‖y‖ ^ 2))⁻¹ • v + (p.2 * (√(p.1 ^ 2 - p.2 * ‖y‖ ^ 2))⁻¹ ^ 3) • (⟪y, v⟫ • y)
  congr 1
  rw [smul_smul]
  congr 1
  rw [nsmul_eq_mul]
  push_cast
  generalize √(p.1 ^ 2 - p.2 * ‖y‖ ^ 2) = w at s0 ⊢
  field_simp

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem dom_open (p : ℝ × ℝ) : IsOpen (dom p : Set V) := isOpen_lt (by fun_prop) continuous_const

theorem psi_meas (p : ℝ × ℝ) : Measurable (psi p : V → V) := by unfold psi; fun_prop

/-- The density of the law of `psi p t` for `t ∼ N(0, I)`. -/
noncomputable def dens (p : ℝ × ℝ) : V → ℝ≥0∞ :=
  (dom p).indicator fun y => ENNReal.ofReal (|(dchi p y).det| * exp (-L0 (chi p y)))

set_option maxHeartbeats 1000000 in
theorem dchi_cont {q : ℝ × ℝ} {y : V} (hy : y ∈ dom q) :
    ContinuousAt (fun z : (ℝ × ℝ) × V => |(dchi z.1 z.2).det| * exp (-L0 (chi z.1 z.2))) (q, y) := by
  have q0 : 0 < q.1 ^ 2 - q.2 * ‖y‖ ^ 2 := sub_pos.mpr hy
  have c1 : ContinuousAt (fun z : (ℝ × ℝ) × V => (√(z.1.1 ^ 2 - z.1.2 * ‖z.2‖ ^ 2))⁻¹) (q, y) := by
    refine ContinuousAt.inv₀ (Continuous.continuousAt (by fun_prop)) (sqrt_pos.mpr q0).ne'
  have c2 : ContinuousAt (fun z : (ℝ × ℝ) × V => chi z.1 z.2) (q, y) := c1.smul continuousAt_snd
  have c3 : Continuous fun z : (ℝ × ℝ) × V => StrongDual.smulRightL ℝ V V (innerSL ℝ z.2) z.2 := by fun_prop
  have c4 : ContinuousAt (fun z : (ℝ × ℝ) × V => dchi z.1 z.2) (q, y) := by
    have c8 : ContinuousAt (fun z : (ℝ × ℝ) × V => z.1.2 * (√(z.1.1 ^ 2 - z.1.2 * ‖z.2‖ ^ 2))⁻¹ ^ 3) (q, y) :=
      (Continuous.continuousAt (by fun_prop)).mul (c1.pow 3)
    have c9 : ContinuousAt (fun z : (ℝ × ℝ) × V => (√(z.1.1 ^ 2 - z.1.2 * ‖z.2‖ ^ 2))⁻¹ • ContinuousLinearMap.id ℝ V) (q, y) :=
      c1.smul continuousAt_const
    have c10 : ContinuousAt (fun z : (ℝ × ℝ) × V => (z.1.2 * (√(z.1.1 ^ 2 - z.1.2 * ‖z.2‖ ^ 2))⁻¹ ^ 3) •
        StrongDual.smulRightL ℝ V V (innerSL ℝ z.2) z.2) (q, y) := c8.smul c3.continuousAt
    exact c9.add c10
  have c5 : ContinuousAt (fun z : (ℝ × ℝ) × V => (dchi z.1 z.2).det) (q, y) := by
    have h : Tendsto (fun f : V →L[ℝ] V => f.det) (𝓝 (dchi q y)) (𝓝 (dchi q y).det) :=
      ContinuousLinearMap.continuous_det.tendsto _
    exact Tendsto.comp (g := fun f : V →L[ℝ] V => f.det) (f := fun z : (ℝ × ℝ) × V => dchi z.1 z.2) h c4
  have c6 : Continuous (L0 : V → ℝ) := by unfold L0; fun_prop
  have c7 : ContinuousAt (fun z : (ℝ × ℝ) × V => L0 (chi z.1 z.2)) (q, y) :=
    Tendsto.comp (g := (L0 : V → ℝ)) (f := fun z : (ℝ × ℝ) × V => chi z.1 z.2) (c6.tendsto (chi q y)) c2
  exact c5.abs.mul (continuous_exp.continuousAt.comp c7.neg)

theorem dens_meas (p : ℝ × ℝ) : Measurable (dens p : V → ℝ≥0∞) := by
  classical
  have h : ContinuousOn (fun y : V => ENNReal.ofReal (|(dchi p y).det| * exp (-L0 (chi p y)))) (dom p) := fun y hy => by
    have := ContinuousAt.comp (g := fun z : (ℝ × ℝ) × V => |(dchi z.1 z.2).det| * exp (-L0 (chi z.1 z.2)))
      (f := fun y : V => (p, y)) (x := y) (dchi_cont hy) (by fun_prop)
    exact (ENNReal.continuous_ofReal.continuousAt.comp this).continuousWithinAt
  have := h.measurable_piecewise (g := (0 : V → ℝ≥0∞)) continuous_zero.continuousOn (dom_open p).measurableSet
  rwa [Set.piecewise_eq_indicator] at this

/-- Change of variables. -/
theorem lint_psi (ha : 0 < p.1) (hb : 0 ≤ p.2) {g : V → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ t, g (psi p t) ∂stdGaussian V = ∫⁻ y, dens p y * g y := by
  have mL : Measurable fun x : V => ENNReal.ofReal (exp (-L0 x)) := by have := measurable_L0 (E := V); fun_prop
  have im : chi p '' dom p = (univ : Set V) :=
    eq_univ_of_forall fun t => ⟨psi p t, (chi_psi ha hb t).1, (chi_psi ha hb t).2⟩
  have inj : InjOn (chi p : V → V) (dom p) := fun y hy y' hy' e => by rw [← psi_chi ha hy, e, psi_chi ha hy']
  have cv := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (dom_open p).measurableSet
    (fun y hy => (chi_deriv hy).hasFDerivWithinAt) inj fun t => ENNReal.ofReal (exp (-L0 t)) * g (psi p t)
  rw [im, restrict_univ] at cv
  have hgp : Measurable fun t : V => g (psi p t) := hg.comp (psi_meas p)
  rw [← withDensity_L0, lintegral_withDensity_eq_lintegral_mul _ mL hgp]
  refine Eq.trans ?_ (cv.trans ?_)
  · rfl
  · rw [← lintegral_indicator (dom_open p).measurableSet]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ dom p
    · rw [indicator_of_mem hy, dens, indicator_of_mem hy, psi_chi ha hy, ← mul_assoc, ENNReal.ofReal_mul (abs_nonneg _)]
    · rw [indicator_of_notMem hy, dens, indicator_of_notMem hy, zero_mul]

theorem dens_one (ha : 0 < p.1) (hb : 0 ≤ p.2) : ∫⁻ y : V, dens p y = 1 := by
  have := lint_psi (V := V) ha hb (g := fun _ => 1) measurable_const
  simpa using this.symm

theorem law_apply (ha : 0 < p.1) (hb : 0 ≤ p.2) {A : Set V} (hA : MeasurableSet A) :
    (stdGaussian V).map (psi p) A = ∫⁻ y in A, dens p y := by
  have := lint_psi (V := V) ha hb (g := A.indicator 1) (measurable_one.indicator hA)
  rw [← lintegral_indicator_one hA, lintegral_map (measurable_one.indicator hA) (psi_meas p), this, ← lintegral_indicator hA]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ A <;> simp [hy]

/-- Pointwise convergence of the densities. -/
theorem dens_lim {a₀ : ℝ} (ha : 0 < a₀) (y : V) :
    Tendsto (fun p : ℝ × ℝ => dens p y) (𝓝 (a₀, 0)) (𝓝 (dens (a₀, 0) y)) := by
  have hy : y ∈ (dom (a₀, 0) : Set V) := by change (0 : ℝ) * ‖y‖ ^ 2 < a₀ ^ 2; rw [zero_mul]; positivity
  have ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (a₀, 0), y ∈ (dom p : Set V) := by
    have o : IsOpen {p : ℝ × ℝ | p.2 * ‖y‖ ^ 2 < p.1 ^ 2} := isOpen_lt (by fun_prop) (by fun_prop)
    exact o.mem_nhds hy
  have c := ContinuousAt.comp (g := fun z : (ℝ × ℝ) × V => |(dchi z.1 z.2).det| * exp (-L0 (chi z.1 z.2)))
    (f := fun p : ℝ × ℝ => (p, y)) (x := (a₀, 0)) (dchi_cont hy) (by fun_prop)
  have c2 := ENNReal.continuous_ofReal.continuousAt.comp c
  rw [dens, indicator_of_mem hy]
  refine c2.tendsto.congr' (ev.mono fun p hp => ?_)
  change _ = dens p y
  rw [dens, indicator_of_mem hp]; rfl

/-- The part of the limit density that is not covered. -/
noncomputable def gap (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
    [BorelSpace V] (a₀ : ℝ) (p : ℝ × ℝ) : ℝ≥0∞ := ∫⁻ y : V, (dens (a₀, 0) y - dens p y)

theorem gap_lim {a₀ : ℝ} (ha : 0 < a₀) : Tendsto (gap V a₀) (𝓝 (a₀, 0)) (𝓝 0) := by
  have fin : ∀ y : V, dens (a₀, 0) y ≠ ∞ := fun y => by
    rw [dens]; by_cases hy : y ∈ (dom (a₀, 0) : Set V)
    · rw [indicator_of_mem hy]; exact ENNReal.ofReal_ne_top
    · rw [indicator_of_notMem hy]; exact ENNReal.zero_ne_top
  have := tendsto_lintegral_filter_of_dominated_convergence (μ := (volume : Measure V)) (l := 𝓝 ((a₀, 0) : ℝ × ℝ))
    (F := fun p y => dens (a₀, 0) y - dens p y) (f := fun _ => 0) (dens (a₀, 0))
    (.of_forall fun p => (dens_meas _).sub (dens_meas _)) (.of_forall fun p => .of_forall fun y => tsub_le_self)
    (by rw [dens_one (by exact ha) le_rfl]; exact ENNReal.one_ne_top)
    (.of_forall fun y => by
      have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := dens (a₀, 0) y)) (dens_lim ha y) (Or.inl (fin y))
      rwa [tsub_self] at this)
  change Tendsto (fun p : ℝ × ℝ => ∫⁻ y : V, (dens (a₀, 0) y - dens p y)) _ _
  simpa using this

theorem below (ha : 0 < p.1) (hb : 0 ≤ p.2) {a₀ : ℝ} (h0 : 0 < a₀) {A : Set V} (hA : MeasurableSet A) :
    (stdGaussian V).map (psi (a₀, 0)) A ≤ (stdGaussian V).map (psi p) A + gap V a₀ p := by
  rw [law_apply (by exact h0) le_rfl hA, law_apply ha hb hA]
  calc ∫⁻ y in A, dens (a₀, 0) y ≤ ∫⁻ y in A, (dens p y + (dens (a₀, 0) y - dens p y)) :=
        lintegral_mono fun y => le_add_tsub
    _ = (∫⁻ y in A, dens p y) + ∫⁻ y in A, (dens (a₀, 0) y - dens p y) := lintegral_add_left (dens_meas p) _
    _ ≤ _ := by unfold gap; exact add_le_add le_rfl (setLIntegral_le_lintegral _ _)

/-- **Continuity in total variation.** -/
theorem tv_near {a₀ : ℝ} (h0 : 0 < a₀) {ε : ℝ} (hε : 0 < ε) : ∃ η, 0 < η ∧ ∀ a b : ℝ, |a - a₀| < η → 0 ≤ b → b < η →
    ∀ A : Set V, MeasurableSet A →
      |((stdGaussian V).map (psi (a, b))).real A - ((stdGaussian V).map (psi (a₀, 0))).real A| ≤ ε := by
  have e1 := (ENNReal.tendsto_nhds_zero.mp (gap_lim (V := V) h0)) (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.mp e1
  refine ⟨min r a₀, lt_min r0 h0, fun a b ha hb hbη A hA => ?_⟩
  have a0 : 0 < a := by have := (abs_lt.mp (ha.trans_le (min_le_right _ _))).1; linarith
  have g : gap V a₀ (a, b) ≤ ENNReal.ofReal ε := hr (by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    refine ⟨ha.trans_le (min_le_left _ _), ?_⟩
    simp only [sub_zero]; rw [abs_of_nonneg hb]; exact hbη.trans_le (min_le_left _ _))
  have pp : ∀ q : ℝ × ℝ, IsProbabilityMeasure ((stdGaussian V).map (psi q)) := fun q =>
    (Measure.isProbabilityMeasure_map_iff (psi_meas q).aemeasurable).mpr inferInstance
  have one : ∀ B : Set V, MeasurableSet B →
      ((stdGaussian V).map (psi (a₀, 0))).real B ≤ ((stdGaussian V).map (psi (a, b))).real B + ε := fun B hB => by
    have := (below (V := V) (p := (a, b)) a0 hb h0 hB).trans (add_le_add le_rfl g)
    have h2 := ENNReal.toReal_mono (by finiteness) this
    rwa [ENNReal.toReal_add (by finiteness) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hε.le] at h2
  have h1 := one A hA
  have h2 := one Aᶜ hA.compl
  rw [measureReal_compl hA, measureReal_compl hA, probReal_univ, probReal_univ] at h2
  rw [abs_le]; constructor <;> linarith

end map

/-- A bound on all sets is a bound on the total variation distance. -/
theorem tvDist_le_of_sets {X : Type*} [MeasurableSpace X] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε : ℝ} (h : ∀ A, MeasurableSet A → |μ.real A - ν.real A| ≤ ε) : tvDist μ ν ≤ 2 * ε := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  rw [hs.tvDist_eq]
  have h1 := abs_le.mp (h s hs.measurableSet)
  have h2 := abs_le.mp (h sᶜ hs.measurableSet.compl)
  linarith [h1.1, h2.2]

end RTS.RadiusTV
