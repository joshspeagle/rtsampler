import RTS.Adjusted.NoisyTests.PenaltyTest

/-!
# Any acceptance rule that uses a noisy log ratio (paper: `prop:s-batch-test`, part (i))

A rule sees the log ratio `w` of a move through one Gaussian estimate `y ~ N(w, v)` and accepts with the probability `a y`. It may
accept the reversed move with another probability `a' y`. The acceptance probabilities `f(w) = E a(y)` and `f'` of the two moves
satisfy detailed balance, `f(w) = e^{-w} f'(-w)` for every `w`, if and only if the rules do, `a(y) = e^{-y - v/2} a'(-y - v)` for
almost every `y` (`balance_iff`). So `a(y) ≤ min{1, e^{-y - v/2}}`, which is the rule of Ceperley and Dewing (`le_penalty`), and no
rule accepts more often than theirs at any log ratio (`acc_le_accN`).
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace RTS.AnyRule

/-- Mean acceptance probability at the log ratio `w`. -/
noncomputable def acc (a : ℝ → ℝ) (v : ℝ≥0) (w : ℝ) : ℝ := ∫ y, a y ∂gaussianReal w v

theorem integrable_rule {a : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ y, 0 ≤ a y) (h1 : ∀ y, a y ≤ 1)
    (w : ℝ) (v : ℝ≥0) : Integrable a (gaussianReal w v) :=
  Integrable.of_bound ha.aestronglyMeasurable 1
    (.of_forall fun y => by rw [Real.norm_of_nonneg (h0 y)]; exact h1 y)

theorem acc_le_one {a : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ y, 0 ≤ a y) (h1 : ∀ y, a y ≤ 1) (v : ℝ≥0) (w : ℝ) :
    acc a v w ≤ 1 := by
  simpa [acc] using integral_mono (integrable_rule ha h0 h1 w v) (integrable_const (1 : ℝ)) h1

theorem acc_nonneg {a : ℝ → ℝ} (h0 : ∀ y, 0 ≤ a y) (v : ℝ≥0) (w : ℝ) : 0 ≤ acc a v w := integral_nonneg h0

/-! ### The balance of the acceptance probabilities is a balance of the rule -/

/-- The density at the mean `v t` is a tilt of the density at the mean `0`. -/
theorem pdf_tilt {v : ℝ≥0} (hv : v ≠ 0) (t y : ℝ) :
    gaussianPDFReal 0 v y * exp (t * y) = exp (v * t ^ 2 / 2) * gaussianPDFReal (v * t) v y := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  simp only [gaussianPDFReal]
  rw [mul_assoc, mul_left_comm (exp _), ← exp_add, ← exp_add]
  congr 2; field_simp; ring

/-- **The averages at all means determine a function** up to a set of measure zero. -/
theorem ae_eq_of_acc {a c : ℝ → ℝ} (ha : Measurable a) (hc : Measurable c) (a0 : ∀ y, 0 ≤ a y) (c0 : ∀ y, 0 ≤ c y)
    {v : ℝ≥0} (hv : v ≠ 0) (ia : ∀ w, Integrable a (gaussianReal w v)) (ic : ∀ w, Integrable c (gaussianReal w v))
    (h : ∀ w, acc a v w = acc c v w) : a =ᵐ[volume] c := by
  let μ : (ℝ → ℝ) → Measure ℝ := fun g => (gaussianReal 0 v).withDensity fun y => ENNReal.ofReal (g y)
  have key : ∀ g : ℝ → ℝ, Measurable g → (∀ y, 0 ≤ g y) → (∀ w, Integrable g (gaussianReal w v)) →
      IsFiniteMeasure (μ g) ∧ (∀ t, mgf id (μ g) t = exp (v * t ^ 2 / 2) * acc g v (v * t)) ∧
        integrableExpSet id (μ g) = Set.univ := fun g hg g0 ig => by
    have tr : ∀ t y, gaussianPDFReal 0 v y * (g y * exp (t * y)) =
        exp (v * t ^ 2 / 2) * (gaussianPDFReal (v * t) v y * g y) := fun t y => by
      linear_combination g y * pdf_tilt hv t y
    have d : ∀ (m : ℝ) (f : ℝ → ℝ), Integrable f (gaussianReal m v) ↔ Integrable fun y => gaussianPDFReal m v y * f y := fun m f => by
      rw [gaussianReal_of_var_ne_zero _ hv,
        integrable_withDensity_iff (measurable_gaussianPDF _ _) (.of_forall fun _ => gaussianPDF_lt_top)]
      simp only [toReal_gaussianPDF, mul_comm]
    refine ⟨isFiniteMeasure_withDensity_ofReal (ig 0).2, fun t => ?_, Set.eq_univ_of_forall fun t => ?_⟩
    · simp only [mgf, μ, id]
      rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top),
        integral_gaussianReal_eq_integral_smul hv, acc, integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only [smul_eq_mul, ENNReal.toReal_ofReal (g0 y)]
      exact tr t y
    · change Integrable (fun y => exp (t * id y)) (μ g)
      rw [integrable_withDensity_iff (by fun_prop) (.of_forall fun _ => ENNReal.ofReal_lt_top), d]
      refine (((d _ _).mp (ig (v * t))).const_mul (exp (v * t ^ 2 / 2))).congr (.of_forall fun y => ?_)
      simp only [ENNReal.toReal_ofReal (g0 y), id]
      rw [mul_comm (exp _) (g y)]; exact (tr t y).symm
  obtain ⟨f1, m1, e1⟩ := key a ha a0 ia
  obtain ⟨f2, m2, -⟩ := key c hc c0 ic
  have hm : mgf id (μ a) = mgf id (μ c) := funext fun t => by rw [m1, m2, h]
  have h0 : μ a = 0 ↔ μ c = 0 := by
    have := congrFun hm 0
    rw [mgf_zero', mgf_zero'] at this
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff, ← measureReal_eq_zero_iff, this]
  have E : μ a = μ c := Measure.ext_of_complexMGF_id_eq (funext fun z =>
    eqOn_complexMGF_of_mgf' hm h0 (by rw [e1, interior_univ]; trivial))
  have := (withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)).mp E
  refine (gaussianReal_absolutelyContinuous' 0 hv).ae_le (this.mono fun y hy => ?_)
  exact (ENNReal.ofReal_eq_ofReal_iff (a0 y) (c0 y)).mp hy

/-- The rule on the reversed move, seen from the forward move. -/
theorem acc_reverse (a : ℝ → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (w : ℝ) :
    acc (fun y => exp (-y - v / 2) * a (-y - v)) v w = exp (-w) * acc a v (-w) := by
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [acc, acc, integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv, ← integral_const_mul,
    ← integral_sub_left_eq_self _ volume (-(v : ℝ))]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have e : gaussianPDFReal w v (-v - y) * exp (-(-v - y) - v / 2) = exp (-w) * gaussianPDFReal (-w) v y := by
    simp only [gaussianPDFReal]
    rw [mul_assoc, mul_left_comm (exp _), ← exp_add, ← exp_add]
    congr 2; field_simp; ring
  simp only [smul_eq_mul]
  rw [show -(-(v : ℝ) - y) - v = y by ring]
  linear_combination a y * e

theorem integrable_reverse {a : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ y, 0 ≤ a y) (h1 : ∀ y, a y ≤ 1) (w : ℝ) (v : ℝ≥0) :
    Integrable (fun y => exp (-y - v / 2) * a (-y - v)) (gaussianReal w v) := by
  have i : Integrable (fun y => exp (-y - v / 2)) (gaussianReal w v) := by
    refine ((integrable_exp_mul_gaussianReal (μ := w) (v := v) (-1)).const_mul (exp (-v / 2))).congr (.of_forall fun y => ?_)
    simp only
    rw [← exp_add]; congr 1; ring
  exact i.mul_bdd (c := 1) (ha.comp (by fun_prop : Measurable fun y : ℝ => -y - (v : ℝ))).aestronglyMeasurable
    (.of_forall fun y => by rw [Real.norm_of_nonneg (h0 _)]; exact h1 _)

/-- **Detailed balance on average is detailed balance of the rule itself.** The test sees one estimate `y ~ N(w, v)` of the log
ratio `w`. It accepts a move with the probability `a y` and the reversed move with the probability `a' y`. The acceptance
probabilities are balanced at every `w` if and only if `a(y) = e^{-y - v/2} a'(-y - v)` for almost every `y`. -/
theorem balance_iff {a a' : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ y, 0 ≤ a y) (h1 : ∀ y, a y ≤ 1)
    (ha' : Measurable a') (h0' : ∀ y, 0 ≤ a' y) (h1' : ∀ y, a' y ≤ 1) {v : ℝ≥0} (hv : v ≠ 0) :
    (∀ w, acc a v w = exp (-w) * acc a' v (-w)) ↔ ∀ᵐ y, a y = exp (-y - v / 2) * a' (-y - v) := by
  simp only [← acc_reverse a' hv]
  refine ⟨fun h => ae_eq_of_acc ha (by fun_prop) h0 (fun y => mul_nonneg (exp_pos _).le (h0' _)) hv
    (fun w => integrable_rule ha h0 h1 w v) (fun w => integrable_reverse ha' h0' h1' w v) h, fun h w => ?_⟩
  exact integral_congr_ae ((gaussianReal_absolutelyContinuous w hv).ae_le h)

/-- **The rule of Ceperley and Dewing accepts most.** A balanced rule accepts almost no estimate `y` with a probability above
`min{1, e^{-y - v/2}}`. -/
theorem le_penalty {a a' : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ y, 0 ≤ a y) (h1 : ∀ y, a y ≤ 1)
    (ha' : Measurable a') (h0' : ∀ y, 0 ≤ a' y) (h1' : ∀ y, a' y ≤ 1) {v : ℝ≥0} (hv : v ≠ 0)
    (hdb : ∀ w, acc a v w = exp (-w) * acc a' v (-w)) : ∀ᵐ y, a y ≤ min 1 (exp (-y - v / 2)) :=
  ((balance_iff ha h0 h1 ha' h0' h1' hv).mp hdb).mono fun y hy =>
    le_min (h1 y) (hy ▸ mul_le_of_le_one_right (exp_pos _).le (h1' _))

/-- **No balanced rule accepts more often than the penalty test**, at any log ratio. Without noise, only the balance at `w` is
used. -/
theorem acc_le_accN {a a' : ℝ → ℝ} (ha : Measurable a) (h0 : ∀ y, 0 ≤ a y) (h1 : ∀ y, a y ≤ 1)
    (ha' : Measurable a') (h0' : ∀ y, 0 ≤ a' y) (h1' : ∀ y, a' y ≤ 1) {v : ℝ≥0} {w : ℝ}
    (hdb : v ≠ 0 → ∀ w, acc a v w = exp (-w) * acc a' v (-w)) (hw : acc a v w = exp (-w) * acc a' v (-w)) :
    ENNReal.ofReal (acc a v w) ≤ Penalty.accN (NNReal.sqrt v) w := by
  rcases eq_or_ne v 0 with rfl | hv
  · have : acc a 0 w ≤ min 1 (exp (-w)) :=
      le_min (acc_le_one ha h0 h1 _ _) (hw ▸ mul_le_of_le_one_right (exp_pos _).le (acc_le_one ha' h0' h1' _ _))
    simpa [Penalty.accN, Penalty.m] using ENNReal.ofReal_le_ofReal this
  · have e : gaussianReal ((v : ℝ) / 2) v = (gaussianReal w v).map (-w + v / 2 + ·) := by
      rw [gaussianReal_map_const_add]; congr 1; ring
    rw [Penalty.accN_eq, ← NNReal.coe_pow, NNReal.sq_sqrt, e, lintegral_map (by fun_prop) (by fun_prop), acc,
      ofReal_integral_eq_lintegral_ofReal (integrable_rule ha h0 h1 w v) (.of_forall h0)]
    refine lintegral_mono_ae ((gaussianReal_absolutelyContinuous w hv).ae_le
      ((le_penalty ha h0 h1 ha' h0' h1' hv (hdb hv)).mono fun y hy => ?_))
    rw [Penalty.m]
    refine ENNReal.ofReal_le_ofReal (hy.trans (le_of_eq ?_))
    congr 2; ring

end RTS.AnyRule
