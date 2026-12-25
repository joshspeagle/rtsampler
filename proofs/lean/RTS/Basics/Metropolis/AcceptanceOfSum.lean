import RTS.Basics.Metropolis.EnergyErrorSymmetry

/-!
# Acceptance of a sum (paper: `lem:fluct`)

A law `μ` on the line satisfies the fluctuation relation if `p(-x) = e^{-x} p(x)`. The proof
symmetrizes both variables and then compares integrands pointwise, so it needs no derivative of
the acceptance function.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace RTS.Acceptance

/-- The fluctuation relation `p(-x) = e^{-x} p(x)`, tested on nonnegative functions. -/
def Fluct (μ : Measure ℝ) : Prop :=
  ∀ f : ℝ → ℝ≥0∞, Measurable f →
    ∫⁻ x, f (-x) * ENNReal.ofReal (exp (-x)) ∂μ = ∫⁻ x, f x ∂μ

/-- The work of a flip-symmetric proposal satisfies the relation. -/
theorem fluct_of_flipSymmetric {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {F : Ω → Ω}
    {W : Ω → ℝ} (h : FlipSymmetric P F W) : Fluct (P.map W) := by
  intro f hf
  have h1 : Measurable fun x : ℝ => f (-x) * ENNReal.ofReal (exp (-x)) := by fun_prop
  rw [lintegral_map h1 h.measW, lintegral_map hf h.measW]
  exact (crooks h hf).symm

/-- The mean acceptance `A = E min {1, e^{-X}}`. -/
noncomputable def meanAcc (μ : Measure ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (min 1 (exp (-x))) ∂μ

theorem pointwise (a b : ℝ) :
    min 1 (a * b) + min a b ≤ (1 + a) * min 1 b := by
  rcases le_total b 1 with h | h
  · rw [min_eq_right h]
    nlinarith [min_le_right 1 (a * b), min_le_right a b]
  · rw [min_eq_left h]
    nlinarith [min_le_left 1 (a * b), min_le_left a b]

theorem exp_mul_min (x y : ℝ) : exp (-x) * min 1 (exp (-(-x + y))) = min (exp (-x)) (exp (-y)) := by
  rw [mul_min_of_nonneg _ _ (exp_pos _).le, mul_one, ← exp_add]
  congr 2; ring

variable {μ ν : Measure ℝ}

theorem Fluct.two_mul (h : Fluct μ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    2 * ∫⁻ x, f x ∂μ = ∫⁻ x, (f x + f (-x) * ENNReal.ofReal (exp (-x))) ∂μ := by
  rw [lintegral_add_left hf, h f hf, _root_.two_mul]

/-- `lem:fluct`: `A(X + Y) ≤ A(Y)` for independent `X ∼ μ`, `Y ∼ ν`. -/
theorem meanAcc_add_le_right [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Fluct μ)
    (hν : Fluct ν) : meanAcc ((μ.prod ν).map fun p => p.1 + p.2) ≤ meanAcc ν := by
  let m : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (min 1 (exp (-x)))
  let e : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (exp (-x))
  have mm : Measurable m := by fun_prop
  have me : Measurable e := by fun_prop
  have hA : meanAcc ((μ.prod ν).map fun p => p.1 + p.2) = ∫⁻ x, ∫⁻ y, m (x + y) ∂ν ∂μ := by
    unfold meanAcc
    rw [lintegral_map mm (by fun_prop), lintegral_prod _ (by fun_prop)]
  have mg : Measurable fun x => ∫⁻ y, m (x + y) ∂ν :=
    Measurable.lintegral_prod_right' (f := fun p : ℝ × ℝ => m (p.1 + p.2)) (by fun_prop)
  -- four times each side as a double integral
  have hL : 4 * ∫⁻ x, ∫⁻ y, m (x + y) ∂ν ∂μ =
      ∫⁻ x, ∫⁻ y, ((m (x + y) + m (x + -y) * e y) +
        (m (-x + y) + m (-x + -y) * e y) * e x) ∂ν ∂μ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc, hμ.two_mul mg, ← lintegral_const_mul 2 (by
      fun_prop)]
    refine lintegral_congr fun x => ?_
    rw [mul_add, ← mul_assoc, hν.two_mul (f := fun y => m (x + y)) (by fun_prop),
      hν.two_mul (f := fun y => m (-x + y)) (by fun_prop), ← lintegral_mul_const _ (by fun_prop),
      ← lintegral_add_left (by fun_prop)]
  have hR : 4 * ∫⁻ y, m y ∂ν =
      ∫⁻ x, ∫⁻ y, ((1 + e x) * (m y + m (-y) * e y)) ∂ν ∂μ := by
    have h1 : ∫⁻ x, (1 + e x) ∂μ = 2 := by
      have := hμ.two_mul (f := fun _ => 1) measurable_const
      simp only [lintegral_const, measure_univ, mul_one, one_mul] at this
      exact this.symm
    have h2 : ∀ x, ∫⁻ y, ((1 + e x) * (m y + m (-y) * e y)) ∂ν = (1 + e x) * (2 * ∫⁻ y, m y ∂ν) :=
      fun x => by rw [lintegral_const_mul _ (by fun_prop), hν.two_mul mm]
    simp_rw [h2]
    rw [lintegral_mul_const _ (by fun_prop), h1, ← mul_assoc]; norm_num
  have key : 4 * ∫⁻ x, ∫⁻ y, m (x + y) ∂ν ∂μ ≤ 4 * ∫⁻ y, m y ∂ν := by
    rw [hL, hR]
    refine lintegral_mono fun x => lintegral_mono fun y => ?_
    have p1 := exp_pos (-x)
    have p2 := exp_pos (-y)
    have q : ∀ z : ℝ, 0 ≤ min 1 (exp z) := fun z => le_min zero_le_one (exp_pos _).le
    simp only [m, e]
    rw [← ENNReal.ofReal_one]
    simp only [← ENNReal.ofReal_mul (q _), ← ENNReal.ofReal_add (q _) (mul_nonneg (q _) p2.le),
      ← ENNReal.ofReal_mul (add_nonneg (q _) (mul_nonneg (q _) p2.le)),
      ← ENNReal.ofReal_add zero_le_one p1.le,
      ← ENNReal.ofReal_add (add_nonneg (q _) (mul_nonneg (q _) p2.le))
        (mul_nonneg (add_nonneg (q _) (mul_nonneg (q _) p2.le)) p1.le),
      ← ENNReal.ofReal_mul (add_nonneg zero_le_one p1.le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have a1 : min 1 (exp (-(x + -y))) * exp (-y) = min (exp (-x)) (exp (-y)) := by
      rw [mul_comm, show x + -y = -y + x by ring, exp_mul_min, min_comm]
    have a2 : min 1 (exp (-(-x + y))) * exp (-x) = min (exp (-x)) (exp (-y)) := by
      rw [mul_comm, exp_mul_min]
    have a3 : min 1 (exp (-(-x + -y))) * exp (-y) * exp (-x) = min 1 (exp (-(x + y))) := by
      rw [mul_assoc, ← exp_add, mul_comm, mul_min_of_nonneg _ _ (exp_pos _).le, mul_one, ← exp_add,
        min_comm]
      congr 1
      · rw [← exp_zero]; congr 1; ring
      · congr 1; ring
    have a4 : min 1 (exp (- -y)) * exp (-y) = min 1 (exp (-y)) := by
      rw [mul_comm, mul_min_of_nonneg _ _ (exp_pos _).le, mul_one, ← exp_add, min_comm]
      congr 1; simp
    have a5 : exp (-(x + y)) = exp (-x) * exp (-y) := by rw [← exp_add]; congr 1; ring
    have := pointwise (exp (-x)) (exp (-y))
    rw [add_mul, a1, a2, a3, a4, a5]
    nlinarith
  rw [hA]
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp key

/-- `lem:fluct`: `A(X + Y) ≤ min {A(X), A(Y)}`. -/
theorem meanAcc_add_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Fluct μ)
    (hν : Fluct ν) :
    meanAcc ((μ.prod ν).map fun p => p.1 + p.2) ≤ min (meanAcc μ) (meanAcc ν) := by
  refine le_min ?_ (meanAcc_add_le_right hμ hν)
  have : (μ.prod ν).map (fun p : ℝ × ℝ => p.1 + p.2) = (ν.prod μ).map fun p => p.1 + p.2 := by
    rw [← Measure.prod_swap, Measure.map_map (by fun_prop) measurable_swap]
    congr 1; ext p; simp [add_comm]
  rw [this]
  exact meanAcc_add_le_right hν hμ

/-- Under the relation, `A = P(X < 0) + P(X ≤ 0)`. -/
theorem Fluct.meanAcc_eq (h : Fluct μ) : meanAcc μ = μ (Set.Iio 0) + μ (Set.Iic 0) := by
  have hm : Measurable ((Set.Iic (0 : ℝ)).indicator fun _ => (1 : ℝ≥0∞)) :=
    measurable_const.indicator measurableSet_Iic
  have h1 := h _ hm
  rw [lintegral_indicator_const measurableSet_Iic, one_mul] at h1
  have h2 : ∫⁻ x, (Set.Iio (0 : ℝ)).indicator (fun _ => (1 : ℝ≥0∞)) x ∂μ = μ (Set.Iio 0) := by
    rw [lintegral_indicator_const measurableSet_Iio, one_mul]
  rw [← h1, ← h2, ← lintegral_add_left (measurable_const.indicator measurableSet_Iio)]
  refine lintegral_congr fun x => ?_
  rcases lt_or_ge x 0 with hx | hx
  · have : (1 : ℝ) ≤ exp (-x) := one_le_exp (by linarith)
    simp [hx, min_eq_left this]
  · have : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    simp [hx]

/-- `N(t²/2, t²)` satisfies the relation. -/
theorem fluct_gaussian {t : NNReal} (ht : t ≠ 0) :
    Fluct (gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2)) := by
  intro f hf
  have hv : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  rw [gaussianReal_of_var_ne_zero _ hv,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf,
    ← lintegral_neg_eq_self (fun x => (gaussianPDF ((t : ℝ) ^ 2 / 2) (t ^ 2) * f) x)]
  refine lintegral_congr fun x => ?_
  simp only [Pi.mul_apply, gaussianPDF]
  have : gaussianPDFReal ((t : ℝ) ^ 2 / 2) (t ^ 2) (-x) =
      gaussianPDFReal ((t : ℝ) ^ 2 / 2) (t ^ 2) x * exp (-x) := by
    simp only [gaussianPDFReal, NNReal.coe_pow]
    rw [mul_assoc _ (exp _) (exp (-x)), ← exp_add]
    congr 2
    field_simp
    ring
  rw [this, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  ring

/-- `lem:fluct`, last claim: an independent `N(t²/2, t²)` term caps the acceptance at
`2 Φ(-t/2)`. -/
theorem meanAcc_add_gaussian_le [IsProbabilityMeasure μ] (hμ : Fluct μ) {t : NNReal} (ht : t ≠ 0) :
    meanAcc ((μ.prod (gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2))).map fun p => p.1 + p.2) ≤
      2 * gaussianReal 0 1 (Set.Iic (-(t : ℝ) / 2)) := by
  refine (meanAcc_add_le_right hμ (fluct_gaussian ht)).trans ?_
  rw [(fluct_gaussian ht).meanAcc_eq, two_mul]
  have tp : 0 < (t : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr ht
  have h1 : gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2) (Set.Iic 0) =
      gaussianReal 0 1 (Set.Iic (-(t : ℝ) / 2)) := by
    have : gaussianReal ((t : ℝ) ^ 2 / 2) (t ^ 2) =
        (gaussianReal 0 1).map fun x => (t : ℝ) ^ 2 / 2 + t * x := by
      rw [show (fun x : ℝ => (t : ℝ) ^ 2 / 2 + t * x) = ((t : ℝ) ^ 2 / 2 + ·) ∘ ((t : ℝ) * ·) from rfl,
        ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_const_add]
      congr 1
      · simp
      · ext; simp
    rw [this, Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> nlinarith
  rw [h1]
  exact add_le_add ((measure_mono Set.Iio_subset_Iic_self).trans h1.le) le_rfl

end RTS.Acceptance
