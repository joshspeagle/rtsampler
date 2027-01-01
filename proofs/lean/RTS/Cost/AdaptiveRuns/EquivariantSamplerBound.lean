import RTS.Cost.AdaptiveRuns.GaussianOracle

/-!
# Shifts of a density (paper: `prop:cramer-rao`(ii),(iii))
-/

open MeasureTheory Measure Real ProbabilityTheory Filter Topology Finset
open scoped RealInnerProductSpace ENNReal

namespace RTS.Oracle

open ShiftedNoise

/-! ### Shifts of a density -/

section Density

variable {V : Type*} [NormedAddCommGroup V] [MeasureSpace V] [BorelSpace V] [SecondCountableTopology V]
  [(volume : Measure V).IsAddRightInvariant] {p : V → ℝ}

/-- The law with density `p`. -/
noncomputable def lawOf (p : V → ℝ) : Measure V := (volume : Measure V).withDensity fun y => ENNReal.ofReal (p y)

/-- `∫ (p(y - u) - p(y))² / p(y) dy`. -/
noncomputable def chi (p : V → ℝ) (u : V) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal ((p (y - u) - p y) ^ 2 / p y)

/-- The density ratio of the shifted law. -/
noncomputable def ratio (p : V → ℝ) (u y : V) : ℝ := p (y - u) / p y

theorem lintegral_lawOf (mp : Measurable p) {H : V → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H y ∂lawOf p = ∫⁻ y, ENNReal.ofReal (p y) * H y := by
  rw [lawOf, lintegral_withDensity_eq_lintegral_mul _ mp.ennreal_ofReal hH]; rfl

theorem measurable_ratio (mp : Measurable p) (u : V) : Measurable (ratio p u) :=
  (mp.comp (measurable_id.sub_const u)).div mp

theorem shift_start (mp : Measurable p) (p0 : ∀ y, 0 < p y) (u : V) {H : V → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ y, H (y + u) ∂lawOf p = ∫⁻ y, H y * ENNReal.ofReal (ratio p u y) ∂lawOf p := by
  rw [lintegral_lawOf mp (H := fun y => H (y + u)) (hH.comp (measurable_id.add_const u)),
    lintegral_lawOf mp (H := fun y => H y * ENNReal.ofReal (ratio p u y)) (hH.mul (measurable_ratio mp u).ennreal_ofReal)]
  have := lintegral_add_right_eq_self (μ := (volume : Measure V)) (fun y => ENNReal.ofReal (p (y - u)) * H y) u
  simp only [add_sub_cancel_right] at this
  rw [this]
  refine lintegral_congr fun y => ?_
  rw [mul_comm (H y), ← mul_assoc, ← ENNReal.ofReal_mul (p0 y).le, ratio, mul_div_cancel₀ _ (p0 y).ne']

variable [IsProbabilityMeasure (lawOf p)]

theorem ratio_facts (mp : Measurable p) (p0 : ∀ y, 0 < p y) {u : V} (hu : chi p u ≠ ∞) :
    MemLp (ratio p u) 2 (lawOf p) ∧ ∫ y, ratio p u y ∂lawOf p = 1 ∧
      ∫ y, ratio p u y ^ 2 ∂lawOf p - 1 = (chi p u).toReal := by
  have mr := measurable_ratio mp u
  have r0 : ∀ y, 0 ≤ ratio p u y := fun y => (div_pos (p0 _) (p0 _)).le
  have e1 : ∫⁻ y, ENNReal.ofReal (ratio p u y) ∂lawOf p = 1 := by
    have := shift_start mp p0 u (H := fun _ => 1) measurable_const
    simpa using this.symm
  have e2 : ∫⁻ y, ENNReal.ofReal ((ratio p u y - 1) ^ 2) ∂lawOf p = chi p u := by
    rw [lintegral_lawOf mp (by fun_prop), chi]
    refine lintegral_congr fun y => ?_
    rw [← ENNReal.ofReal_mul (p0 y).le, ratio]
    congr 1
    have := (p0 y).ne'
    field_simp
  have L1 : MemLp (fun y => ratio p u y - 1) 2 (lawOf p) := by
    refine (memLp_two_iff_integrable_sq (mr.sub_const 1).aestronglyMeasurable).mpr ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun y => sq_nonneg _), e2]
    exact hu.lt_top
  have L2 : MemLp (ratio p u) 2 (lawOf p) := (L1.add (memLp_const (1:ℝ))).ae_eq (.of_forall fun y => by simp)
  have i1 : ∫ y, ratio p u y ∂lawOf p = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall r0) mr.aestronglyMeasurable, e1, ENNReal.toReal_one]
  refine ⟨L2, i1, ?_⟩
  have i2 : ∫ y, (ratio p u y - 1) ^ 2 ∂lawOf p = (chi p u).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y => sq_nonneg _) (by fun_prop), e2]
  rw [← i2]
  have e : ∀ y, (ratio p u y - 1) ^ 2 = ratio p u y ^ 2 - (2 * ratio p u y - 1) := fun y => by ring
  have i3 : Integrable (ratio p u) (lawOf p) := L2.integrable one_le_two
  simp only [e]
  have s := integral_sub L2.integrable_sq ((i3.const_mul 2).sub (integrable_const 1))
  simp only [Pi.sub_apply] at s
  rw [s, integral_sub (i3.const_mul 2) (integrable_const 1), integral_const_mul, i1]
  simp; norm_num

end Density

/-! ### Measure-preserving maps -/

theorem mean_mp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} {u : α → β}
    (hu : MeasurePreserving u μ ν) {g : β → ℝ} (hg : Measurable g) : ∫ a, g (u a) ∂μ = ∫ b, g b ∂ν := by
  rw [← hu.map_eq, integral_map hu.measurable.aemeasurable hg.aestronglyMeasurable]

end RTS.Oracle
