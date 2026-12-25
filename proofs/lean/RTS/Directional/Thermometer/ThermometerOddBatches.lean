import RTS.Directional.Thermometer.SplitBatchThermometer

/-! # Odd batches in `prop:thermometer`(iii)

For an odd batch the last datum enters the kick only. The full-batch noise is then a multiple of `L ζ₁ + L ζ₂` plus the
independent noise of that datum, and it is still independent of every function of the half-batch difference. -/

open MeasureTheory ProbabilityTheory

namespace RTS.RevSOdd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The noise `a (L ζ₁ + L ζ₂) + b L ζ₃` is independent of every function of `L ζ₁ - L ζ₂`. The case `b = 0`, `a = 1/2` is
`Thermometer.half_batch_indep`. -/
theorem odd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] (L : E →L[ℝ] F) (a b : ℝ)
    {β : Type*} [MeasurableSpace β] {g : F → β} (hg : Measurable g) :
    IndepFun (fun p : (E × E) × E => a • (L p.1.1 + L p.1.2) + b • L p.2) (fun p : (E × E) × E => g (L p.1.1 - L p.1.2))
      (((stdGaussian E).prod (stdGaussian E)).prod (stdGaussian E)) := by
  have mX : Measurable fun p : (E × E) × E => a • (L p.1.1 + L p.1.2) + b • L p.2 := by
    apply Continuous.measurable; fun_prop
  have mY : Measurable fun p : (E × E) × E => g (L p.1.1 - L p.1.2) := by
    refine hg.comp (Continuous.measurable ?_); fun_prop
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have base : ∀ z : E, ((stdGaussian E).prod (stdGaussian E))
      ((fun p : E × E => a • (L p.1 + L p.2) + b • L z) ⁻¹' s ∩ (fun p : E × E => g (L p.1 - L p.2)) ⁻¹' t) =
      ((stdGaussian E).prod (stdGaussian E)) ((fun p : E × E => a • (L p.1 + L p.2) + b • L z) ⁻¹' s) *
        ((stdGaussian E).prod (stdGaussian E)) ((fun p : E × E => g (L p.1 - L p.2)) ⁻¹' t) := fun z => by
    have h := (Thermometer.indep_sum_diff (E := E)).comp (φ := fun x => a • L x + b • L z) (ψ := fun x => g (L x))
      (by apply Continuous.measurable; fun_prop) (hg.comp L.continuous.measurable)
    have k := h.measure_inter_preimage_eq_mul s t hs ht
    simpa only [Function.comp_def, map_add, map_sub] using k
  rw [Measure.prod_apply_symm ((mX hs).inter (mY ht)), Measure.prod_apply_symm (mX hs)]
  have e : ((stdGaussian E).prod (stdGaussian E)).prod (stdGaussian E) ((fun p : (E × E) × E => g (L p.1.1 - L p.1.2)) ⁻¹' t) =
      ((stdGaussian E).prod (stdGaussian E)) ((fun p : E × E => g (L p.1 - L p.2)) ⁻¹' t) := by
    have : (fun p : (E × E) × E => g (L p.1.1 - L p.1.2)) ⁻¹' t =
        ((fun p : E × E => g (L p.1 - L p.2)) ⁻¹' t) ×ˢ (Set.univ : Set E) := by ext p; simp
    rw [this, Measure.prod_prod, measure_univ, mul_one]
  rw [e, ← lintegral_mul_const' _ _ (measure_ne_top _ _)]
  exact lintegral_congr fun z => base z

end RTS.RevSOdd
