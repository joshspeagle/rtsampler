import RTS.Adjusted.OffShell.OffShellSign

/-!
# The mean constant of independent choices of the steps (paper: `prop:off-shell`(iii))

Every step draws its composition `l j` with probability `P {j}`, independently. `bbar` is the mean of the constants `β₂`.
`lip_m`: the function `m` along the flow in the plane is Lipschitz on bounded times.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelRand

open Sampler FlowSteps MixtLimit ShelLim ShelFlow ShelSign

variable {J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] (P : Measure J) [IsProbabilityMeasure P]
  (l : J → List Sub)

/-- The mean of the constants `β₂`. -/
noncomputable def bbar : ℝ := ∑ j, P.real {j} * ShadowWord.beta (l j)

/-- `m` is Lipschitz on bounded times. -/
theorem lip_m (r θ : ℝ) : ∃ C, 0 ≤ C ∧ ∀ s h, 0 ≤ s → 0 ≤ h → s + h ≤ θ → |ShelFlow.mt r s - ShelFlow.mt r (s + h)| ≤ C * h := by
  have c : Continuous fun t => 2 * qq r t * ShelFlow.mt r t :=
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun t => (dq r t).continuousAt)).mul
      (continuous_iff_continuousAt.mpr fun t => (dm r t).continuousAt)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := 0) (b := θ)).exists_bound_of_continuousOn c.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun s h s0 h0 hs => ?_⟩
  have b : ∀ t ∈ Icc s (s + h), ‖2 * qq r t * ShelFlow.mt r t‖ ≤ max C 0 := fun t ht =>
    (hC t ⟨s0.trans ht.1, ht.2.trans hs⟩).trans (le_max_left _ _)
  have := (convex_Icc s (s + h)).norm_image_sub_le_of_norm_hasDerivWithin_le (fun t _ => (dm r t).hasDerivWithinAt) b
    (right_mem_Icc.mpr (by linarith)) (left_mem_Icc.mpr (by linarith))
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, show s - (s + h) = -h by ring, abs_neg, abs_of_nonneg h0] at this

end RTS.ShelRand
