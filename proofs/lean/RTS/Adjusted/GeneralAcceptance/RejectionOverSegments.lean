import RTS.Adjusted.Exactness.TestedPathWithRefreshes

/-!
# The rejection rate of a tested path is at most the sum over its segments
(paper: `prop:rejections`(i), and with it the step from one DKD step to a trajectory in `thm:acceptance`)

A path is a list of segments, each a step with an energy error or a refresh, with one test at its end (`thm:refresh`(ii), kernel `TestedPath.tested`).
`rej ρ l` is the mean probability that this test rejects, for a start with the law `ρ`. The main theorem is `rej_le`: it is at most the sum of the
rejection rates of the single segments, each with a start from `ρ`. A refresh has the rejection rate zero (`rej_refresh`).

The proof is a level crossing. Draw `U` uniform on `(0, 1)` and carry the running value `w = log U + W`. The path is rejected when `w` ends at or
above zero (`rej_eq`). Since `w` starts below zero, one of the segments takes it across zero. Every segment preserves the measure `ρ(dz) e^w dw`
(`preserves`), and the start has the restriction of this measure to `w < 0` as its law. So the probability that a given segment crosses is at most
the one for a path that consists of this segment alone.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped ENNReal

namespace RTS.AccTelePath

open TestedPath

variable {Z : Type*} [MeasurableSpace Z] {ρ : Measure Z} {R : Z → Z}

/-- **The rejection rate of a tested path**: the mean of `1 - min {1, e^{-W}}` for a start with the law `ρ`, where `W` is the sum of the energy errors
of the segments. -/
noncomputable def rej (ρ : Measure Z) (l : List (Kernel (Z × ℝ) (Z × ℝ))) : ℝ≥0∞ :=
  ∫⁻ z, ∫⁻ y, (1 - min 1 (ENNReal.ofReal (exp (-y.2)))) ∂runK l (z, 0) ∂ρ

theorem measurable_test : Measurable fun y : Z × ℝ => 1 - min 1 (ENNReal.ofReal (exp (-y.2))) := by fun_prop

/-- The indicator of a running value at or above zero. -/
noncomputable def above (y : Z × ℝ) : ℝ≥0∞ := if y.2 < 0 then 0 else 1

theorem measurable_above : Measurable (above : Z × ℝ → ℝ≥0∞) :=
  Measurable.ite (measurable_snd measurableSet_Iio) measurable_const measurable_const

variable [IsProbabilityMeasure ρ]

/-- A segment preserves the measure `ρ(dz) e^w dw`. -/
theorem preserves {κ : Kernel (Z × ℝ) (Z × ℝ)} (h : Segment ρ R κ) {G : Z × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ y, ∫⁻ y', G y' ∂κ y ∂(ρ.prod expMeasure) = ∫⁻ y, G y ∂(ρ.prod expMeasure) := by
  have := h.markov
  simpa using h.dual (fun _ => 1) G measurable_const hG

/-- The rejection rate in terms of the running value: it starts below zero with the law `e^w dw`, and the path is rejected when it ends at or above zero. -/
theorem rej_eq {l : List (Kernel (Z × ℝ) (Z × ℝ))} (hl : ∀ κ ∈ l, Segment ρ R κ) :
    rej ρ l = ∫⁻ y, neg01 y * run l above y ∂(ρ.prod expMeasure) := by
  have := markov_runK l fun κ h => (hl κ h).markov
  have m0 : Measurable fun y : Z × ℝ => neg01 y * run l above y := measurable_neg01.mul (measurable_run l measurable_above)
  rw [lintegral_prod _ m0.aemeasurable]
  refine lintegral_congr fun z => ?_
  have s : ∀ w, neg01 (z, w) * run l above (z, w) = ∫⁻ y, neg w * (if w + y.2 < 0 then 0 else 1) ∂runK l (z, 0) := fun w => by
    rw [run_shift l hl measurable_above, run_eq l (measurable_shift w measurable_above),
      ← lintegral_const_mul _ (measurable_shift w measurable_above)]
    rfl
  have m : Measurable fun p : ℝ × (Z × ℝ) => neg p.1 * (if p.1 + p.2.2 < 0 then (0 : ℝ≥0∞) else 1) :=
    (measurable_neg.comp measurable_fst).mul
      (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const)
  simp only [s]
  rw [lintegral_lintegral_swap m.aemeasurable]
  exact lintegral_congr fun y => (tail_compl y.2).symm

theorem run_le_one (l : List (Kernel (Z × ℝ) (Z × ℝ))) (hl : ∀ κ ∈ l, Segment ρ R κ) (y : Z × ℝ) : run l above y ≤ 1 := by
  have := markov_runK l fun κ h => (hl κ h).markov
  rw [run_eq l measurable_above]
  refine (lintegral_mono fun y' => ?_).trans (by rw [lintegral_one, measure_univ])
  unfold above; split_ifs <;> simp

/-- The first segment and the rest of the path. -/
theorem rej_cons {κ : Kernel (Z × ℝ) (Z × ℝ)} {l : List (Kernel (Z × ℝ) (Z × ℝ))} (hκ : Segment ρ R κ) (hl : ∀ κ ∈ l, Segment ρ R κ) :
    rej ρ (κ :: l) ≤ rej ρ [κ] + rej ρ l := by
  have h1 : ∀ κ' ∈ [κ], Segment ρ R κ' := fun κ' h => by rw [List.mem_singleton.mp h]; exact hκ
  have h2 : ∀ κ' ∈ κ :: l, Segment ρ R κ' := fun κ' h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact hκ
    · exact hl κ' h
  rw [rej_eq h2, rej_eq h1, rej_eq hl]
  simp only [run]
  have n0 := measurable_neg01 (Z := Z)
  have mr : Measurable fun y : Z × ℝ => neg01 y * run l above y := n0.mul (measurable_run l measurable_above)
  have split : ∀ y, neg01 y * ∫⁻ y', run l above y' ∂κ y ≤ neg01 y * ∫⁻ y', above y' ∂κ y + ∫⁻ y', neg01 y' * run l above y' ∂κ y := fun y => by
    have a : ∫⁻ y', run l above y' ∂κ y ≤ ∫⁻ y', above y' ∂κ y + ∫⁻ y', neg01 y' * run l above y' ∂κ y := by
      rw [← lintegral_add_left measurable_above]
      refine lintegral_mono fun y' => ?_
      by_cases h : y'.2 < 0
      · simp [above, neg01, h]
      · simpa [above, neg01, h] using run_le_one l hl y'
    have n1 : neg01 y ≤ 1 := by unfold neg01; split_ifs <;> simp
    calc neg01 y * ∫⁻ y', run l above y' ∂κ y ≤ neg01 y * (∫⁻ y', above y' ∂κ y + ∫⁻ y', neg01 y' * run l above y' ∂κ y) := by gcongr
      _ = neg01 y * ∫⁻ y', above y' ∂κ y + neg01 y * ∫⁻ y', neg01 y' * run l above y' ∂κ y := mul_add _ _ _
      _ ≤ _ := by gcongr; exact mul_le_of_le_one_left' n1
  have ma : Measurable fun y : Z × ℝ => neg01 y * ∫⁻ y', above y' ∂κ y := n0.mul measurable_above.lintegral_kernel
  refine (lintegral_mono split).trans (le_of_eq ?_)
  rw [lintegral_add_left ma, preserves hκ mr]

/-- **The rejection rate of a tested path is at most the sum of the rejection rates of its segments.** Each segment on the right starts from `ρ`. -/
theorem rej_le {l : List (Kernel (Z × ℝ) (Z × ℝ))} (hl : ∀ κ ∈ l, Segment ρ R κ) : rej ρ l ≤ (l.map fun κ => rej ρ [κ]).sum := by
  induction l with
  | nil =>
    have m := measurable_test (Z := Z)
    simp only [rej, runK, Kernel.id_apply]
    simp [lintegral_dirac' _ m]
  | cons κ l ih =>
    rw [List.map_cons, List.sum_cons]
    exact (rej_cons (hl κ (by simp)) fun κ' h => hl κ' (by simp [h])).trans (by gcongr; exact ih fun κ' h => hl κ' (by simp [h]))

/-! ### Single segments -/

omit [IsProbabilityMeasure ρ] in
theorem rej_single (κ : Kernel (Z × ℝ) (Z × ℝ)) : rej ρ [κ] = ∫⁻ z, ∫⁻ y, (1 - min 1 (ENNReal.ofReal (exp (-y.2)))) ∂κ (z, 0) ∂ρ := by
  unfold rej runK runK
  rw [Kernel.id_comp]

/-- A step with fresh randomness is rejected with the mean probability `1 - E min {1, e^{-W}}`. -/
theorem rej_batch {B : Type*} [MeasurableSpace B] {Ξ : Measure B} [IsProbabilityMeasure Ξ] {Ψ : B → Z → Z} {V : B → Z → ℝ}
    (hΨ : Measurable fun p : Z × B => Ψ p.2 p.1) (hV : Measurable fun p : Z × B => V p.2 p.1) :
    rej ρ [batchK Ξ Ψ V] = ∫⁻ p, (1 - acc (fun p : Z × B => V p.2 p.1) p) ∂(ρ.prod Ξ) := by
  have m : Measurable fun p : Z × B => 1 - acc (fun p : Z × B => V p.2 p.1) p := measurable_const.sub (measurable_acc hV)
  rw [rej_single, lintegral_prod _ m.aemeasurable]
  refine lintegral_congr fun z => ?_
  rw [lintegral_batchK hΨ hV measurable_test]
  simp only [zero_add, acc]

omit [IsProbabilityMeasure ρ] in
/-- A refresh changes no energy, so it adds nothing to the rejection rate. -/
theorem rej_refresh (O : Kernel Z Z) [IsMarkovKernel O] : rej ρ [refreshK O] = 0 := by
  rw [rej_single]
  simp [lintegral_refreshK O measurable_test]

end RTS.AccTelePath
