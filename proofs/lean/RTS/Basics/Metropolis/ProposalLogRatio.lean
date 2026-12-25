import RTS.Basics.Metropolis.EnergyErrorSymmetry

/-!
# The log ratio of a proposed pair, for every target and every proposal kernel
(paper: `prop:penalty`, `prop:any-rule`)

`ν` is the law of a proposed pair `(x, x')`, with density `h` relative to a measure that the swap preserves.
On the set `S` of pairs where `h` is positive and finite in both directions, the swap changes the sign of
`Λ = log (h z / h (swap z))` and has the density ratio `e^{-Λ}`. Every finite `ν` has such a density
(`exists_logRatio`), and outside `S` the law and its swap are mutually singular.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped ENNReal

namespace RTS.LogRatio

variable {X : Type*} [MeasurableSpace X]

/-- The pairs that have a positive and finite density in both directions. -/
def S (h : X × X → ℝ≥0∞) : Set (X × X) := {z | (h z ≠ 0 ∧ h z ≠ ∞) ∧ (h z.swap ≠ 0 ∧ h z.swap ≠ ∞)}

/-- `Λ`, minus the log ratio of the exact Metropolis-Hastings test. -/
noncomputable def lr (h : X × X → ℝ≥0∞) (z : X × X) : ℝ := log ((h z).toReal / (h z.swap).toReal)

theorem measurableSet_S {h : X × X → ℝ≥0∞} (mh : Measurable h) : MeasurableSet (S h) := by
  have a : ∀ c : ℝ≥0∞, MeasurableSet {z | h z ≠ c} := fun c => (mh (measurableSet_singleton c)).compl
  have b : ∀ c : ℝ≥0∞, MeasurableSet {z : X × X | h z.swap ≠ c} := fun c =>
    ((mh.comp measurable_swap) (measurableSet_singleton c)).compl
  exact ((a 0).inter (a ∞)).inter ((b 0).inter (b ∞))

theorem swap_mem (h : X × X → ℝ≥0∞) (z : X × X) : z.swap ∈ S h ↔ z ∈ S h := by
  simp only [S, Set.mem_setOf_eq, Prod.swap_swap]; tauto

/-- The swap of a proposed pair satisfies the three conditions of the exactness theorem on `S`. -/
theorem flipSymmetric {ξ : Measure (X × X)} (hξ : ξ.map Prod.swap = ξ) {h : X × X → ℝ≥0∞} (mh : Measurable h) :
    FlipSymmetric ((ξ.withDensity h).restrict (S h)) Prod.swap (lr h) where
  measF := measurable_swap
  measW := by
    have := mh.comp (measurable_swap (α := X) (β := X))
    unfold lr; exact (mh.ennreal_toReal.div this.ennreal_toReal).log
  invol z := Prod.swap_swap z
  odd z := by rw [lr, lr, Prod.swap_swap, ← log_inv, inv_div]
  cov f hf := by
    have mS := measurableSet_S mh
    have ml : Measurable (lr h) := by
      have := mh.comp (measurable_swap (α := X) (β := X))
      unfold lr; exact (mh.ennreal_toReal.div this.ennreal_toReal).log
    have m1 : Measurable fun z : X × X => f z.swap * ENNReal.ofReal (exp (-lr h z)) :=
      (hf.comp measurable_swap).mul (measurable_exp.comp ml.neg).ennreal_ofReal
    rw [← lintegral_indicator mS, ← lintegral_indicator mS,
      lintegral_withDensity_eq_lintegral_mul _ mh (m1.indicator mS),
      lintegral_withDensity_eq_lintegral_mul _ mh (hf.indicator mS)]
    conv_rhs => rw [← hξ, lintegral_map (mh.mul (hf.indicator mS)) measurable_swap]
    refine lintegral_congr fun z => ?_
    simp only [Pi.mul_apply]
    by_cases hz : z ∈ S h
    · have hz' := (swap_mem h z).mpr hz
      rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz']
      obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hz
      have p := ENNReal.toReal_pos a0 a1
      have q := ENNReal.toReal_pos b0 b1
      have e : ENNReal.ofReal (exp (-lr h z)) = h z.swap / h z := by
        rw [lr, ← log_inv, inv_div, exp_log (div_pos q p), ENNReal.ofReal_div_of_pos p, ENNReal.ofReal_toReal a1,
          ENNReal.ofReal_toReal b1]
      rw [e, show h z * (f z.swap * (h z.swap / h z)) = f z.swap * (h z * (h z.swap / h z)) by ring,
        ENNReal.mul_div_cancel a0 a1, mul_comm]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem (fun h' => hz ((swap_mem h z).mp h')), mul_zero, mul_zero]

/-- Every law of a proposed pair has a log ratio. Outside `S` the law and its swap are mutually singular, so no
acceptance probability can balance these moves. -/
theorem exists_logRatio (ν : Measure (X × X)) [IsFiniteMeasure ν] :
    ∃ (T : Set (X × X)) (Λ : X × X → ℝ), MeasurableSet T ∧ (∀ z, z.swap ∈ T ↔ z ∈ T) ∧
      FlipSymmetric (ν.restrict T) Prod.swap Λ ∧ (ν.restrict Tᶜ) ⟂ₘ ((ν.restrict Tᶜ).map Prod.swap) := by
  obtain ⟨ξ, hd⟩ : ∃ ξ, ξ = ν + ν.map Prod.swap := ⟨_, rfl⟩
  have fξ : IsFiniteMeasure ξ := by rw [hd]; infer_instance
  have hξ : ξ.map Prod.swap = ξ := by
    rw [hd, Measure.map_add _ _ measurable_swap, Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq,
      Measure.map_id, add_comm]
  have ac : ν ≪ ξ := by rw [hd]; exact Measure.AbsolutelyContinuous.rfl.add_right _
  obtain ⟨h, hh⟩ : ∃ h, h = ν.rnDeriv ξ := ⟨_, rfl⟩
  have mh : Measurable h := by rw [hh]; exact Measure.measurable_rnDeriv _ _
  have hν : ξ.withDensity h = ν := by rw [hh]; exact Measure.withDensity_rnDeriv_eq _ _ ac
  have F := flipSymmetric hξ mh
  rw [hν] at F
  have mS := measurableSet_S mh
  have m0 : MeasurableSet {z | h z = 0} := mh (measurableSet_singleton 0)
  have z0 : ν {z | h z = 0} = 0 := by
    rw [← hν, withDensity_apply _ m0]
    exact setLIntegral_eq_zero m0 fun z hz => hz
  refine ⟨S h, lr h, mS, swap_mem h, F, {z | h z = 0}, m0, ?_, ?_⟩
  · exact Measure.absolutelyContinuous_of_le (Measure.restrict_le_self) z0
  · have mN : MeasurableSet {z | h z = 0}ᶜ := m0.compl
    rw [Measure.map_apply measurable_swap mN, Measure.restrict_apply (measurable_swap mN)]
    have t : ξ {z | h z = ∞} = 0 := by
      have := Measure.rnDeriv_lt_top ν ξ
      rw [← hh, ae_iff] at this
      simpa using this
    have t' : ξ {z : X × X | h z.swap = ∞} = 0 := by
      have m := mh (measurableSet_singleton ∞)
      have := Measure.map_apply (μ := ξ) (measurable_swap (α := X) (β := X)) m
      rw [hξ] at this
      exact this.symm.trans t
    refine measure_mono_null (t := {z | h z = 0} ∪ ({z | h z = ∞} ∪ {z : X × X | h z.swap = ∞})) ?_
      (measure_union_null z0 (measure_union_null (ac t) (ac t')))
    intro z hz
    obtain ⟨h1, h2⟩ := hz
    simp only [S, Set.mem_compl_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_union] at h1 h2 ⊢
    tauto

/-- With a density `p` of the pair relative to `λ ⊗ λ`, `Λ = log (p(x, x') / p(x', x))` where both are positive. -/
theorem density {l : Measure X} [SFinite l] {p : X × X → ℝ} (mp : Measurable p) (p0 : ∀ z, 0 ≤ p z) :
    FlipSymmetric (((l.prod l).withDensity fun z => ENNReal.ofReal (p z)).restrict {z | 0 < p z ∧ 0 < p z.swap})
      Prod.swap fun z => log (p z / p z.swap) := by
  have F := flipSymmetric (ξ := l.prod l) Measure.prod_swap mp.ennreal_ofReal
  have e1 : S (fun z => ENNReal.ofReal (p z)) = {z | 0 < p z ∧ 0 < p z.swap} := by
    ext z; simp [S]
  have e2 : lr (fun z => ENNReal.ofReal (p z)) = fun z => log (p z / p z.swap) := by
    funext z; rw [lr, ENNReal.toReal_ofReal (p0 _), ENNReal.toReal_ofReal (p0 _)]
  rw [e1, e2] at F; exact F

/-- The law of a proposed pair when the target has the density `d` and the proposal the density `r x`. -/
theorem pair_density {l : Measure X} [SFinite l] {d : X → ℝ} (md : Measurable d) (d0 : ∀ x, 0 ≤ d x) {r : X → X → ℝ}
    (mr : Measurable fun z : X × X => r z.1 z.2) {q : Kernel X X} [IsSFiniteKernel q]
    [SFinite (l.withDensity fun x => ENNReal.ofReal (d x))] (hq : ∀ x, q x = l.withDensity fun y => ENNReal.ofReal (r x y)) :
    (l.withDensity fun x => ENNReal.ofReal (d x)) ⊗ₘ q =
      (l.prod l).withDensity fun z => ENNReal.ofReal (d z.1 * r z.1 z.2) := by
  have m1 : Measurable fun z : X × X => ENNReal.ofReal (d z.1 * r z.1 z.2) := ((md.comp measurable_fst).mul mr).ennreal_ofReal
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [Measure.lintegral_compProd hf, lintegral_withDensity_eq_lintegral_mul _ m1 hf, lintegral_prod _ (m1.mul hf).aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ md.ennreal_ofReal (Measurable.lintegral_kernel_prod_right' hf)]
  refine lintegral_congr fun x => ?_
  have m2 : Measurable fun y => ENNReal.ofReal (r x y) := (mr.comp measurable_prodMk_left).ennreal_ofReal
  have m3 : Measurable fun y => f (x, y) := hf.comp measurable_prodMk_left
  simp only [Pi.mul_apply]
  rw [hq x, lintegral_withDensity_eq_lintegral_mul _ m2 m3, ← lintegral_const_mul _ (m2.mul m3)]
  refine lintegral_congr fun y => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (d0 x)]; ring

end RTS.LogRatio
