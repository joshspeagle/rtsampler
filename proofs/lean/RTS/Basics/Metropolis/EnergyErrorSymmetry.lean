import Mathlib

/-!
# Energy-error symmetry and exactness of the adjusted chain
(paper: `thm:jacobian`(iii), `thm:exactness`)

`P` is the equilibrium law, `F = R ∘ Ψ` the flipped trajectory map, `W` the energy error. The
change of variables enters as `hF`; `changeOfVariables` derives it from a phase-space Jacobian.
-/

open MeasureTheory Real
open scoped ENNReal

namespace RTS

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The hypotheses shared by the results below. -/
structure FlipSymmetric (P : Measure Ω) (F : Ω → Ω) (W : Ω → ℝ) : Prop where
  measF : Measurable F
  measW : Measurable W
  invol : ∀ z, F (F z) = z
  odd : ∀ z, W (F z) = -W z
  cov : ∀ f : Ω → ℝ≥0∞, Measurable f →
    ∫⁻ z, f (F z) * ENNReal.ofReal (exp (-W z)) ∂P = ∫⁻ z, f z ∂P

/-- Derives the structure from a reference measure `μ`, a positive density `ρ` and a positive
Jacobian `J` of the involution `F`, with `W = -log (ρ(F z) J(z) / ρ(z))` as in `eq:W`. -/
theorem changeOfVariables {μ : Measure Ω} {F : Ω → Ω} {ρ J : Ω → ℝ} (hFm : Measurable F)
    (hρm : Measurable ρ) (hJm : Measurable J) (hρ : ∀ z, 0 < ρ z) (hJ : ∀ z, 0 < J z)
    (hinv : ∀ z, F (F z) = z) (hJJ : ∀ z, J (F z) * J z = 1)
    (hcov : ∀ f : Ω → ℝ≥0∞, Measurable f →
      ∫⁻ z, f (F z) * ENNReal.ofReal (J z) ∂μ = ∫⁻ z, f z ∂μ) :
    FlipSymmetric (μ.withDensity fun z => ENNReal.ofReal (ρ z)) F
      (fun z => -log (ρ (F z) * J z / ρ z)) where
  measF := hFm
  measW := ((((hρm.comp hFm).mul hJm).div hρm).log).neg
  invol := hinv
  odd z := by
    rw [hinv, neg_neg, ← log_inv]
    congr 1
    have h1 := (hρ z).ne'
    have h2 := (hρ (F z)).ne'
    have h3 := (hJ z).ne'
    have h4 : J (F z) = (J z)⁻¹ := eq_inv_of_mul_eq_one_left (hJJ z)
    rw [h4]; field_simp
  cov f hf := by
    have hd : Measurable fun z => ENNReal.ofReal (ρ z) := hρm.ennreal_ofReal
    have hW : Measurable fun z => ENNReal.ofReal (exp (- -log (ρ (F z) * J z / ρ z))) :=
      (measurable_exp.comp (((((hρm.comp hFm).mul hJm).div hρm).log).neg.neg)).ennreal_ofReal
    have wd : ∀ g : Ω → ℝ≥0∞, Measurable g →
        ∫⁻ z, g z ∂(μ.withDensity fun z => ENNReal.ofReal (ρ z)) =
          ∫⁻ z, ENNReal.ofReal (ρ z) * g z ∂μ :=
      fun g hg => lintegral_withDensity_eq_lintegral_mul _ hd hg
    rw [wd _ hf, wd (fun z => f (F z) * ENNReal.ofReal (exp (- -log (ρ (F z) * J z / ρ z))))
      ((hf.comp hFm).mul hW), ← hcov (fun z => ENNReal.ofReal (ρ z) * f z) (hd.mul hf)]
    refine lintegral_congr fun z => ?_
    simp only [neg_neg]
    rw [exp_log (div_pos (mul_pos (hρ _) (hJ _)) (hρ _))]
    have : ENNReal.ofReal (ρ z) * ENNReal.ofReal (ρ (F z) * J z / ρ z) =
        ENNReal.ofReal (ρ (F z)) * ENNReal.ofReal (J z) := by
      rw [← ENNReal.ofReal_mul (hρ z).le, ← ENNReal.ofReal_mul (hρ _).le]
      congr 1
      field_simp [(hρ z).ne']
    calc _ = f (F z) * (ENNReal.ofReal (ρ z) * ENNReal.ofReal (ρ (F z) * J z / ρ z)) := by ring
      _ = _ := by rw [this]; ring

variable {P : Measure Ω} {F : Ω → Ω} {W : Ω → ℝ}

/-- `thm:jacobian`(iii): `E e^{-W} = 1`. -/
theorem lintegral_exp_neg [IsProbabilityMeasure P] (h : FlipSymmetric P F W) :
    ∫⁻ z, ENNReal.ofReal (exp (-W z)) ∂P = 1 := by
  simpa using h.cov (fun _ => 1) measurable_const

/-- `thm:jacobian`(iii): `E f(W) = E[f(-W) e^{-W}]`. -/
theorem crooks (h : FlipSymmetric P F W) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f (W z) ∂P = ∫⁻ z, f (-W z) * ENNReal.ofReal (exp (-W z)) ∂P := by
  rw [← h.cov (fun z => f (W z)) (hf.comp h.measW)]
  simp only [h.odd]

/-- `thm:jacobian`(iii): `E W ≥ 0`. -/
theorem integral_W_nonneg [IsProbabilityMeasure P] (h : FlipSymmetric P F W)
    (hW : Integrable W P) : 0 ≤ ∫ z, W z ∂P := by
  have hm : Measurable fun z => exp (-W z) := measurable_exp.comp h.measW.neg
  have h1 : ∫ z, exp (-W z) ∂P = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => (exp_pos _).le)
      hm.aestronglyMeasurable, lintegral_exp_neg h]; simp
  have hi : Integrable (fun z => exp (-W z)) P := by
    by_contra hc
    rw [integral_undef hc] at h1; exact zero_ne_one h1
  have : ∫ z, (1 - W z) ∂P ≤ ∫ z, exp (-W z) ∂P :=
    integral_mono ((integrable_const _).sub hW) hi fun z => by
      have := add_one_le_exp (-W z); simp only; linarith
  rw [integral_sub (integrable_const _) hW, h1] at this
  simp at this; exact this

/-- The Metropolis acceptance probability `min {1, e^{-W}}`. -/
noncomputable def acc (W : Ω → ℝ) (z : Ω) : ℝ≥0∞ := min 1 (ENNReal.ofReal (exp (-W z)))

omit [MeasurableSpace Ω] in
theorem acc_le_one (z : Ω) : acc W z ≤ 1 := min_le_left _ _

theorem measurable_acc (hW : Measurable W) : Measurable (acc W) :=
  measurable_const.min (measurable_exp.comp hW.neg).ennreal_ofReal

/-- Detailed balance of the accepted moves. -/
theorem lintegral_acc_comp (h : FlipSymmetric P F W) {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, acc W z * g (F z) ∂P = ∫⁻ z, acc W z * g z ∂P := by
  rw [← h.cov (fun z => acc W z * g z) ((measurable_acc h.measW).mul hg)]
  refine lintegral_congr fun z => ?_
  have : acc W z = acc W (F z) * ENNReal.ofReal (exp (-W z)) := by
    unfold acc
    have e1 : ENNReal.ofReal (exp (W z)) * ENNReal.ofReal (exp (-W z)) = 1 := by
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; simp
    rw [h.odd, neg_neg, min_mul, one_mul, e1, min_comm]
  rw [this]; ring

/-- `thm:exactness`(i), core: the kernel that moves to `F z` with probability `min {1, e^{-W}}`
and otherwise stays preserves `P`. -/
theorem metropolis_invariant [IsProbabilityMeasure P] (h : FlipSymmetric P F W)
    {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, (acc W z * g (F z) + (1 - acc W z) * g z) ∂P = ∫⁻ z, g z ∂P := by
  have ha := measurable_acc h.measW
  have hgF : Measurable fun z => acc W z * g (F z) := ha.mul (hg.comp h.measF)
  have hgg : Measurable fun z => acc W z * g z := ha.mul hg
  rw [lintegral_add_left hgF, lintegral_acc_comp h hg, ← lintegral_add_left hgg]
  refine lintegral_congr fun z => ?_
  rw [← add_mul, add_tsub_cancel_of_le (acc_le_one z), one_mul]

/-- `thm:exactness`(i): the ray-tracing kernel moves to `Ψ z = R (F z)` on acceptance and flips
to `R z` on rejection. It preserves `P` when the flip `R` does. -/
theorem adjusted_chain_invariant [IsProbabilityMeasure P] (h : FlipSymmetric P F W)
    {R : Ω → Ω} (hR : MeasurePreserving R P P) {g : Ω → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, (acc W z * g (R (F z)) + (1 - acc W z) * g (R z)) ∂P = ∫⁻ z, g z ∂P := by
  rw [metropolis_invariant h (g := fun z => g (R z)) (hg.comp hR.measurable)]
  exact hR.lintegral_comp hg

/-- `thm:jacobian`(iii): the mean acceptance is `2 P(W < 0) + P(W = 0)`. -/
theorem mean_acceptance [IsProbabilityMeasure P] (h : FlipSymmetric P F W) :
    ∫⁻ z, acc W z ∂P = 2 * P {z | W z < 0} + P {z | W z = 0} := by
  have m1 : MeasurableSet {z | W z < 0} := h.measW measurableSet_Iio
  have m2 : MeasurableSet {z | W z = 0} := h.measW (measurableSet_singleton 0)
  have hneg : P {z | W z < 0} =
      ∫⁻ z, (if 0 < W z then ENNReal.ofReal (exp (-W z)) else 0) ∂P := by
    have := crooks h (f := Set.indicator (Set.Iio 0) 1) (measurable_one.indicator measurableSet_Iio)
    rw [← lintegral_indicator_one m1]
    refine (lintegral_congr fun z => ?_).trans (this.trans (lintegral_congr fun z => ?_))
    · simp [Set.indicator]
    · by_cases hz : 0 < W z <;> simp [Set.indicator, hz]
  have split : ∀ z, acc W z = (Set.indicator {z | W z < 0} 1 z + Set.indicator {z | W z = 0} 1 z)
      + (if 0 < W z then ENNReal.ofReal (exp (-W z)) else 0) := by
    intro z
    rcases lt_trichotomy (W z) 0 with hz | hz | hz
    · have : (1:ℝ≥0∞) ≤ ENNReal.ofReal (exp (-W z)) := by
        rw [ENNReal.one_le_ofReal]; exact one_le_exp (by linarith)
      simp [acc, Set.indicator, hz, hz.ne, not_lt.mpr hz.le, this]
    · simp [acc, Set.indicator, hz]
    · have : ENNReal.ofReal (exp (-W z)) ≤ 1 := by
        rw [ENNReal.ofReal_le_one]; exact exp_le_one_iff.mpr (by linarith)
      simp [acc, Set.indicator, hz, hz.ne', not_lt.mpr hz.le, this]
  have i1 : Measurable fun z => Set.indicator {z | W z < 0} (1 : Ω → ℝ≥0∞) z :=
    measurable_one.indicator m1
  have i12 : Measurable fun z => Set.indicator {z | W z < 0} (1 : Ω → ℝ≥0∞) z +
      Set.indicator {z | W z = 0} (1 : Ω → ℝ≥0∞) z := i1.add (measurable_one.indicator m2)
  simp_rw [split]
  rw [lintegral_add_left i12, lintegral_add_left i1, lintegral_indicator_one m1,
    lintegral_indicator_one m2, ← hneg]
  ring

end RTS
