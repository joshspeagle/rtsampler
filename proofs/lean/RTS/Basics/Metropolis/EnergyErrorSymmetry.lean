import Mathlib

/-!
# Energy-error symmetry and exactness of the adjusted chain
(paper: `thm:jacobian`(iii), `thm:exactness`)

`P` is the equilibrium law, `F = R ∘ Ψ` the flipped trajectory map, `W` the energy error. The
change of variables enters as the field `cov` of `FlipSymmetric`.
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

variable {P : Measure Ω} {F : Ω → Ω} {W : Ω → ℝ}

/-- `thm:jacobian`(iii): `E e^{-W} = 1`. -/
theorem lintegral_exp_neg [IsProbabilityMeasure P] (h : FlipSymmetric P F W) :
    ∫⁻ z, ENNReal.ofReal (exp (-W z)) ∂P = 1 := by
  simpa using h.cov (fun _ => 1) measurable_const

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

end RTS
