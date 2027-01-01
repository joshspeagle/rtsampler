import RTS.Adjusted.OffShell.OffShellCompositions

/-!
# The acceptance rate if `W/h²` is close to a constant (paper: `prop:off-shell`(iii))

* `rate_close`: if `W/h²` is close to `κ ≠ 0` with high probability, the mean of `min 1 (exp (-W))` is close to `min 1 (exp (-h² κ))`.
* `reject_of`, `accept_of`: a rate close to `min 1 (exp (-h² κ))` is small for large `h` if `κ > 0`, and close to one if `κ < 0`.
-/

open MeasureTheory Measure Real Set Filter Topology ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.ShelJoint

open Sampler FlowSteps MixtWord MixtLimit ShelPlane ShelLim ShelFlow ShelSign ShelRand ShelList
open GaussianStart (L0)

variable {J : Type*} [Fintype J] {l : J → List Sub}

/-- `min 1 (exp (-s))` for `s = h² κ'` with `κ'` close to `κ ≠ 0`, uniformly in `h`. -/
theorem close {κ κ' ε : ℝ} (hκ : κ ≠ 0) (ε0 : 0 < ε) (hc : |κ' - κ| < |κ| / 2) (hc' : |κ' - κ| < |κ| * ε / 2) (h : ℝ) :
    |min 1 (exp (-(h ^ 2 * κ'))) - min 1 (exp (-(h ^ 2 * κ)))| ≤ ε := by
  have h2 : 0 ≤ h ^ 2 := sq_nonneg h
  rcases lt_or_gt_of_ne hκ with k | k
  · rw [abs_of_neg k] at hc
    have k' : κ' < 0 := by have := (abs_lt.mp hc).2; linarith
    rw [min_eq_left (one_le_exp (by nlinarith)), min_eq_left (one_le_exp (by nlinarith)), sub_self, abs_zero]
    exact ε0.le
  · rw [abs_of_pos k] at hc hc'
    have k' : κ / 2 < κ' := by have := (abs_lt.mp hc).1; linarith
    rw [min_eq_right (exp_le_one_iff.mpr (by nlinarith)), min_eq_right (exp_le_one_iff.mpr (by nlinarith))]
    -- the mean value bound on `[h² κ/2, ∞)`
    have b : ∀ s ∈ Ici (h ^ 2 * (κ / 2)), ‖-exp (-s)‖ ≤ exp (-(h ^ 2 * (κ / 2))) := fun s hs => by
      rw [norm_neg, Real.norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr (neg_le_neg hs)
    have dv : ∀ s ∈ Ici (h ^ 2 * (κ / 2)), HasDerivWithinAt (fun s => exp (-s)) (-exp (-s)) (Ici (h ^ 2 * (κ / 2))) s := fun s _ => by
      have := ((hasDerivAt_id s).neg).exp
      simpa using this.hasDerivWithinAt
    have := (convex_Ici (h ^ 2 * (κ / 2))).norm_image_sub_le_of_norm_hasDerivWithin_le dv b
      (show h ^ 2 * κ ∈ _ from mul_le_mul_of_nonneg_left (by linarith) h2)
      (show h ^ 2 * κ' ∈ _ from mul_le_mul_of_nonneg_left k'.le h2)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg h2] at this
    refine this.trans ?_
    have e1 : h ^ 2 * (κ / 2) * exp (-(h ^ 2 * (κ / 2))) ≤ 1 := by
      have a := add_one_le_exp (h ^ 2 * (κ / 2))
      have c := exp_pos (-(h ^ 2 * (κ / 2)))
      calc _ ≤ exp (h ^ 2 * (κ / 2)) * exp (-(h ^ 2 * (κ / 2))) := by gcongr; linarith
        _ = 1 := by rw [← exp_add]; simp
    have c := exp_pos (-(h ^ 2 * (κ / 2)))
    calc exp (-(h ^ 2 * (κ / 2))) * (h ^ 2 * |κ' - κ|) ≤ exp (-(h ^ 2 * (κ / 2))) * (h ^ 2 * (κ * ε / 2)) := by gcongr
      _ = h ^ 2 * (κ / 2) * exp (-(h ^ 2 * (κ / 2))) * ε := by ring
      _ ≤ 1 * ε := by gcongr
      _ = ε := one_mul _

/-- If `W/h²` is close to `κ ≠ 0` with high probability, the mean of `min 1 (exp (-W))` is close to `min 1 (exp (-h² κ))`. -/
theorem rate_close {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν] {W : Ω → ℝ} (mW : Measurable W) {κ ε ε' h : ℝ}
    (hκ : κ ≠ 0) (ε0 : 0 < ε) (h0 : 0 < h) (h1 : ε' ≤ ε / 2) (h2 : ε' ≤ |κ| / 2) (h3 : ε' ≤ |κ| * (ε / 2) / 2)
    (a : ν {u | ε' ≤ |W u / h ^ 2 - κ|} ≤ ENNReal.ofReal ε') :
    |(∫⁻ u, ENNReal.ofReal (min 1 (exp (-W u))) ∂ν).toReal - min 1 (exp (-(h ^ 2 * κ)))| ≤ ε := by
  obtain ⟨B, hB⟩ : ∃ B : Set Ω, B = {u | ε' ≤ |W u / h ^ 2 - κ|} := ⟨_, rfl⟩
  have mB : MeasurableSet B := by
    rw [hB]; exact measurableSet_le measurable_const ((mW.div_const _).sub_const _).abs
  rw [← hB] at a
  have a' : ν.real B ≤ ε / 2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (a.trans (ENNReal.ofReal_le_ofReal h1))
  have f1 : ∀ s : ℝ, 0 ≤ min 1 (exp (-s)) ∧ min 1 (exp (-s)) ≤ 1 := fun s => ⟨le_min zero_le_one (exp_pos _).le, min_le_left _ _⟩
  have mf : Measurable fun u => min 1 (exp (-W u)) := measurable_const.min mW.neg.exp
  have int : Integrable (fun u => min 1 (exp (-W u))) ν :=
    Integrable.of_bound mf.aestronglyMeasurable 1 (.of_forall fun u => by rw [Real.norm_of_nonneg (f1 _).1]; exact (f1 _).2)
  have iB : Integrable (fun u => B.indicator (1 : Ω → ℝ) u) ν := (integrable_const (1 : ℝ)).indicator mB
  have pt : ∀ u, |min 1 (exp (-W u)) - min 1 (exp (-(h ^ 2 * κ)))| ≤ ε / 2 + B.indicator 1 u := fun u => by
    by_cases hu : u ∈ B
    · rw [indicator_of_mem hu, Pi.one_apply]
      have p1 := f1 (W u)
      have p2 := f1 (h ^ 2 * κ)
      rw [abs_le]; constructor <;> linarith [p1.1, p1.2, p2.1, p2.2]
    · rw [indicator_of_notMem hu, add_zero]
      rw [hB, mem_setOf_eq, not_le] at hu
      have e : W u = h ^ 2 * (W u / h ^ 2) := by field_simp
      rw [e]
      exact close hκ (half_pos ε0) (hu.trans_le h2) (hu.trans_le h3) h
  rw [← integral_eq_lintegral_of_nonneg_ae (.of_forall fun u => (f1 (W u)).1) mf.aestronglyMeasurable]
  calc |∫ u, min 1 (exp (-W u)) ∂ν - min 1 (exp (-(h ^ 2 * κ)))|
      = |∫ u, (min 1 (exp (-W u)) - min 1 (exp (-(h ^ 2 * κ)))) ∂ν| := by
        rw [integral_sub int (integrable_const _)]; simp
    _ ≤ ∫ u, |min 1 (exp (-W u)) - min 1 (exp (-(h ^ 2 * κ)))| ∂ν := abs_integral_le_integral_abs
    _ ≤ ∫ u, (ε / 2 + B.indicator 1 u) ∂ν := integral_mono (int.sub (integrable_const _)).abs ((integrable_const _).add iB) pt
    _ = ε / 2 + ν.real B := by
      rw [integral_add (integrable_const _) iB, integral_indicator_one mB]; simp
    _ ≤ ε := by linarith

/-- A rate close to `min 1 (exp (-h² κ))` with `κ > 0` is small for large `h`. -/
theorem reject_of {κ ε h : ℝ} (hκ : 0 < κ) (ε0 : 0 < ε) (h0 : max 1 (-log (ε / 2) / κ) ≤ h) {p : ℝ≥0∞} (hp : p ≤ 1)
    (a : |p.toReal - min 1 (exp (-(h ^ 2 * κ)))| ≤ ε / 2) : p ≤ ENNReal.ofReal ε := by
  have h1 : 1 ≤ h := (le_max_left _ _).trans h0
  have b : exp (-(h ^ 2 * κ)) ≤ ε / 2 := by
    have c := (le_max_right 1 (-log (ε / 2) / κ)).trans h0
    rw [div_le_iff₀ hκ] at c
    calc exp (-(h ^ 2 * κ)) ≤ exp (log (ε / 2)) := exp_le_exp.mpr (by nlinarith [mul_nonneg hκ.le (by nlinarith : 0 ≤ h ^ 2 - h)])
      _ = ε / 2 := exp_log (by positivity)
  rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp a).2, min_le_right 1 (exp (-(h ^ 2 * κ)))])

/-- A rate close to `min 1 (exp (-h² κ))` with `κ < 0` is close to one. -/
theorem accept_of {κ ε h : ℝ} (hκ : κ < 0) (ε0 : 0 < ε) {p : ℝ≥0∞} (hp : p ≤ 1) (a : |p.toReal - min 1 (exp (-(h ^ 2 * κ)))| ≤ ε) :
    1 - ENNReal.ofReal ε ≤ p := by
  rw [min_eq_left (one_le_exp (by nlinarith [sq_nonneg h]))] at a
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ ε0.le, ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hp)]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp a).1])

end RTS.ShelJoint
