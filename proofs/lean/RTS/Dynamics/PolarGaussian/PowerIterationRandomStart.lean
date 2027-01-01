import RTS.Basics.Analysis.PowerIteration
import RTS.Dynamics.PolarGaussian.GaussianDirectionMoments

/-!
# A random start of the power iteration (paper: the text after `lem:power`)
-/

open MeasureTheory ProbabilityTheory Real Finset
open scoped RealInnerProductSpace

namespace RTS.PowerStart

open PowerIter

section random

theorem small_ball {s : ℝ} (hs : 0 ≤ s) :
    gaussianReal 0 1 {y | |y| < s} ≤ ENNReal.ofReal (√(2 / π) * s) := by
  have hset : {y : ℝ | |y| < s} = Set.Ioo (-s) s := by ext y; simp [abs_lt]
  rw [hset, gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Set.Ioo (-s) s, gaussianPDF 0 1 x ≤ ∫⁻ _ in Set.Ioo (-s) s, ENNReal.ofReal (√(2 * π))⁻¹ := by
        refine lintegral_mono fun x => ?_
        rw [gaussianPDF, gaussianPDFReal]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [NNReal.coe_one, mul_one]
        exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (by
          have := sq_nonneg (x - 0); linarith [this]))
    _ = _ := by
        rw [setLIntegral_const, volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [sqrt_mul (by norm_num), sqrt_div (by norm_num)]
        have h2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
        have : √π ≠ 0 := by positivity
        have : √2 ≠ 0 := by positivity
        field_simp
        rw [sq, h2]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a uniformly random direction `u = ξ/|ξ|` in dimension `D = n + 1`, the squared component
along a unit vector is below `t` with probability at most `√(t D)`. -/
theorem random_start {n : ℕ} (hn : Module.finrank ℝ E = n + 1) {e : E} (he : ‖e‖ = 1) {t : ℝ}
    (ht : 0 ≤ t) (ht3 : t ≤ 1 / 3) :
    stdGaussian E {ξ | ⟪ξ, e⟫ ^ 2 < t * ‖ξ‖ ^ 2} ≤ ENNReal.ofReal √(t * (n + 1)) := by
  set N := gaussianReal 0 1
  let A : Set (ℝ × ℝ) := {p | p.1 ^ 2 < t * (p.1 ^ 2 + p.2)}
  have mA : MeasurableSet A := measurableSet_lt (by fun_prop) (by fun_prop)
  have hv := ChiMoments.law_pair hn he
  have e1 : stdGaussian E {ξ | ⟪ξ, e⟫ ^ 2 < t * ‖ξ‖ ^ 2} =
      (stdGaussian E).map (fun ξ => (⟪ξ, e⟫, ‖ξ‖ ^ 2 - ⟪ξ, e⟫ ^ 2)) A := by
    rw [Measure.map_apply (by fun_prop) mA]
    congr 1; ext ξ; simp [A]
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => N) 0).map_eq
  let g : ℝ × (Fin n → ℝ) → ℝ × ℝ := fun p => (p.1, ∑ k, p.2 k ^ 2)
  have mg : Measurable g := by fun_prop
  have e2 : (Measure.pi fun _ : Fin (n + 1) => N).map (fun y => (y 0, ∑ k : Fin n, y k.succ ^ 2)) =
      (N.prod (Measure.pi fun _ : Fin n => N)).map g := by
    rw [← mp, Measure.map_map mg (MeasurableEquiv.measurable _)]
    rfl
  rw [e1, hv, e2, Measure.map_apply mg mA, Measure.prod_apply_symm (mg mA)]
  have h1t : 0 < 1 - t := by linarith
  -- the squared length across `e`
  have hX : ∀ k : Fin n, HasLaw (fun y : Fin n → ℝ => y k) N (Measure.pi fun _ => N) := fun k =>
    ⟨(measurable_pi_apply _).aemeasurable, (measurePreserving_eval (fun _ : Fin n => N) k).map_eq⟩
  have hi : iIndepFun (fun (k : Fin n) (y : Fin n → ℝ) => y k) (Measure.pi fun _ => N) :=
    iIndepFun_pi (μ := fun _ : Fin n => N) (X := fun _ x => x) (fun _ => aemeasurable_id)
  obtain ⟨m2, m1, -⟩ := ChiMoments.sum_sq hX hi
  rw [Fintype.card_fin] at m1
  have T0 : ∀ y : Fin n → ℝ, 0 ≤ ∑ k, y k ^ 2 := fun y => Finset.sum_nonneg fun k _ => sq_nonneg _
  have mT : Measurable fun y : Fin n → ℝ => √(∑ k, y k ^ 2) := by fun_prop
  have iT : Integrable (fun y : Fin n → ℝ => √(∑ k, y k ^ 2) ^ 2) (Measure.pi fun _ : Fin n => N) := by
    simp only [sq_sqrt (T0 _)]; exact m2.integrable (by norm_num)
  have L2 := (memLp_two_iff_integrable_sq mT.aestronglyMeasurable).mpr iT
  have hT := integral_abs_le_sqrt L2
  simp only [sq_sqrt (T0 _), m1, abs_of_nonneg (sqrt_nonneg _)] at hT
  set c := √(2 / π) * √(t / (1 - t))
  calc ∫⁻ y, N ((fun x => (x, y)) ⁻¹' (g ⁻¹' A)) ∂(Measure.pi fun _ : Fin n => N)
      ≤ ∫⁻ y, ENNReal.ofReal (c * √(∑ k, y k ^ 2)) ∂(Measure.pi fun _ : Fin n => N) := by
        refine lintegral_mono fun y => ?_
        have hs : 0 ≤ t / (1 - t) * ∑ k, y k ^ 2 := by have := T0 y; positivity
        refine (measure_mono fun x hx => ?_).trans ((small_ball (sqrt_nonneg (t / (1 - t) * ∑ k, y k ^ 2))).trans
          (le_of_eq ?_))
        · have hx : x ^ 2 < t * (x ^ 2 + ∑ k, y k ^ 2) := hx
          show |x| < _
          rw [← sqrt_sq_eq_abs]
          refine sqrt_lt_sqrt (sq_nonneg _) ?_
          rw [div_mul_eq_mul_div, lt_div_iff₀ h1t]; linarith
        · rw [sqrt_mul (by positivity), ← mul_assoc]
    _ = ENNReal.ofReal (∫ y, c * √(∑ k, y k ^ 2) ∂(Measure.pi fun _ : Fin n => N)) :=
        (ofReal_integral_eq_lintegral_ofReal ((L2.integrable (by norm_num)).const_mul c)
          (.of_forall fun y => by positivity)).symm
    _ ≤ _ := by
        rw [integral_const_mul]
        refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hT (by positivity)).trans ?_)
        simp only [c]
        rw [← sqrt_mul (by positivity), ← sqrt_mul (by positivity)]
        refine sqrt_le_sqrt ?_
        have hπ := pi_gt_three
        have h2 : 2 / π * (1 / (1 - t)) ≤ 1 := by
          rw [div_mul_div_comm, div_le_one (by positivity)]; nlinarith
        calc 2 / π * (t / (1 - t)) * n = (2 / π * (1 / (1 - t))) * (t * n) := by ring
          _ ≤ 1 * (t * n) := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ ≤ _ := by nlinarith

end random

end RTS.PowerStart
