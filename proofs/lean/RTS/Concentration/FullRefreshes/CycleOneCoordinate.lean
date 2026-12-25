import RTS.Concentration.FullRefreshes.CycleConcentration
import RTS.Concentration.Coordinates.CoordinatesHighDim

/-!
# One coordinate along a refreshed trajectory (paper: `ass:C`(ii) with full refreshes, `ass:F`)

* `entry_lt`: the endpoint of `K ≥ 1` steps of the limit chain depends on the start through a factor of modulus below one.
* `regroup`: the control, the start and the kick noise of a trajectory.
-/

open MeasureTheory Measure Real ProbabilityTheory Matrix
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.CoordRefreshEntry

open Sampler NoisyStep StepMoments StepDrift CoordNoise CoordPath CoordDrift CoordCycleChain LimitLinear CoordStable

theorem sq_entry {m : ℕ} (X : Matrix (Fin 2) (Fin m) ℝ) (i : Fin 2) : (X * Xᵀ) i i = ∑ a, X i a ^ 2 := by
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun a _ => by rw [Matrix.transpose_apply]; ring

/-- The first entry of `M ^ K` is below one in modulus at a fixed point of the limit map. -/
theorem entry_lt {h σ T R : ℝ} (h0 : 0 < h) (hR : 0 < R) (hσ : 0 < σ) (hT : 0 ≤ T) (hF : Fl h σ T (R, 0) = (R, 0)) {n : ℕ}
    (hn : n ≠ 0) :
    ((M h σ T R ^ n) 0 0) ^ 2 < 1 := by
  have st := stationary h0 hR hσ hT hF
  have tl := LinChain.telescope (M h σ T R) (N h σ T R 1) st n n
  have e0 := congrFun (congrFun tl 0) 0
  rw [LinChain.K, min_self, Nat.sub_self, pow_zero, Matrix.sub_apply, Matrix.sum_apply] at e0
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at e0
  have pos : ∀ j ∈ Finset.range n, 0 ≤ ((M h σ T R ^ (n - 1 - j) * N h σ T R 1) *
    (M h σ T R ^ (n - 1 - j) * N h σ T R 1)ᵀ) 0 0 :=
    fun j _ => by rw [sq_entry]; positivity
  have last := Finset.single_le_sum pos (Finset.mem_range.mpr (by omega : n - 1 < n))
  rw [Nat.sub_self, pow_zero, Matrix.one_mul, sq_entry, Fin.sum_univ_two] at last
  have b := bv_pos (σ := σ) h0 hR hσ
  have n0 : 0 < N h σ T R 1 0 0 := by
    have : N h σ T R 1 0 0 = h / 2 * (bv h σ R * σ * 1) := rfl
    rw [this]; positivity
  have e1 : (M h σ T R ^ n * !![R, 0; 0, 1] * (M h σ T R ^ n)ᵀ) 0 0 =
      ((M h σ T R ^ n) 0 0) ^ 2 * R + ((M h σ T R ^ n) 0 1) ^ 2 := by
    generalize M h σ T R ^ n = X
    simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have e2 : (!![R, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = R := rfl
  rw [e1, e2] at e0
  have q0 : 0 < N h σ T R 1 0 0 ^ 2 := by positivity
  have q1 : ((M h σ T R ^ n) 0 0) ^ 2 * R < 1 * R := by nlinarith [sq_nonneg (N h σ T R 1 0 1), sq_nonneg ((M h σ T R ^ n) 0 1)]
  exact lt_of_mul_lt_mul_right q1 hR.le

/-- The position, the control, the direction and the kick noise in the order control, start, kick noise. -/
theorem regroup {S₁ A U V : Type*} [MeasurableSpace S₁] [MeasurableSpace A] [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure S₁)
    (Λ : Measure A) (ρ : Measure U) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure Λ] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] : (μ.prod (Λ.prod (ρ.prod ν))).map (fun p => (p.2.1, ((p.1, p.2.2.1), p.2.2.2))) =
      Λ.prod ((μ.prod ρ).prod ν) := by
  have m : Measurable fun p : S₁ × (A × (U × V)) => (p.2.1, ((p.1, p.2.2.1), p.2.2.2)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_map hf m, lintegral_prod (fun p : S₁ × (A × (U × V)) => f (p.2.1, ((p.1, p.2.2.1), p.2.2.2)))
    (hf.comp m).aemeasurable, lintegral_prod _ hf.aemeasurable]
  have e1 : ∀ x : S₁, ∫⁻ y, f (y.1, ((x, y.2.1), y.2.2)) ∂Λ.prod (ρ.prod ν) = ∫⁻ a, ∫⁻ u, ∫⁻ v, f (a, ((x, u), v)) ∂ν ∂ρ ∂Λ :=
    fun x => by
    have m1 : Measurable fun y : A × (U × V) => f (y.1, ((x, y.2.1), y.2.2)) := hf.comp (by fun_prop)
    rw [lintegral_prod _ m1.aemeasurable]
    refine lintegral_congr fun a => ?_
    have m2 : Measurable fun y : U × V => f (a, ((x, y.1), y.2)) := hf.comp (by fun_prop)
    exact lintegral_prod _ m2.aemeasurable
  have e2 : ∀ a : A, ∫⁻ y, f (a, y) ∂(μ.prod ρ).prod ν = ∫⁻ x, ∫⁻ u, ∫⁻ v, f (a, ((x, u), v)) ∂ν ∂ρ ∂μ := fun a => by
    have m1 : Measurable fun y : (S₁ × U) × V => f (a, y) := hf.comp (by fun_prop)
    rw [lintegral_prod _ m1.aemeasurable]
    exact lintegral_prod _ m1.lintegral_prod_right'.aemeasurable
  simp only [Function.comp_def, e1, e2]
  refine lintegral_lintegral_swap ?_
  have m3 : Measurable fun q : ((S₁ × A) × U) × V => f (q.1.1.2, ((q.1.1.1, q.1.2), q.2)) := hf.comp (by fun_prop)
  exact (m3.lintegral_prod_right'.lintegral_prod_right').aemeasurable

end RTS.CoordRefreshEntry
