import RTS.Paper.Thermostat.WarmUpRisk
import RTS.LargeData.WarmUp.SafeStepExample

/-!
# The automatic step in an example (for `thm:automatic`)

`two_directions_step` computes the step `h₊` of Theorem 7 for two opposite errors, and a bound for the probability `p₊`. So the assumptions
of Theorem 7 and of `thm:s-automatic` can hold.
-/

open MeasureTheory ProbabilityTheory Finset Real
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

/-- **An example with explicit numbers.** In the setting of `two_directions_setting`, where the batches push along the first of two
coordinates by `1` or `-1`, the step `h₊` is `√(32/15)`, and `p₊` is at most `exp (-R / 19)`. -/
theorem two_directions_step :
    IsGreatest {h | 0 < h ∧ Safe (Fin 2) (uniformOn (Set.univ : Set Bool))
      (fun b => (if b then 1 else -1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 0.7 h} √(32 / 15) ∧
    ∀ R : ℕ, warmUpFailure (Fin 2) (uniformOn (Set.univ : Set Bool))
      (fun b => (if b then 1 else -1 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))) 0.7 R √(32 / 15) ≤ exp (-(R / 19)) := by
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set Bool)) := isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have e1 : ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp
  have w : (fun i => (uniformOn (Set.univ : Set Bool)).real {i}) = SafeStep.fair := funext SafeStep.coin_law
  have s0 : 0 < √(32 / 15 : ℝ) := by positivity
  obtain ⟨ζ, hζ⟩ : ∃ ζ : Bool → EuclideanSpace ℝ (Fin 2), ζ = SafeStep.pm (EuclideanSpace.single 0 1) := ⟨_, rfl⟩
  change IsGreatest {h | 0 < h ∧ Safe (Fin 2) (uniformOn (Set.univ : Set Bool)) (SafeStep.pm (EuclideanSpace.single 0 1)) 0.7 h} _ ∧
    ∀ R : ℕ, warmUpFailure (Fin 2) (uniformOn (Set.univ : Set Bool)) (SafeStep.pm (EuclideanSpace.single 0 1)) 0.7 R _ ≤ _
  rw [← hζ]
  have mζ : Measurable ζ := measurable_of_finite ζ
  have both : ∀ b, meanEigenvalue (J := Fin 2) 1 ζ b = HalvesRule.both ζ b := meanEigenvalue_one (by simp)
  have mean : ∀ h, ∫ b, meanEigenvalue h ζ b ∂batchLaw (Fin 2) (uniformOn Set.univ) = h ^ 2 * (1 / 4) := fun h => by
    rw [meanEigenvalue_mean, integral_batch, w]; simp only [both]; rw [hζ, SafeStep.pm_both e1]
  -- no eigenvalue exceeds the cap
  have cap : ∀ h, h ^ 2 ≤ 32 / 15 → ∀ x, cutForm (Fin 2) (uniformOn Set.univ) ζ h x = h ^ 2 * heatForm (Fin 2) (uniformOn Set.univ) ζ x :=
      fun h hh x => by
    rw [cutForm, ← heatForm_scale]
    refine integral_congr_ae (.of_forall fun β => ?_)
    beta_reduce
    have t : halfEigenvalue ζ β ≤ 1 / 2 := by rw [halfEigenvalue_eq (by simp), hζ]; exact SafeStep.pm_top e1 β
    have a := SafeStep.removed_le (halfCov_sym 1 fun j => ζ (β j)) h x
    have b := SafeStep.removed_nonneg (halfCov_sym 1 fun j => ζ (β j)) h x
    have q : WarmRule.ex h (CutSharp.lmax (halfCov 1 fun j => ζ (β j))) = 0 := max_eq_right (by
      change CutSharp.lmax (halfCov 1 fun j => ζ (β j)) ≤ 1 / 2 at t
      linarith [mul_le_mul_of_nonneg_left t (sq_nonneg h)])
    rw [q, zero_mul] at a
    rw [halfCov_scale h, cut_eq]
    exact (sub_eq_zero.mp (le_antisymm a b)).symm
  have k : ∀ h, 0 < h → (Safe (Fin 2) (uniformOn (Set.univ : Set Bool)) ζ 0.7 h ↔ h ≤ √(32 / 15)) := fun h h0 => by
    rw [safe_forms mζ .of_discrete, SafeForms, ← meanEigenvalue_mean, mean, Real.le_sqrt' h0]
    refine ⟨fun S => by linarith [S.1], fun hh => ⟨by linarith, fun x => ?_⟩⟩
    have c0 := cutForm_nonneg (J := Fin 2) (p := uniformOn Set.univ) (ζ := ζ) h x
    have t0 := SafeStep.tanh_pos (by positivity : 0 < 0.7 * h / 2)
    rw [← cap h hh]
    nlinarith [mul_nonneg t0.le (sq_nonneg ‖x‖)]
  refine ⟨⟨⟨s0, (k _ s0).mpr le_rfl⟩, fun h hh => (k h hh.1).mp hh.2⟩, fun R => ?_⟩
  have sq : √(32 / 15 : ℝ) ^ 2 = 32 / 15 := sq_sqrt (by norm_num)
  have spread := SafeStep.pm_spread e1
  rw [WarmRule.Spread, ← hζ] at spread
  refine (failure_of_heat mζ (χ := 3 / 2) (by rw [mean, sq]; norm_num) (by norm_num) ⟨.of_discrete, ?_⟩ R).trans (le_of_eq (by norm_num))
  simp only [meanEigenvalue_scale √(32 / 15), mul_pow, both]
  rw [integral_const_mul, integral_const_mul, integral_batch, integral_batch, w, mul_pow]
  nlinarith [spread, sq_nonneg (√(32 / 15 : ℝ) ^ 2)]

end RTS.Paper.Thermostat
