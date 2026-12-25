import RTS.Adjusted.GeneralAcceptance.AcceptanceTargetFamilies
import RTS.Adjusted.GeneralAcceptance.RejectionAtMidpoint

/-!
# The estimate at a midpoint for the standard normal law (paper: `thm:acceptance`)

An instance of `AccPoint.total_sharp` that shows that its hypotheses hold where the sampler is. For the standard normal law `U x = |x|² / 2` the
constants are `M = 1` and `N = 0`. At a midpoint `y` with the typical distance `|y| = √d` from the center, `d = D - 1`, both hypotheses hold for every
arc `r` with `10 r² ≤ √d`. So the arc of a step can be of order `d^{1/4}`.

* `gauss`: the standard normal law is in the class `Smo` with `M = 1` and `N = 0`.
* `typical`: the two hypotheses and the estimate at a typical midpoint.
* `exists_typical`: such midpoints and arcs exist in every dimension `D ≥ 2`, with `r = d^{1/4} / √10`.
-/

open MeasureTheory Real
open scoped RealInnerProductSpace

namespace RTS.AccPointEx

open Sampler AccDefs AccPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The standard normal law** belongs to the class of targets with `M = 1` and `N = 0`. -/
theorem gauss : Smo (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) 1 0 := by
  have h := AccExClass.normal (P := ContinuousLinearMap.id ℝ E) (fun x y => rfl) (m := 1) (M := 1) one_pos (fun x => by simp) one_pos
    ContinuousLinearMap.norm_id_le
  simpa using h

/-- **The estimate at a typical midpoint of the standard normal law.** The hypotheses of `AccPoint.total_sharp` hold for `|y|² = d` and
`10 r² ≤ √d`, and the density on the sphere of directions is symmetric up to a relative error of at most `(15/2) r³ / d`. -/
theorem typical (hD : 2 ≤ Module.finrank ℝ E) {y : E} (hy : ‖y‖ ^ 2 = cod E) {r : ℝ} (r0 : 0 ≤ r) (hr : 10 * r ^ 2 ≤ √(cod E)) :
    dl (fun x : E => -x) r y ≤ 1 / 2 ∧ (5 * gz 1 (fun x : E => -x) r y) ^ 2 ≤ cod E ∧
      ∫ w, |exp (-av (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) r y w) - exp (-av (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) r y (-w))| ∂unif E ≤
        15 / 2 * r ^ 3 / cod E * ∫ w, exp (-av (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) r y w) ∂unif E := by
  have c0 := cod_pos hD
  have c1 : (1 : ℝ) ≤ cod E := by unfold cod; exact_mod_cast (by omega : 1 ≤ Module.finrank ℝ E - 1)
  obtain ⟨q, hq⟩ : ∃ q, q = √(cod E) := ⟨_, rfl⟩
  have q2 : (cod E : ℝ) = q ^ 2 := by rw [hq, sq_sqrt c0.le]
  have q1 : 1 ≤ q := by rw [hq]; exact one_le_sqrt.mpr c1
  have q0 : 0 < q := by linarith
  have ny : ‖y‖ = q := by rw [hq, ← hy, sqrt_sq (norm_nonneg _)]
  rw [← hq] at hr
  have h1 : dl (fun x : E => -x) r y ≤ 1 / 2 := by
    rw [dl, norm_neg, ny, q2, div_le_iff₀ (by positivity)]
    have : r ≤ 1 / 2 * q := by
      refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      nlinarith
    nlinarith
  have h2 : (5 * gz 1 (fun x : E => -x) r y) ^ 2 ≤ cod E := by
    have e : gz 1 (fun x : E => -x) r y = 2 * r ^ 2 := by rw [gz, norm_neg, hy, div_self c0.ne']; ring
    rw [e, q2]
    exact pow_le_pow_left₀ (by positivity) (by linarith) 2
  refine ⟨h1, h2, (total_sharp gauss hD r0 h1 h2).trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun w => (exp_pos _).le))⟩
  rw [norm_neg, ny, ← hq, div_self q0.ne']
  have k : 0 ≤ r ^ 3 / cod E := by positivity
  calc _ = 89 / 12 * (r ^ 3 / cod E) := by ring
    _ ≤ 15 / 2 * (r ^ 3 / cod E) := by linarith
    _ = _ := by ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Typical midpoints and arcs of order `d^{1/4}` exist in every dimension `D ≥ 2`. -/
theorem exists_typical (hD : 2 ≤ Module.finrank ℝ E) : ∃ (y : E) (r : ℝ), ‖y‖ ^ 2 = cod E ∧ 0 < r ∧ 10 * r ^ 2 = √(cod E) := by
  have := nontriv hD
  have c0 := cod_pos hD
  obtain ⟨y, hy⟩ := exists_norm_eq E (sqrt_nonneg (cod E : ℝ))
  have s0 := sqrt_pos.mpr c0
  refine ⟨y, √(√(cod E) / 10), by rw [hy, sq_sqrt c0.le], by positivity, ?_⟩
  rw [sq_sqrt (by positivity)]; ring

end RTS.AccPointEx
