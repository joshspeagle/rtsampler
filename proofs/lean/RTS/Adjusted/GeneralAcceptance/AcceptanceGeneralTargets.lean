import RTS.Adjusted.GeneralAcceptance.OneStepRejection
import RTS.Adjusted.GeneralAcceptance.TrajectoryRejection
import RTS.Adjusted.GeneralAcceptance.WarmStartRayTracer

/-!
# The acceptance rate of the exact sampler on general targets (paper: `thm:acceptance`)

The target has the potential `U`, a score with the Lipschitz constant `M`, and a Hessian with the Lipschitz constant `N` in the Frobenius norm (`AccDefs.Smo`).
The coordinates need not be independent, and `U` need not be convex. A trajectory consists of `K` DKD steps of arc `h` with the exact kick, starts from the
stationary law, and has one Metropolis test at its end. `pacc U s h K` is its acceptance rate.

* `all`: the trajectories of `0, 1, …, K` steps from one start, with one uniform number for the test. At least one of them is rejected with a probability of at most
  `(5 M^{3/2} + N)/4 · K h³/(D - 1)` for `M h² ≤ √D/80`, in every dimension `D ≥ 2`.
* `main`: so `1 - pacc ≤ (5 M^{3/2} + N)/2 · K h³/D` for `M h² ≤ √D/80`, in every dimension `D ≥ 2`.
* `length`: with the step `h = ℓ M^{-1/2} D^{1/4}`, `ℓ ≤ 1/9`, and at most `ϑ D^{1/4}/ℓ` steps, `1 - pacc ≤ (5 + N M^{-3/2})/2 · ϑ ℓ²`.
* `length_all`: with the same steps the bound of `all` is at most `D/(4 (D - 1)) · (5 + N M^{-3/2}) · ϑ ℓ²`.

The proof has five steps, which are in these modules.
1. `AccTele`: the rejection rate of `K` steps, and of all its prefixes together, is at most `K` times the one of a single step.
2. `AccMid`: the rejection rate of one step is the asymmetry of the function `w ↦ e^{-a(w)}` on the sphere of directions at the midpoint of the step.
3. `AccSphere`: the divergence theorem, the Poincaré inequality and a reverse Hölder inequality on the sphere.
4. `AccPoint`: the asymmetry at a fixed midpoint. The energy error is an odd function of the direction, and its gradient contains the change of the
   Hessian along the step, whose mean square on the sphere is governed by the Frobenius norm.
5. `AccMainMid`, `AccMainOne`: the sum over the midpoints, with exponential moments of the score.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.AccMain

open Sampler GelScore AccDefs AccMainRun

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {U : E → ℝ} {s : E → E} {M N : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem dim_pos [InnerProductSpace ℝ E] (hD : 2 ≤ Module.finrank ℝ E) : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast (by omega : 0 < Module.finrank ℝ E)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- `1/(D - 1) ≤ 2/D` for `D ≥ 2`. -/
theorem dim_le [InnerProductSpace ℝ E] (hD : 2 ≤ Module.finrank ℝ E) {a : ℝ} (a0 : 0 ≤ a) : a / 4 / (Module.finrank ℝ E - 1) ≤ a / 2 / Module.finrank ℝ E := by
  have d2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **All prefixes of a trajectory on a general target.** The left side is the probability that at least one of the trajectories of `0, 1, …, K` steps is rejected, if
they have the same start with the stationary law and the same uniform number for the test. -/
theorem all (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h) (small : M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E)) (K : ℕ) :
    ∫ z, ⨆ k : Fin (K + 1), (1 - min 1 (exp (-en U s h k z))) ∂stat U ≤ (5 * M ^ (3 / 2 : ℝ) + N) / 4 * K * h ^ 3 / (Module.finrank ℝ E - 1) := by
  have one := AccMainOne.one_step T hD h0 (by linarith)
  refine (AccTele.prefixes T.toTar hD h K).trans ((mul_le_mul_of_nonneg_left one (Nat.cast_nonneg K)).trans (le_of_eq ?_))
  rw [pow_eq T.M0.le]; ring

/-- **The rejection rate of a trajectory on a general target.** -/
theorem main (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h) (small : M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E)) (K : ℕ) :
    1 - pacc U s h K ≤ (5 * M ^ (3 / 2 : ℝ) + N) / 2 * K * h ^ 3 / Module.finrank ℝ E := by
  have M0 := T.M0
  have N0 := T.N0
  refine (AccTele.reject_le T.toTar hD h K).trans ((all T hD h0 small K).trans ?_)
  have := dim_le (E := E) hD (a := (5 * M ^ (3 / 2 : ℝ) + N) * K * h ^ 3) (by positivity)
  calc _ = (5 * M ^ (3 / 2 : ℝ) + N) * K * h ^ 3 / 4 / (Module.finrank ℝ E - 1) := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- **All prefixes with the step in the units of the target.** The step is `h = ℓ M^{-1/2} D^{1/4}`, and there are at most
`ϑ D^{1/4}/ℓ` steps. -/
theorem length_all (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {ℓ ϑ h : ℝ} (l0 : 0 < ℓ) (l1 : ℓ ≤ 1 / 9)
    (hh : h = ℓ * M ^ (-(1 / 2) : ℝ) * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ)) {K : ℕ} (hK : (K : ℝ) ≤ ϑ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ) :
    ∫ z, ⨆ k : Fin (K + 1), (1 - min 1 (exp (-en U s h k z))) ∂stat U ≤
      1 / 4 * (Module.finrank ℝ E / (Module.finrank ℝ E - 1)) * (5 + N * M ^ (-(3 / 2) : ℝ)) * ϑ * ℓ ^ 2 := by
  have D0 := dim_pos hD
  have d2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hD
  have D1 : (0 : ℝ) < Module.finrank ℝ E - 1 := by linarith
  have M0 := T.M0
  have h0 : 0 ≤ h := by rw [hh]; positivity
  have small : M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E) := by
    rw [step_sq M0 D0 hh]; gcongr; nlinarith
  refine (all T hD h0 small K).trans ?_
  have g := length_of (a := 5) (b := 1) M0 T.N0 (by norm_num) (by norm_num) D0 hh (number_of M0 D0 l0 hh hK)
  calc _ = 1 / 4 * (Module.finrank ℝ E / (Module.finrank ℝ E - 1)) * ((5 * M ^ (3 / 2 : ℝ) + 1 * N) * K * h ^ 3 / Module.finrank ℝ E) := by field_simp
    _ ≤ 1 / 4 * (Module.finrank ℝ E / (Module.finrank ℝ E - 1)) * ((5 + 1 * (N * M ^ (-(3 / 2) : ℝ))) * ϑ * ℓ ^ 2) := by gcongr
    _ = _ := by ring

/-- **The step in the units of the target.** The step is `h = ℓ M^{-1/2} D^{1/4}`, so `h/√D = ℓ M^{-1/2} D^{-1/4}`, and the trajectory has at most
`ϑ D^{1/4}/ℓ` steps. The bound for the rejection rate does not contain the dimension. -/
theorem length (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {ℓ ϑ h : ℝ} (l0 : 0 < ℓ) (l1 : ℓ ≤ 1 / 9)
    (hh : h = ℓ * M ^ (-(1 / 2) : ℝ) * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ)) {K : ℕ} (hK : (K : ℝ) ≤ ϑ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ) :
    1 - pacc U s h K ≤ (5 + N * M ^ (-(3 / 2) : ℝ)) / 2 * ϑ * ℓ ^ 2 := by
  have D0 := dim_pos hD
  have M0 := T.M0
  have h0 : 0 ≤ h := by rw [hh]; positivity
  have small : M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E) := by
    rw [step_sq M0 D0 hh]; gcongr; nlinarith
  refine (main T hD h0 small K).trans ?_
  have g := length_of (a := 5 / 2) (b := 1 / 2) M0 T.N0 (by norm_num) (by norm_num) D0 hh (number_of M0 D0 l0 hh hK)
  calc _ = (5 / 2 * M ^ (3 / 2 : ℝ) + 1 / 2 * N) * K * h ^ 3 / Module.finrank ℝ E := by ring
    _ ≤ _ := g
    _ = _ := by ring

end RTS.AccMain
