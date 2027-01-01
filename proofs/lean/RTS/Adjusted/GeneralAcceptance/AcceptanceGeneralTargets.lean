import RTS.Adjusted.GeneralAcceptance.OneStepRejection
import RTS.Adjusted.GeneralAcceptance.TrajectoryRejection
import RTS.Adjusted.GeneralAcceptance.WarmStartRayTracer

/-!
# The acceptance rate of the exact sampler on general targets (paper: `thm:acceptance`, `cor:acceptance-warm`)

The target has the potential `U`, a score with the Lipschitz constant `M`, and a Hessian with the Lipschitz constant `N` in the Frobenius norm (`AccDefs.Smo`).
The coordinates need not be independent, and `U` need not be convex. A trajectory consists of `K` DKD steps of arc `h` with the exact kick, starts from the
stationary law, and has one Metropolis test at its end. `pacc U s h K` is its acceptance rate.

* `all`: the trajectories of `0, 1, …, K` steps from one start, with one uniform number for the test. At least one of them is rejected with a probability of at most
  `(5 M^{3/2} + N)/4 · K h³/(D - 1)` for `M h² ≤ √D/80`, in every dimension `D ≥ 2`.
* `main`: so `1 - pacc ≤ (5 M^{3/2} + N)/2 · K h³/D` for `M h² ≤ √D/80`, in every dimension `D ≥ 2`.
* `length`: with the step `h = ℓ M^{-1/2} D^{1/4}`, `ℓ ≤ 1/9`, and at most `ϑ D^{1/4}/ℓ` steps, `1 - pacc ≤ (5 + N M^{-3/2})/2 · ϑ ℓ²`, and `length_all`
  is the bound for all prefixes, with `D/(4 (D - 1))` in place of `1/2`.
* `cost`: a trajectory of length `ϑ (D/M)^{1/2}` in `K ≥ 9 ϑ D^{1/4}` steps has `1 - pacc ≤ (5 + N M^{-3/2})/2 · ϑ³ √D / K²`.
* `warm`: the chain with these trajectories from a start with a bounded density.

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

/-- **All prefixes with the step in the units of the target.** The step and the number of steps are those of `length`. -/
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

/-- **The number of steps.** For a trajectory of length `ϑ (D/M)^{1/2}` in `K ≥ 9 ϑ D^{1/4}` steps the rejection rate is of the order `√D / K²`. -/
theorem cost (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {ϑ h : ℝ} (t0 : 0 ≤ ϑ) {K : ℕ} (K1 : 1 ≤ K)
    (hK : 9 * ϑ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) ≤ K) (hh : h = ϑ * √(Module.finrank ℝ E / M) / K) :
    1 - pacc U s h K ≤ (5 + N * M ^ (-(3 / 2) : ℝ)) / 2 * ϑ ^ 3 * √(Module.finrank ℝ E) / K ^ 2 := by
  have D0 := dim_pos hD
  have M0 := T.M0
  have k0 : (0 : ℝ) < K := by exact_mod_cast K1
  have h0 : 0 ≤ h := by rw [hh]; positivity
  obtain ⟨c1, c2⟩ := cost_of (a := 5 / 2) (b := 1 / 2) (N := N) M0 D0 K1 hh
  have q : ((Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = √(Module.finrank ℝ E) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul D0.le]; norm_num
  have small : M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E) := by
    rw [c1, div_le_iff₀ (by positivity)]
    have k2 := pow_le_pow_left₀ (by positivity) hK 2
    rw [mul_pow, q] at k2
    have w := sq_sqrt D0.le
    have w0 := sqrt_nonneg (Module.finrank ℝ E : ℝ)
    calc ϑ ^ 2 * (Module.finrank ℝ E : ℝ) = 1 / 81 * √(Module.finrank ℝ E) * ((9 * ϑ) ^ 2 * √(Module.finrank ℝ E)) := by nth_rewrite 1 [← w]; ring
      _ ≤ 1 / 81 * √(Module.finrank ℝ E) * K ^ 2 := by gcongr
      _ ≤ _ := by gcongr; norm_num
  refine (main T hD h0 small K).trans (le_of_eq ?_)
  calc _ = (5 / 2 * M ^ (3 / 2 : ℝ) + 1 / 2 * N) * K * h ^ 3 / Module.finrank ℝ E := by ring
    _ = _ := c2
    _ = _ := by ring

/-- **Warm starts.** The chain moves by a kernel `Q` that preserves the stationary law, such as a refresh of the direction, and then by the tested
trajectory. It starts from a law with a density of at most `β`. The structure `AccTeleFree.Warm` lists the conclusions for `n` iterations with the bound `ε` of
`all`: the law keeps a density of at most `β`, the next trajectory is rejected with a mean probability of at most `β ε`, and the mean number of rejections, the
probability of any rejection and the distance to the chain without the test are at most `n β ε`. -/
theorem warm {Q : Kernel (Phase E) (Phase E)} [IsMarkovKernel Q] {β : ℝ≥0∞} {μ₀ : Measure (Phase E)} [IsProbabilityMeasure μ₀] (T : Smo U s M N)
    (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 ≤ h) (small : M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E)) (K : ℕ) (hQ : Q.Invariant (stat U))
    (h₀ : μ₀ ≤ β • stat U) (n : ℕ) :
    haveI := AccTele.prob T.toTar hD
    AccTeleFree.Warm (stat U) μ₀ Q [AccTele.seg U s h K] (AccTele.paired T.toTar h K).flipρ.measurable β
      (ENNReal.ofReal ((5 * M ^ (3 / 2 : ℝ) + N) / 4 * K * h ^ 3 / (Module.finrank ℝ E - 1))) n := by
  haveI := AccTele.prob T.toTar hD
  exact (AccTeleChain.warm T.toTar hD h K hQ h₀ n).2.mono (ENNReal.ofReal_le_ofReal ((AccTele.reject_le T.toTar hD h K).trans (all T hD h0 small K)))

end RTS.AccMain
