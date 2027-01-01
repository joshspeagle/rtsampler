import RTS.Adjusted.GeneralAcceptance.AcceptanceWarmStart
import RTS.Adjusted.GeneralAcceptance.AcceptanceFromPotential

/-!
# Refreshes and warm starts with either bound of `thm:acceptance`
(paper: `cor:acceptance-warm`)

There are two bounds for the rejection rate. The first one is `AccTeleMain.rate M N K h D = (5 M^{3/2} + N)/4 · K h³/(D - 1)` for steps with `M h² ≤ √D/80`. The
second one is `units M N ϑ ℓ D = D/(4 (D - 1)) · (5 + N M^{-3/2}) ϑ ℓ²` for the step `h = ℓ M^{-1/2} D^{1/4}` with `ℓ ≤ 1/9` and at most `ϑ D^{1/4}/ℓ` steps.
`AccTeleMain.path` and `AccTeleMain.chain` contain the corollary with the first bound. The second bound is not smaller, so the corollary holds with it as well.

* `rate_le`: under the conditions of the second bound those of the first one hold, and the first bound is at most the second one.
* `path`, `chain`: the two parts of the corollary with the second bound.
* `corollary`: both parts for a potential `L` as in the paper, with either of the two bounds as `ε`.
* `gauss`: the standard normal target, where the second bound is `5 D/(4 (D - 1)) · ϑ ℓ²`. So the hypotheses can hold.
-/

open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.RvAWarm

open Sampler GelScore AccDefs AccTelePath TestedPath Refreshes AccTele AccTeleWarm AccTeleFree AccTeleChain AccTeleMain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {U : E → ℝ} {s : E → E} {M N : ℝ}

/-- The bound of `AccMain.length_all` for the step in the units of the target. -/
noncomputable def units (M N ϑ ℓ : ℝ) (D : ℕ) : ℝ := 1 / 4 * (D / (D - 1)) * (5 + N * M ^ (-(3 / 2) : ℝ)) * ϑ * ℓ ^ 2

/-- **The second bound is not smaller than the first one**, and its conditions imply those of the first one. -/
theorem rate_le (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {ℓ ϑ h : ℝ} (l0 : 0 < ℓ) (l1 : ℓ ≤ 1 / 9)
    (hh : h = ℓ * M ^ (-(1 / 2) : ℝ) * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ)) {K : ℕ} (hK : (K : ℝ) ≤ ϑ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ) :
    0 ≤ h ∧ M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E) ∧ rate M N K h (Module.finrank ℝ E) ≤ units M N ϑ ℓ (Module.finrank ℝ E) := by
  have D0 := AccMain.dim_pos hD
  have D1 : (0 : ℝ) < Module.finrank ℝ E - 1 := sub_pos.mpr (by exact_mod_cast hD)
  have M0 := T.M0
  refine ⟨by rw [hh]; positivity, ?_, ?_⟩
  · rw [AccMainRun.step_sq M0 D0 hh]; gcongr; nlinarith
  · have g := AccMainRun.length_of (a := 5) (b := 1) M0 T.N0 (by norm_num) (by norm_num) D0 hh (AccMainRun.number_of M0 D0 l0 hh hK)
    calc rate M N K h (Module.finrank ℝ E) =
        1 / 4 * (Module.finrank ℝ E / (Module.finrank ℝ E - 1)) * ((5 * M ^ (3 / 2 : ℝ) + 1 * N) * K * h ^ 3 / Module.finrank ℝ E) := by
          rw [rate]; field_simp
      _ ≤ 1 / 4 * (Module.finrank ℝ E / (Module.finrank ℝ E - 1)) * ((5 + 1 * (N * M ^ (-(3 / 2) : ℝ))) * ϑ * ℓ ^ 2) := by gcongr
      _ = _ := by rw [units]; ring

/-- **Refreshes inside a trajectory, second bound.** From the stationary law a trajectory with refreshes anywhere between its steps is rejected with a
probability of at most `units M N ϑ ℓ D`. -/
theorem path (T : Smo U s M N) (hD : 2 ≤ Module.finrank ℝ E) {ℓ ϑ h : ℝ} (l0 : 0 < ℓ) (l1 : ℓ ≤ 1 / 9)
    (hh : h = ℓ * M ^ (-(1 / 2) : ℝ) * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ)) {w : List (Option (Kernel (Dir E) (Dir E)))}
    (hw : ∀ O, some O ∈ w → IsMarkovKernel O ∧ IsRefresh O) (hK : (w.countP Option.isNone : ℝ) ≤ ϑ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ) :
    rej (stat U) (w.map (part U s h)) ≤ ENNReal.ofReal (units M N ϑ ℓ (Module.finrank ℝ E)) := by
  obtain ⟨h0, small, le⟩ := rate_le T hD l0 l1 hh hK
  exact (AccTeleMain.path T hD h0 small hw).trans (ENNReal.ofReal_le_ofReal le)

/-- **Warm starts, second bound.** The statements of `AccTeleFree.Warm` hold with `ε = units M N ϑ ℓ D`. -/
theorem chain {Q : Kernel (Phase E) (Phase E)} [IsMarkovKernel Q] {β : ℝ≥0∞} {μ₀ : Measure (Phase E)} [IsProbabilityMeasure μ₀] (T : Smo U s M N)
    (hD : 2 ≤ Module.finrank ℝ E) {ℓ ϑ h : ℝ} (l0 : 0 < ℓ) (l1 : ℓ ≤ 1 / 9)
    (hh : h = ℓ * M ^ (-(1 / 2) : ℝ) * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ)) {w : List (Option (Kernel (Dir E) (Dir E)))}
    (hw : ∀ O, some O ∈ w → IsMarkovKernel O ∧ IsRefresh O) (hK : (w.countP Option.isNone : ℝ) ≤ ϑ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ)
    (hp : w.reverse = w) (hQ : Q.Invariant (stat U)) (h₀ : μ₀ ≤ β • stat U) (n : ℕ) :
    Warm (stat U) μ₀ Q (w.map (part U s h)) (paired T.toTar h 1).flipρ.measurable β (ENNReal.ofReal (units M N ϑ ℓ (Module.finrank ℝ E))) n := by
  obtain ⟨h0, small, le⟩ := rate_le T hD l0 l1 hh hK
  exact (AccTeleMain.chain T hD h0 small hw hp hQ h₀ n).mono (ENNReal.ofReal_le_ofReal le)

/-- **The corollary as in the paper.** The potential `L` satisfies the assumptions of `thm:acceptance`, the word `w` lists the steps and the refreshes of a
trajectory, and `ε` is the first or the second bound, under the conditions of the same bound. -/
theorem corollary {L : E → ℝ} (hD : 2 ≤ Module.finrank ℝ E) (C3 : ContDiff ℝ 3 L) (int : Integrable fun x => exp (-L x)) (M0 : 0 < M) (N0 : 0 ≤ N)
    (hM : ∀ x, ‖fderiv ℝ (gradient L) x‖ ≤ M) (hN : ∀ x y, √(fro (fderiv ℝ (gradient L) x - fderiv ℝ (gradient L) y)) ≤ N * ‖x - y‖)
    {w : List (Option (Kernel (Dir E) (Dir E)))} (hw : ∀ O, some O ∈ w → IsMarkovKernel O ∧ IsRefresh O) {h ε : ℝ}
    (hε : (0 ≤ h ∧ M * h ^ 2 ≤ 1 / 80 * √(Module.finrank ℝ E) ∧ ε = rate M N (w.countP Option.isNone) h (Module.finrank ℝ E)) ∨
      ∃ ℓ ϑ : ℝ, 0 < ℓ ∧ ℓ ≤ 1 / 9 ∧ h = ℓ * M ^ (-(1 / 2) : ℝ) * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) ∧
        (w.countP Option.isNone : ℝ) ≤ ϑ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ ∧ ε = units M N ϑ ℓ (Module.finrank ℝ E)) :
    rej (stat L) (w.map (part L (fun x => -gradient L x) h)) ≤ ENNReal.ofReal ε ∧
      ∀ (Q : Kernel (Phase E) (Phase E)) [IsMarkovKernel Q] (β : ℝ≥0∞) (μ₀ : Measure (Phase E)) [IsProbabilityMeasure μ₀], w.reverse = w →
        Q.Invariant (stat L) → μ₀ ≤ β • stat L → ∀ n : ℕ, Warm (stat L) μ₀ Q (w.map (part L (fun x => -gradient L x) h))
          (paired (AccMainClass.of_potential C3 int M0 N0 hM hN).toTar h 1).flipρ.measurable β (ENNReal.ofReal ε) n := by
  have T := AccMainClass.of_potential C3 int M0 N0 hM hN
  rcases hε with ⟨h0, small, rfl⟩ | ⟨ℓ, ϑ, l0, l1, hh, hK, rfl⟩
  · exact ⟨AccTeleMain.path T hD h0 small hw, fun Q _ β μ₀ _ hp hQ h₀ n => AccTeleMain.chain T hD h0 small hw hp hQ h₀ n⟩
  · exact ⟨path T hD l0 l1 hh hw hK, fun Q _ β μ₀ _ hp hQ h₀ n => chain T hD l0 l1 hh hw hK hp hQ h₀ n⟩

/-- **Example.** The standard normal target with `M = 1` and `N = 0`, the step `h = ℓ D^{1/4}`, and `K ≤ ϑ D^{1/4}/ℓ` rounds of partial refresh, step, partial
refresh in every trajectory, with a new direction before every trajectory. The start is the stationary law restricted to a set `A` of positive probability. Every
trajectory is rejected with a probability of at most `5 D/(4 (D - 1)) · ϑ ℓ²` divided by the probability of `A`. -/
theorem gauss [Nontrivial E] (hD : 2 ≤ Module.finrank ℝ E) {ℓ ϑ : ℝ} (l0 : 0 < ℓ) (l1 : ℓ ≤ 1 / 9) {K : ℕ}
    (hK : (K : ℝ) ≤ ϑ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ) / ℓ) {ν : ℝ} (hν : ν ≠ 0) {A : Set (Phase E)}
    (hA : stat (fun x : E => ‖x‖ ^ 2 / 2) A ≠ 0) (n : ℕ) :
    Warm (stat fun x : E => ‖x‖ ^ 2 / 2) (ProbabilityTheory.cond (stat fun x : E => ‖x‖ ^ 2 / 2) A) (lift (Kernel.const (Dir E) (unif E)))
      ((AccTeleEx.rounds (partialO E ν) K).map (part (fun x : E => ‖x‖ ^ 2 / 2) (fun x => -x) (ℓ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ))))
      (paired (AccPointEx.gauss (E := E)).toTar (ℓ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ)) 1).flipρ.measurable
      (stat (fun x : E => ‖x‖ ^ 2 / 2) A)⁻¹ (ENNReal.ofReal (5 / 4 * (Module.finrank ℝ E / (Module.finrank ℝ E - 1)) * ϑ * ℓ ^ 2)) n := by
  obtain ⟨h0, small, le⟩ := rate_le (AccPointEx.gauss (E := E)) hD l0 l1 (h := ℓ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ)) (by rw [one_rpow, mul_one]) hK
  refine (AccTeleMain.gauss hD h0 (by rwa [one_mul] at small) K hν hA n).mono (ENNReal.ofReal_le_ofReal ?_)
  calc 5 / 4 * K * (ℓ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ)) ^ 3 / (Module.finrank ℝ E - 1)
      = rate 1 0 K (ℓ * (Module.finrank ℝ E : ℝ) ^ (1 / 4 : ℝ)) (Module.finrank ℝ E) := by rw [rate, one_rpow]; ring
    _ ≤ _ := le
    _ = _ := by rw [units]; ring

end RTS.RvAWarm
