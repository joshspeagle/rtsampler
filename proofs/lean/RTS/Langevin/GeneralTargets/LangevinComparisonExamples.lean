import RTS.Langevin.GeneralTargets.LangevinEachCoordinate
/-!
# The comparison with the Langevin equation on examples (paper: `thm:langevin-general`)

* `equi_langevin`: for every target with a Lipschitz score there are a Brownian motion and solutions of the Langevin equation such that the bound
  of `GelLang.langevin` holds in equilibrium for all steps and all times. So the hypotheses of that theorem can hold.
* `gauss_langevin`: the standard normal law.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.GelLangEx
open Sampler GelScore GelRay GelRef GelRun GelMain GelCoord GelOde GelBm GelLang GelEx GelMany RateExample
open CostSequential (draws)
open GrowRuns (run)

section general
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {s : E → E} {U : E → ℝ} {M γ h : ℝ}

local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- **The bound in equilibrium.** For every target with a Lipschitz score there are a Brownian motion `W` and solutions `y` of the Langevin
equation from all starts such that the ray tracer, which starts with the law `π ⊗ Unif` and uses the scaled increments of `W`, differs from the
solution by at most `C (1/D + h²)` in the mean square per coordinate, for all `0 < h ≤ 1` and all `n h ≤ T`. -/
theorem equi_langevin (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (W : Ω → ℝ → E) (y : Phase E × E → Ω → ℝ → E × E), IsProbabilityMeasure P ∧ BM W P ∧
      (∀ q ω, Sol s γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) ∧
        (∀ t, Measurable fun p : (Phase E × E) × Ω => y p.1 p.2 t) ∧ ∀ (h : ℝ) (n : ℕ) (T₀ : ℝ), 0 < h → h ≤ 1 → n * h ≤ T₀ →
          ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (ray s h √(2 * γ / h)) q.1 (nz h (W ω)) n) (y q ω (n * h))) ∂P
            ∂((law U).prod (unif E)).prod (stdGaussian E) ≤ ENNReal.ofReal (cL M γ T₀ * (1 / dd + h ^ 2)) := by
  haveI := T.prob
  obtain ⟨Ω, i, P, W, y, hP, H, hy, my⟩ := exists_langevin T γ
  refine ⟨Ω, i, P, W, y, hP, H, hy, my, fun h n T₀ h0 h1 hn => ?_⟩
  have r := langevin T hD g0 H h0 h1 hn (κ := 1) (μ := (law U).prod (unif E)) (by rw [one_smul]) hy
  rwa [one_mul] at r

/-- **The standard normal target.** The constant contains the friction and the length of time only. -/
theorem gauss_langevin (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (W : Ω → ℝ → E) (y : Phase E × E → Ω → ℝ → E × E), IsProbabilityMeasure P ∧ BM W P ∧
      (∀ q ω, Sol (fun x => -x) γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) ∧
        (∀ t, Measurable fun p : (Phase E × E) × Ω => y p.1 p.2 t) ∧ ∀ (h : ℝ) (n : ℕ) (T₀ : ℝ), 0 < h → h ≤ 1 → n * h ≤ T₀ →
          ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (ray (fun x => -x) h √(2 * γ / h)) q.1 (nz h (W ω)) n) (y q ω (n * h))) ∂P
            ∂((stdGaussian E).prod (unif E)).prod (stdGaussian E) ≤ ENNReal.ofReal (cL 1 γ T₀ * (1 / dd + h ^ 2)) := by
  have r := equi_langevin (gauss_tar (E := E)) hD g0
  rwa [gauss_law] at r

end general

end RTS.GelLangEx
