import RTS.Langevin.GeneralTargets.LangevinEachCoordinate
/-!
# The comparison with the Langevin equation on examples (paper: `thm:langevin-general`)

* `equi_langevin`: for every target with a Lipschitz score there are a Brownian motion and solutions of the Langevin equation such that the bound
  of `GelLang.langevin` holds in equilibrium for all steps and all times. So the hypotheses of that theorem can hold.
* `gauss_langevin`, `logistic_langevin`: the standard normal law and the posterior of logistic regression.
* `product_equi_langevin`: product targets, for every single coordinate. `GelEx.logistic_product` is an example that is not Gaussian.
* `batch_langevin`: the noise comes from batches, and the friction is `h σ₁² / (2B)`.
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

/-- **Batches.** The gradient of one datum has a normal error with the standard deviation `σ₁` in every direction, and each step uses the mean
of `B` such gradients. Then the ray tracer follows the Langevin equation with the friction `h σ₁² / (2B)`. -/
theorem batch_langevin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℝ → E} (T : Tar U s M)
    (hD : 2 ≤ Module.finrank ℝ E) (H : BM W P) (h0 : 0 < h) (h1 : h ≤ 1) {σ₁ : ℝ} (σ0 : 0 ≤ σ₁) (B : ℕ) {T₀ : ℝ} {n : ℕ} (hn : n * h ≤ T₀)
    {κ : ℝ≥0∞} {μ : Measure (Phase E)} [SFinite μ] (hμ : μ ≤ κ • (law U).prod (unif E)) {y : Phase E × E → Ω → ℝ → E × E}
    (hy : ∀ q ω, Sol s (h * σ₁ ^ 2 / (2 * B)) √(2 * (h * σ₁ ^ 2 / (2 * B))) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧
      y q ω 0 = GelMain.start q) :
    ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (ray s h (σ₁ / √B)) q.1 (nz h (W ω)) n) (y q ω (n * h))) ∂P ∂μ.prod (stdGaussian E) ≤
      κ * ENNReal.ofReal (cL M (h * σ₁ ^ 2 / (2 * B)) T₀ * (1 / dd + h ^ 2)) := by
  rw [← batch_noise h0 σ0 B]
  exact langevin T hD (by positivity) H h0 h1 hn hμ hy

/-- **The standard normal target.** The constant contains the friction and the length of time only. -/
theorem gauss_langevin (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (W : Ω → ℝ → E) (y : Phase E × E → Ω → ℝ → E × E), IsProbabilityMeasure P ∧ BM W P ∧
      (∀ q ω, Sol (fun x => -x) γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) ∧
        (∀ t, Measurable fun p : (Phase E × E) × Ω => y p.1 p.2 t) ∧ ∀ (h : ℝ) (n : ℕ) (T₀ : ℝ), 0 < h → h ≤ 1 → n * h ≤ T₀ →
          ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (ray (fun x => -x) h √(2 * γ / h)) q.1 (nz h (W ω)) n) (y q ω (n * h))) ∂P
            ∂((stdGaussian E).prod (unif E)).prod (stdGaussian E) ≤ ENNReal.ofReal (cL 1 γ T₀ * (1 / dd + h ^ 2)) := by
  have r := equi_langevin (gauss_tar (E := E)) hD g0
  rwa [gauss_law] at r

/-- **Logistic regression.** The prior is normal with mean `μ₀` and precision `p`, the vector `b i` is the row `i` of the design matrix times the
sign of its label, and `Λ` is an upper bound for the eigenvalues of `∑ i, b i (b i)ᵀ`. The constant contains `p + Λ/4`, the friction and the
length of time only. -/
theorem logistic_langevin {ι : Type*} [Fintype ι] {p Λ : ℝ} (p0 : 0 < p) (μ₀ : E) (b : ι → E) (hΛ : ∀ v, ∑ i, ⟪b i, v⟫ ^ 2 ≤ Λ * ‖v‖ ^ 2)
    (Λ0 : 0 ≤ Λ) (hD : 2 ≤ Module.finrank ℝ E) (g0 : 0 ≤ γ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (W : Ω → ℝ → E) (y : Phase E × E → Ω → ℝ → E × E), IsProbabilityMeasure P ∧ BM W P ∧
      (∀ q ω, Sol (scr p μ₀ b) γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) ∧
        (∀ t, Measurable fun p : (Phase E × E) × Ω => y p.1 p.2 t) ∧ ∀ (h : ℝ) (n : ℕ) (T₀ : ℝ), 0 < h → h ≤ 1 → n * h ≤ T₀ →
          ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (ray (scr p μ₀ b) h √(2 * γ / h)) q.1 (nz h (W ω)) n) (y q ω (n * h))) ∂P
            ∂((law (pot p μ₀ b)).prod (unif E)).prod (stdGaussian E) ≤ ENNReal.ofReal (cL (p + Λ / 4) γ T₀ * (1 / dd + h ^ 2)) :=
  equi_langevin (logTar p0 μ₀ b hΛ Λ0) hD g0

end general

variable {k : ℕ} {l s₁ : ℝ → ℝ} {M γ : ℝ}

/-- **Product targets in equilibrium.** Every single coordinate of the ray tracer is close to the coordinate of the solution, which by
`GelMany.sol_coord` solves a one-dimensional Langevin equation. By `GelMany.copies_bm` these `k` solutions are independent copies. -/
theorem product_equi_langevin (T : Tar l s₁ M) (hk : 2 ≤ k) (g0 : 0 ≤ γ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (W : Ω → ℝ → Rn k) (y : Phase (Rn k) × Rn k → Ω → ℝ → Rn k × Rn k), IsProbabilityMeasure P ∧ BM W P ∧
      (∀ q ω, Sol (lift s₁) γ √(2 * γ) (W ω) (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = GelMain.start q) ∧
        ∀ (h : ℝ) (n : ℕ) (T₀ : ℝ) (i : Fin k), 0 < h → h ≤ 1 → n * h ≤ T₀ →
          ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (((run (ray (lift s₁) h √(2 * γ / h)) q.1 (nz h (W ω)) n).1 i - (y q ω (n * h)).1 i) ^ 2 +
              (√k * ((run (ray (lift s₁) h √(2 * γ / h)) q.1 (nz h (W ω)) n).2 : Rn k) i - (y q ω (n * h)).2 i) ^ 2) ∂P
            ∂((law (sumU l)).prod (unif (Rn k))).prod (stdGaussian (Rn k)) ≤ ENNReal.ofReal (cL M γ T₀ * (1 / k + h ^ 2)) := by
  haveI := (prodTar (k := k) T).prob
  obtain ⟨Ω, i, P, W, y, hP, H, hy, -⟩ := exists_langevin (prodTar (k := k) T) γ
  refine ⟨Ω, i, P, W, y, hP, H, hy, fun h n T₀ i h0 h1 hn => ?_⟩
  have r := product_langevin T hk g0 H h0 h1 hn (κ := 1) (μ := (law (sumU l)).prod (unif (Rn k))) (by rw [one_smul]) (equi_sym T hk) hy i
  rwa [one_mul] at r

end RTS.GelLangEx
