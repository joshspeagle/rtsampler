import RTS.Langevin.GeneralTargets.PartialRefreshProduct
import RTS.Langevin.GeneralTargets.LangevinInvariantLaw
/-!
# Partial refreshes in equilibrium (paper: `thm:langevin-general`)

* `two_frictions`: the theorem in the form of the paper, for two given frictions `γ_n = a` of the score noise and `γ_r = b` of the refreshes, on every
  target with a Lipschitz score. All objects exist, so the hypotheses of `GelPrLang.langevin` can hold. `GelScore.gauss_tar` and `GelEx.logTar` are
  targets of this kind.
* `equi_copies`: product targets, with all claims of part (ii) together.
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.GelPrEx
open Sampler GelScore GelRef GelRay GelRun GelCoord GelOde GelBm GelIndep GelStat GelPrLang NearFlow
open GelMain (start)
open GelPrRay (rayP)
open GrowRuns (run)

variable {M γ c₁ c₂ : ℝ}

/-- **Two given frictions.** The noise `σ² h = 2a` of the score has the friction `a`, and the refresh with `ν² D = 2 b h` has the friction `b`. For every
target with a Lipschitz score there are two independent Brownian motions `W₁`, `W₂` and solutions `y` of the Langevin equation with the friction
`a + b`, driven by the Brownian motion `c₁ W₁ + c₂ W₂` with `c₁² = a/(a+b)` and `c₂² = b/(a+b)`, such that the ray tracer in equilibrium differs from the
solution by at most `C (1/D + h²)` in the mean square per coordinate for all `0 < h ≤ 1` and all `n h ≤ T`. -/
theorem two_frictions {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {s : E → E} {U : E → ℝ} (T : Tar U s M) (hD : 2 ≤ Module.finrank ℝ E) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) :
    ∃ (c₁ c₂ : ℝ) (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W₁ W₂ : Ω → ℝ → E) (y : Phase E × E → Ω → ℝ → E × E),
      (0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ ^ 2 * (a + b) = a ∧ c₂ ^ 2 * (a + b) = b) ∧ IsProbabilityMeasure P ∧ BM2 W₁ W₂ P ∧
        BM (fun ω t => c₁ • W₁ ω t + c₂ • W₂ ω t) P ∧ (∀ q ω, Sol s (a + b) √(2 * (a + b)) (fun t => c₁ • W₁ ω t + c₂ • W₂ ω t)
          (fun t => (y q ω t).1) (fun t => (y q ω t).2) ∧ y q ω 0 = start q) ∧ ∀ (h : ℝ) (n : ℕ) (T₀ : ℝ), 0 < h → h ≤ 1 → n * h ≤ T₀ →
            ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (gap (run (rayP s h √(2 * a / h) √(2 * b * h / Module.finrank ℝ E)) q.1 (nz2 h (W₁ ω) (W₂ ω)) n)
              (y q ω (n * h))) ∂P ∂((law U).prod (unif E)).prod (stdGaussian E) ≤
                ENNReal.ofReal (cP M (a + b) T₀ * (1 / Module.finrank ℝ E + h ^ 2)) := by
  obtain ⟨c₁, c₂, k1, k2, hs, ha, hb⟩ := split a0 b0
  obtain ⟨Ω, i, P, W₁, W₂, y, hP, H, hy, r⟩ := GelPrProd.equi_langevin T hD (add_nonneg a0 b0) k1 k2 hs
  rw [ha, hb] at r
  exact ⟨c₁, c₂, Ω, i, P, W₁, W₂, y, ⟨k1, k2, ha, hb⟩, hP, H, H.comb hs, hy, r⟩

/-- **Product targets in equilibrium, with partial refreshes.** The coordinates `(X_i, V_i)` of the solution are independent, each of them has the law
`π₁ ⊗ N(0, 1)` at all times, and the coordinate `i` of the ray tracer, which starts with the law `π ⊗ Unif`, differs from `(X_i, V_i)` by at most
`C (1/k + h²)` in the mean square. -/
theorem equi_copies {k : ℕ} {l s₁ : ℝ → ℝ} (T : Tar l s₁ M) (hk : 2 ≤ k) (g0 : 0 ≤ γ) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hs : c₁ ^ 2 + c₂ ^ 2 = 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (W₁ W₂ : Ω → ℝ → Rn k) (y : Phase (Rn k) × Rn k → Ω → ℝ → Rn k × Rn k),
      IsProbabilityMeasure P ∧ BM2 W₁ W₂ P ∧ (∀ q ω, Sol (lift s₁) γ √(2 * γ) (fun t => c₁ • W₁ ω t + c₂ • W₂ ω t) (fun t => (y q ω t).1)
        (fun t => (y q ω t).2) ∧ y q ω 0 = start q) ∧ iIndepFun (co y) (Eq0 l k P) ∧
          (∀ (i : Fin k) (t : ℝ≥0), (Eq0 l k P).map (fun p => co y i p t) = (law l).prod (stdGaussian ℝ)) ∧
            ∀ (h : ℝ) (n : ℕ) (T₀ : ℝ) (i : Fin k), 0 < h → h ≤ 1 → n * h ≤ T₀ → ∫⁻ q, ∫⁻ ω, ENNReal.ofReal (
              ((run (rayP (lift s₁) h √(2 * (c₁ ^ 2 * γ) / h) √(2 * (c₂ ^ 2 * γ) * h / k)) q.1 (nz2 h (W₁ ω) (W₂ ω)) n).1 i -
                (y q ω (n * h)).1 i) ^ 2 +
              (√k * ((run (rayP (lift s₁) h √(2 * (c₁ ^ 2 * γ) / h) √(2 * (c₂ ^ 2 * γ) * h / k)) q.1 (nz2 h (W₁ ω) (W₂ ω)) n).2 : Rn k) i -
                (y q ω (n * h)).2 i) ^ 2) ∂P ∂((law (sumU l)).prod (unif (Rn k))).prod (stdGaussian (Rn k)) ≤
                  ENNReal.ofReal (cP M γ T₀ * (1 / k + h ^ 2)) := by
  haveI := (prodTar (k := k) T).prob
  obtain ⟨Ω, i, P, W₁, W₂, y, hP, H, hy, my⟩ := GelPrLang.exists_langevin (prodTar (k := k) T) γ c₁ c₂
  have B := H.comb hs
  refine ⟨Ω, i, P, W₁, W₂, y, hP, H, hy, (copies_sol T hk B hy).1, fun i t => coord_law T hk g0 B hy t (my t) i, fun h n T₀ i h0 h1 hn => ?_⟩
  have r := GelPrProd.product_langevin T hk g0 hc₁ hc₂ hs H h0 h1 hn (κ := 1) (μ := (law (sumU l)).prod (unif (Rn k))) (by rw [one_smul])
    (equi_sym T hk) hy i
  rwa [one_mul] at r

end RTS.GelPrEx
