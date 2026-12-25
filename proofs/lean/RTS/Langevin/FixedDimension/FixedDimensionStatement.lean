import RTS.Langevin.FixedDimension.StationaryVariance
import RTS.Langevin.FixedDimension.OneStationaryLaw
/-!
# `res:finiteD`(i)

The chain without refreshment, with exact kicks and score noise, on `N(0, I_D)`, at friction `σ² h = 2γ_n`, in a fixed dimension
`D ≥ 2`. `one_law`: for all `h, σ > 0` there is at most one stationary law and it is invariant under rotations. `finiteD`: there
are `h₀ > 0` and `C` such that for `0 < h ≤ h₀` there is exactly one stationary law, and under it `E|x|²/D` and the variance of
every coordinate `x·e` differ from `1 + D/(D-1) · γ_n h/6` by at most `C h²`. `finiteD_coord` is the statement for `ℝ^D`, `D ≥ 3`,
and the first coordinate. The state is `(X, u)` with `X = x/√D`, and `h` is the angular step (`ĥ` in the paper).
-/
open MeasureTheory Measure Real ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

namespace RTS.FinDThm
open Sampler NoisyStep StepMoments Existence FinDBase AvgKick

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "nn" => (cod E : ℝ)
local notation "dd" => (Module.finrank ℝ E : ℝ)

/-- **At most one stationary law**, at every step size and every friction, and it is invariant under rotations. -/
theorem one_law (hE : 2 ≤ Module.finrank ℝ E) {h σ : ℝ} (h0 : 0 < h) (σ0 : 0 < σ) {μ : Measure (E × Dir E)}
    [IsProbabilityMeasure μ]
    (hμ : Stationary h σ √dd (dd / (dd - 1)) 0 μ) :
    Inv μ ∧ ∀ μ' : Measure (E × Dir E), IsProbabilityMeasure μ' → Stationary h σ √dd (dd / (dd - 1)) 0 μ' → μ' = μ := by
  have d2 : (2 : ℝ) ≤ dd := by exact_mod_cast hE
  have d1 : 0 < dd - 1 := by linarith
  have s0 : 0 < √dd := sqrt_pos.mpr (by linarith)
  have τ0 : dd / (dd - 1) * h * (σ / √dd) ≠ 0 := by positivity
  have h1 := (stationary_iff _ _ _ _ _).mp hμ
  exact ⟨FinDUniq.inv_of_stationary hE h0 τ0 _ h1, fun μ' _ h2 =>
      FinDUniq.unique hE h0 τ0 _ ((stationary_iff _ _ _ _ _).mp h2) h1⟩

/-- **`res:finiteD`(i).** -/
theorem finiteD (hE : 2 ≤ Module.finrank ℝ E) {γn : ℝ} (γ0 : 0 < γn) : ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ ∀ h σ : ℝ, 0 < h → h ≤ h₀ →
    0 < σ →
    σ ^ 2 * h = 2 * γn → ∃ μ : Measure (E × Dir E), IsProbabilityMeasure μ ∧ Stationary h σ √dd (dd / (dd - 1)) 0 μ ∧
      (∀ μ' : Measure (E × Dir E), IsProbabilityMeasure μ' → Stationary h σ √dd (dd / (dd - 1)) 0 μ' → μ' = μ) ∧ Inv μ ∧
      Integrable (fun s => ‖s.1‖ ^ 2) μ ∧ |∫ s, ‖s.1‖ ^ 2 ∂μ - (1 + dd / (dd - 1) * (γn * h / 6))| ≤ C * h ^ 2 ∧
      ∀ e : E, ‖e‖ = 1 → |Var[fun s : E × Dir E => √dd * ⟪s.1, e⟫; μ] - (1 + dd / (dd - 1) * (γn * h / 6))| ≤ C * h ^ 2 := by
  obtain ⟨h₀, C, h00, C0, H⟩ := FinDMain.finiteD hE γ0
  refine ⟨h₀, C, h00, C0, fun h σ h0 hh σ0 hσ => ?_⟩
  obtain ⟨⟨μ, pμ, sμ, iμ⟩, H2⟩ := H h σ h0 hh σ0 hσ
  obtain ⟨I2, b1, b2⟩ := H2 μ pμ sμ
  exact ⟨μ, pμ, sμ, (one_law hE h0 σ0 sμ).2, iμ, I2, b1, b2 iμ⟩

/-- **`res:finiteD`(i) on `ℝ^D`** with `D ≥ 3` and the first coordinate `x₁ = √D X₁`. -/
theorem finiteD_coord {D : ℕ} (hD : 3 ≤ D) {γn : ℝ} (γ0 : 0 < γn) : ∃ h₀ C : ℝ, 0 < h₀ ∧ 0 ≤ C ∧ ∀ h σ : ℝ, 0 < h → h ≤ h₀ →
    0 < σ →
    σ ^ 2 * h = 2 * γn → ∃ μ : Measure (EuclideanSpace ℝ (Fin D) × Dir (EuclideanSpace ℝ (Fin D))), IsProbabilityMeasure μ ∧
      Stationary h σ √D ((D : ℝ) / (D - 1)) 0 μ ∧
      (∀ μ', IsProbabilityMeasure μ' → Stationary h σ √D ((D : ℝ) / (D - 1)) 0 μ' → μ' = μ) ∧
      |Var[fun s => √D * s.1 ⟨0, by omega⟩; μ] - (1 + (D : ℝ) / (D - 1) * (γn * h / 6))| ≤ C * h ^ 2 := by
  have e : Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) = D := by simp
  obtain ⟨h₀, C, h00, C0, H⟩ := finiteD (E := EuclideanSpace ℝ (Fin D)) (by rw [e]; omega) γ0
  rw [e] at H
  refine ⟨h₀, C, h00, C0, fun h σ h0 hh σ0 hσ => ?_⟩
  obtain ⟨μ, pμ, sμ, uμ, -, -, -, v⟩ := H h σ h0 hh σ0 hσ
  refine ⟨μ, pμ, sμ, uμ, ?_⟩
  have := v (EuclideanSpace.single ⟨0, by omega⟩ 1) (by simp)
  simpa [EuclideanSpace.inner_single_right] using this

end RTS.FinDThm
