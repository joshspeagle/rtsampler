import RTS.Bias.EveryLength.PairsStrongField
import RTS.Bias.ShortTrajectories.ShortTrajectoryBounds

/-!
# Two trajectories cover an open set at far points of a regular target (paper: `thm:every-length`)

* `large`: the field of a regular target grows without bound.
* `onto`: for every length `T > 0` there is a radius `R₀` such that from every point `x` with `|x| ≥ R₀` the end point of two trajectories of length `T`, as a function of a
  `D`-dimensional variation of the two directions, differs from an invertible linear map only by a small Lipschitz error. So the end points fill a neighbourhood.
* `onto_gauss`: the hypotheses hold for the standard Gaussian target.
-/

open Real Set Filter Topology Metric
open scoped RealInnerProductSpace NNReal

namespace RTS.OntoMain

open Sampler FlowMap ShadowThm ShadowDensity GaussianStart BiasTame BiasSource BiasGauss GapInward NoisyStep OntoPair

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {L : E → ℝ} {m b M Γ γ : ℝ}

/-- **The field of a regular target is large far from the origin.** -/
theorem large (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (B : ℝ) : ∃ R₀ : ℝ, ∀ x : E, R₀ ≤ ‖x‖ → B ≤ ‖fld (scr L) x‖ := by
  have c1 : (1 : ℝ) ≤ cod E := by
    have : 1 ≤ cod E := by unfold cod; omega
    exact_mod_cast this
  have m0 := h.m0
  refine ⟨max 1 ((|B| * cod E + b) / m), fun x hx => ?_⟩
  have x1 : 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
  have x2 : |B| * cod E + b ≤ ‖x‖ * m := (div_le_iff₀ m0).mp ((le_max_right _ _).trans hx)
  have h1 : m * ‖x‖ ^ 2 - b ≤ ‖x‖ * ‖gradient L x‖ := (h.diss x).trans (real_inner_le_norm _ _)
  have h2 : b * 1 ≤ b * ‖x‖ := mul_le_mul_of_nonneg_left x1 h.b0
  have h3 : |B| * cod E ≤ ‖gradient L x‖ := by
    have h4 : ‖x‖ * (|B| * cod E) ≤ ‖x‖ * ‖gradient L x‖ := by
      have h5 : ‖x‖ * (|B| * cod E + b) ≤ ‖x‖ * (‖x‖ * m) := mul_le_mul_of_nonneg_left x2 (norm_nonneg _)
      linarith
    exact le_of_mul_le_mul_left h4 (by linarith)
  unfold fld scr
  rw [norm_smul, norm_neg, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  exact (le_abs_self B).trans ((le_div_iff₀ (by positivity)).mpr h3)

/-- **Two trajectories cover an open set at every far point.** For a regular target in dimension `D ≥ 2` and every length `T > 0` there is a radius `R₀` such that for every `x` with
`|x| ≥ R₀` there are directions `u₁`, `u₂` and linear maps `P₁`, `P₂` for which the end point of the trajectory with the direction `u₁ + P₁ a` (normalized), followed by the trajectory
with the direction `u₂ + P₂ a` (normalized), differs from an invertible linear map `Λ` of `a` by a map with a Lipschitz constant `κ < 1 / ‖Λ⁻¹‖`. -/
theorem onto (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) {T : ℝ} (T0 : 0 < T) :
    ∃ R₀ : ℝ, ∀ x : E, R₀ ≤ ‖x‖ → ∃ (u₁ u₂ : Dir E) (P₁ P₂ : E →L[ℝ] E) (Λ : E ≃L[ℝ] E) (ρ : ℝ) (κ : ℝ≥0), 0 < ρ ∧ κ * ‖(Λ.symm : E →L[ℝ] E)‖₊ < 1 ∧
      ApproximatesLinearOn (fun a : E => (fl L T ((fl L T (x, nrm u₁ (u₁ + P₁ a))).1, nrm u₂ (u₂ + P₂ a))).1) (Λ : E →L[ℝ] E) (closedBall 0 ρ) κ := by
  obtain ⟨lam₁, H⟩ := pair hD (fld_bd h hD).2 h.M0.le T0
  obtain ⟨R₀, hR⟩ := large h hD lam₁
  exact ⟨R₀, fun x hx => H x (hR x hx)⟩

/-- The hypotheses hold for the standard Gaussian target. -/
theorem onto_gauss (hD : 2 ≤ Module.finrank ℝ E) {T : ℝ} (T0 : 0 < T) :
    ∃ R₀ : ℝ, ∀ x : E, R₀ ≤ ‖x‖ → ∃ (u₁ u₂ : Dir E) (P₁ P₂ : E →L[ℝ] E) (Λ : E ≃L[ℝ] E) (ρ : ℝ) (κ : ℝ≥0), 0 < ρ ∧ κ * ‖(Λ.symm : E →L[ℝ] E)‖₊ < 1 ∧
      ApproximatesLinearOn (fun a : E => (fl (L0 : E → ℝ) T ((fl L0 T (x, nrm u₁ (u₁ + P₁ a))).1, nrm u₂ (u₂ + P₂ a))).1) (Λ : E →L[ℝ] E) (closedBall 0 ρ) κ :=
  onto tame_L0 hD T0

end RTS.OntoMain
