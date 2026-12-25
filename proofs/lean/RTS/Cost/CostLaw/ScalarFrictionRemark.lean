import RTS.Bias.ReferenceSamplers.SghmcStationaryLaw
import RTS.Dynamics.PolarGaussian.GaussianNormMoments
import RTS.Concentration.Coordinates.AnisotropicNoiseMoments

/-!
# SGHMC with a scalar friction under anisotropic noise (paper: Sections 7 and 10, running text)

The target is `N(0, I)` and the score noise is `σ K ζ` with covariance `σ² K Kᵀ`. Along a unit eigenvector `e` of `K Kᵀ` with
eigenvalue `c` the chain of `eq:sghmc` is the scalar chain with noise level `σ² c`.

`project`: the projection of a step on `e` is a step of the scalar chain.
`directional`: under every stationary law the mid-drift record along `e` is Gaussian with variance `(h² σ² c + Q₀)/(2 γ h)`.
`variants`: this is `c` for (V1) at the exact noise level and `1 + (c - 1) γₙ/γ` for (V2). A direction without noise is frozen
at the mode under (V1).
-/

open MeasureTheory Measure ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace RTS.TextDirScalar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- One step of `eq:sghmc` on `(y, p)` with the noisy score `-y + σ K ζ`. -/
noncomputable def step (h γ σ Q₀ : ℝ) (K : E →L[ℝ] E) (z w : Fin 2 → E) : Fin 2 → E :=
  ![z 0 + h • z 1, (1 - γ * h) • z 1 + h • (-(z 0 + h • z 1) + σ • K (w 0)) + √Q₀ • w 1]

noncomputable def law (h γ σ Q₀ : ℝ) (K : E →L[ℝ] E) (μ : Measure (Fin 2 → E)) : Measure (Fin 2 → E) :=
  (μ.prod (Measure.pi fun _ : Fin 2 => stdGaussian E)).map fun z => step h γ σ Q₀ K z.1 z.2

/-- For `K = 1` this is the chain of `Sghmc`, which has a stationary law. -/
theorem law_one (h γ σ Q₀ : ℝ) (μ : Measure (Fin 2 → E)) : law h γ σ Q₀ 1 μ = Sghmc.law h γ σ Q₀ μ := rfl

/-- The components of position and momentum along `e`. -/
noncomputable def along (e : E) (z : Fin 2 → E) : Fin 2 → ℝ := fun i => ⟪e, z i⟫

theorem measurable_along (e : E) : Measurable (along e) := by unfold along; fun_prop

/-- If `Kᵀ e = √c f`, the projection of a step is a step of the scalar chain at the noise level `σ √c`. -/
theorem project {h γ σ Q₀ c : ℝ} {K : E →L[ℝ] E} {e f : E} (hf : ContinuousLinearMap.adjoint K e = √c • f) (z w : Fin 2 → E) :
    along e (step h γ σ Q₀ K z w) = Sghmc.update h γ (σ * √c) Q₀ (along e z) ![⟪f, w 0⟫, ⟪e, w 1⟫] := by
  have k : ⟪e, K (w 0)⟫ = √c * ⟪f, w 0⟫ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hf, real_inner_smul_left]
  funext i
  fin_cases i
  · simp [along, step, Sghmc.update, inner_add_right, inner_smul_right]
  · simp only [along, step, Sghmc.update, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, inner_add_right,
      inner_smul_right, inner_neg_right, k, smul_eq_mul]
    ring

/-- Two unit vectors give two independent standard normal numbers. -/
theorem noise_law {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    (Measure.pi fun _ : Fin 2 => stdGaussian E).map (fun w => (![⟪f, w 0⟫, ⟪e, w 1⟫] : Fin 2 → ℝ)) =
      Measure.pi fun _ : Fin 2 => stdGaussian ℝ := by
  let φ : Fin 2 → E → ℝ := ![fun x => ⟪f, x⟫, fun x => ⟪e, x⟫]
  have hφ : ∀ i, MeasurePreserving (φ i) (stdGaussian E) (stdGaussian ℝ) := fun i => by
    rw [CoordNoise.std_real]
    fin_cases i
    · exact ⟨(by fun_prop : Measurable fun x : E => ⟪f, x⟫), NoiseMoments.law_inner hf⟩
    · exact ⟨(by fun_prop : Measurable fun x : E => ⟪e, x⟫), NoiseMoments.law_inner he⟩
  have h := measurePreserving_pi (fun _ : Fin 2 => stdGaussian E) (fun _ : Fin 2 => stdGaussian ℝ) hφ
  rw [← h.map_eq]
  congr 1
  funext w i
  fin_cases i <;> rfl

theorem measurable_update (h γ σ Q₀ : ℝ) : Measurable fun z : (Fin 2 → ℝ) × (Fin 2 → ℝ) => Sghmc.update h γ σ Q₀ z.1 z.2 := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i <;> simp [Sghmc.update] <;> fun_prop

theorem measurable_step (h γ σ Q₀ : ℝ) (K : E →L[ℝ] E) : Measurable fun z : (Fin 2 → E) × (Fin 2 → E) => step h γ σ Q₀ K z.1 z.2
    := by
  refine measurable_pi_iff.mpr fun i => ?_
  fin_cases i <;> simp [step] <;> fun_prop

/-- The projection on `e` turns the chain into the scalar chain at the noise level `σ² c`. -/
theorem law_along {h γ σ Q₀ c : ℝ} {K : E →L[ℝ] E} {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hK : ContinuousLinearMap.adjoint K e = √c • f) (μ : Measure (Fin 2 → E)) [IsProbabilityMeasure μ] :
    (law h γ σ Q₀ K μ).map (along e) = Sghmc.law h γ (σ * √c) Q₀ (μ.map (along e)) := by
  have m1 : Measurable fun w : Fin 2 → E => (![⟪f, w 0⟫, ⟪e, w 1⟫] : Fin 2 → ℝ) := by
    refine measurable_pi_iff.mpr fun i => ?_
    fin_cases i <;> simp <;> fun_prop
  rw [law, Measure.map_map (measurable_along e) (measurable_step h γ σ Q₀ K), Sghmc.law, ← noise_law he hf,
    Measure.map_prod_map _ _ (measurable_along e) m1, Measure.map_map (measurable_update h γ (σ * √c) Q₀)
      ((measurable_along e).prodMap m1)]
  congr 1
  funext z
  exact project hK z.1 z.2

/-- A unit vector `f` with `Kᵀ e = √c f` exists when `K Kᵀ e = c e`. -/
theorem exists_unit {c : ℝ} {K : E →L[ℝ] E} {e : E} (he : ‖e‖ = 1)
    (hc : K (ContinuousLinearMap.adjoint K e) = c • e) :
    0 ≤ c ∧ ∃ f : E, ‖f‖ = 1 ∧ ContinuousLinearMap.adjoint K e = √c • f := by
  have h1 : ‖ContinuousLinearMap.adjoint K e‖ ^ 2 = c := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left, hc, inner_smul_right,
      real_inner_self_eq_norm_sq, he]; ring
  have c0 : 0 ≤ c := h1 ▸ sq_nonneg _
  have h2 : ‖ContinuousLinearMap.adjoint K e‖ = √c := by rw [← h1, sqrt_sq (norm_nonneg _)]
  refine ⟨c0, ?_⟩
  rcases eq_or_ne c 0 with rfl | hc0
  · refine ⟨e, he, ?_⟩
    rw [sqrt_zero, norm_eq_zero] at h2
    rw [h2, sqrt_zero, zero_smul]
  · have p : √c ≠ 0 := (sqrt_pos.mpr (lt_of_le_of_ne c0 hc0.symm)).ne'
    refine ⟨(√c)⁻¹ • ContinuousLinearMap.adjoint K e, ?_, ?_⟩
    · rw [norm_smul, h2, norm_inv, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _), inv_mul_cancel₀ p]
    · rw [smul_smul, mul_inv_cancel₀ p, one_smul]

/-- Under every stationary law of the chain with noise covariance `σ² K Kᵀ`, the mid-drift record along an eigenvector with
eigenvalue `c` has the law `N(0, (h² σ² c + Q₀)/(2 γ h))`. -/
theorem directional {h γ σ Q₀ c : ℝ} (h0 : 0 < h) (hγ : 0 < γ) (hQ : 0 ≤ Q₀) (hs : h ^ 2 + 2 * γ * h < 4)
    {K : E →L[ℝ] E} {e : E} (he : ‖e‖ = 1) (hc : K (ContinuousLinearMap.adjoint K e) = c • e)
    (μ : Measure (Fin 2 → E)) [IsProbabilityMeasure μ] (hμ : law h γ σ Q₀ K μ = μ) :
    μ.map (fun z => ⟪e, z 0 + (h / 2) • z 1⟫) = Reference.gauss ℝ √((h ^ 2 * σ ^ 2 * c + Q₀) / (2 * γ * h)) := by
  obtain ⟨c0, f, hf, hK⟩ := exists_unit he hc
  have hp : IsProbabilityMeasure (μ.map (along e)) := inferInstance
  have h1 : Sghmc.law h γ (σ * √c) Q₀ (μ.map (along e)) = μ.map (along e) := by rw [← law_along he hf hK, hμ]
  have h2 := (Sghmc.stationary_iff h0 hγ hQ hs _).mp h1
  have h3 := Sghmc.mid_law (E := ℝ) (σ := σ * √c) h0 hγ hQ hs
  rw [← h2, Measure.map_map (by fun_prop) (measurable_along e)] at h3
  rw [show h ^ 2 * (σ * √c) ^ 2 = h ^ 2 * σ ^ 2 * c by rw [mul_pow, sq_sqrt c0]; ring] at h3
  rw [← h3]
  congr 1
  funext z
  simp [along, inner_add_right, inner_smul_right]

/-- The variance along the direction: `c` for (V1), where a direction without noise is frozen, and `1 + (c - 1) γₙ/γ` for
(V2), which is above one for `c > 1` and below one for `c < 1`. -/
theorem variants {h γ σ c : ℝ} (h0 : 0 < h) (hγ : 0 < γ) (hσ : σ ≠ 0) :
    (h ^ 2 * σ ^ 2 * c + 0) / (2 * (σ ^ 2 * h / 2) * h) = c ∧
      (h ^ 2 * σ ^ 2 * c + 2 * (γ - σ ^ 2 * h / 2) * h) / (2 * γ * h) = 1 + (c - 1) * ((σ ^ 2 * h / 2) / γ) := by
  constructor
  · field_simp; ring
  · field_simp; ring

end RTS.TextDirScalar
