import RTS.Concentration.UTurn.UTurnCriterion
import RTS.Concentration.FixedStep.RotationInvariantStationary

/-!
# Rotations, and single coordinates under them (paper: `prop:uturn-shift`)

The uniform law on the sphere, the flow on the Gaussian and its start are invariant under linear isometries (`unif_rot`, `flow_rot`,
`rho_rot`), and a linear isometry maps a given vector to any other vector of the same length (`exists_rot`). So one coordinate of a vector
that rotates with the start has `1/D` of its mean square (`coord_sq`). `mean_coord` gives the moments of one coordinate of the start.
-/

open MeasureTheory Measure Real Set Metric ProbabilityTheory Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.LargeSquare

open Sampler FlowMap FlowVarW GaussianStart LargeFlow Existence ProductStart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Rotations -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The flow commutes with rotations. -/
theorem flow_rot (g : E ≃ₗᵢ[ℝ] E) (t : ℝ) (z : Phase E) : flow (G E) t (rotS g z) = rotS g (flow (G E) t z) := by
  have h : IsRay (G E) fun t => rotS g (flow (G E) t z) := fun t => by
    obtain ⟨h1, h2⟩ := isRay_flow (F := G E) lip_G z t
    have L : ∀ x : E, HasFDerivAt (g : E → E) (g.toContinuousLinearEquiv : E →L[ℝ] E) x := fun x =>
      (g.toContinuousLinearEquiv : E →L[ℝ] E).hasFDerivAt
    refine ⟨(L _).comp_hasDerivAt t h1, ((L _).comp_hasDerivAt t h2).congr_deriv ?_⟩
    change g (tang (G E (flow (G E) t z).1) (flow (G E) t z).2) =
      tang (G E (g (flow (G E) t z).1)) (g (flow (G E) t z).2)
    simp only [tang, G, map_sub, map_smul, map_neg, ← smul_neg, inner_smul_right, inner_neg_right,
      g.inner_map_map]
  have := h.eq_flow lip_G t
  simp only [flow_zero lip_G] at this
  exact this.symm

theorem unif_rot [Nontrivial E] (g : E ≃ₗᵢ[ℝ] E) : (unif E).map (rotD g) = unif E := by
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  have mr : Measurable (rotD g) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have mg : Measurable (g : E → E) := g.continuous.measurable
  rw [← dir_law e, Measure.map_map mr (dir_meas e)]
  conv_rhs => rw [← stdGaussian_map g]
  rw [Measure.map_map (dir_meas e) mg]
  refine Measure.map_congr ?_
  filter_upwards [gauss_point (0 : E)] with x hx
  have : g x ≠ 0 := by simpa using hx
  ext
  change g (dir e x : E) = (dir e (g x) : E)
  rw [dir_of e hx, dir_of e this, g.norm_map, map_smul]

theorem rho_rot [Nontrivial E] (g : E ≃ₗᵢ[ℝ] E) : MeasurePreserving (rotS g) (rho (L0 : E → ℝ)) (rho L0) := by
  have mr : Measurable (rotD g) := (g.continuous.comp continuous_subtype_val).measurable.subtype_mk
  have mg : Measurable (g : E → E) := g.continuous.measurable
  refine ⟨(continuous_rotS g).measurable, ?_⟩
  have : rotS g = Prod.map g (rotD g) := rfl
  rw [rho_L0, this, ← Measure.map_prod_map _ _ mg mr, stdGaussian_map, unif_rot]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem exists_rot {a b : E} (h : ‖a‖ = ‖b‖) : ∃ g : E ≃ₗᵢ[ℝ] E, g a = b :=
  ⟨(ℝ ∙ (a - b))ᗮ.reflection, Submodule.reflection_sub h⟩

theorem int_pres {Φ : Phase E → Phase E} (h : MeasurePreserving Φ (rho (L0 : E → ℝ)) (rho L0)) {f : Phase E → ℝ}
    (hf : Measurable f) : ∫ z, f (Φ z) ∂rho (L0 : E → ℝ) = ∫ z, f z ∂rho (L0 : E → ℝ) := by
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]

/-- One coordinate of an equivariant vector carries `1/D` of its mean square. -/
theorem coord_sq [Nontrivial E] {d : Phase E → E} (md : Measurable d)
    (hd : ∀ (g : E ≃ₗᵢ[ℝ] E) z, d (rotS g z) = g (d z))
    (i : Integrable (fun z => ‖d z‖ ^ 2) (rho (L0 : E → ℝ))) {e : E} (he : ‖e‖ = 1) :
    dm E * ∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ) = ∫ z, ‖d z‖ ^ 2 ∂rho (L0 : E → ℝ) := by
  obtain ⟨b⟩ : Nonempty (OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E) := ⟨stdOrthonormalBasis ℝ E⟩
  have mb : ∀ a : E, Measurable fun z => ⟪a, d z⟫ ^ 2 := fun a => (measurable_const.inner md).pow_const 2
  have ii : ∀ k, Integrable (fun z => ⟪b k, d z⟫ ^ 2) (rho (L0 : E → ℝ)) := fun k =>
    i.mono' (mb _).aestronglyMeasurable (.of_forall fun z => by
      rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      have := abs_real_inner_le_norm (b k) (d z)
      rw [b.norm_eq_one, one_mul] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this 2)
  have same : ∀ k, ∫ z, ⟪b k, d z⟫ ^ 2 ∂rho (L0 : E → ℝ) = ∫ z, ⟪e, d z⟫ ^ 2 ∂rho (L0 : E → ℝ) := fun k => by
    obtain ⟨g, hg⟩ := exists_rot (a := e) (b := b k) (by rw [he, b.norm_eq_one])
    rw [← int_pres (rho_rot g) (mb (b k))]
    refine integral_congr_ae (.of_forall fun z => ?_)
    beta_reduce
    rw [hd, ← hg, g.inner_map_map]
  have : ∀ z, ‖d z‖ ^ 2 = ∑ k, ⟪b k, d z⟫ ^ 2 := fun z => (b.sum_sq_inner_right (d z)).symm
  simp only [this]
  rw [integral_finsetSum _ fun k _ => ii k]
  simp [same, dm]

/-! ### Moments of one coordinate of the start -/

section coord

variable [Nontrivial E] {e : E} (he : ‖e‖ = 1)
include he

theorem int_coord (k : ℕ) : Integrable (fun z : Phase E => ⟪e, z.1⟫ ^ k) (rho L0) := by
  rw [rho_L0]
  have h : Integrable (fun x : E => ⟪e, x⟫ ^ k) (stdGaussian E) :=
    (ChiMoments.integrable_norm k).mono' (by fun_prop) (.of_forall fun x => by
      rw [norm_pow, norm_eq_abs]
      have := abs_real_inner_le_norm e x
      rw [he, one_mul] at this
      exact pow_le_pow_left₀ (abs_nonneg _) this k)
  exact h.comp_fst _

theorem mean_coord (k : ℕ) : ∫ z : Phase E, ⟪e, z.1⟫ ^ k ∂rho (L0 : E → ℝ) = ∫ y, y ^ k ∂gaussianReal 0 1 := by
  have h1 := (SphereMoments.unit_law he).integral_comp (f := fun y : ℝ => y ^ k) (by fun_prop)
  rw [rho_L0, integral_fun_fst (f := fun x : E => ⟪e, x⟫ ^ k), probReal_univ, one_smul, ← h1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [real_inner_comm]

theorem mean_two : ∫ z : Phase E, ⟪e, z.1⟫ ^ 2 ∂rho (L0 : E → ℝ) = 1 := by
  rw [rho_L0, integral_fun_fst (f := fun x : E => ⟪e, x⟫ ^ 2), probReal_univ, one_smul]
  have := SphereMoments.gauss_sq e
  simp only [real_inner_comm] at this ⊢
  rw [this, he, one_pow]

end coord

end RTS.LargeSquare
