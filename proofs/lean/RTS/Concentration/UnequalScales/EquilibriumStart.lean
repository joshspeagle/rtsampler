import RTS.Dynamics.PolarGaussian.SphereMoments
import RTS.Concentration.UnequalScales.LawOfTheState

/-!
# The normal target with different curvatures, and the start in equilibrium

This file belongs to `prop:f-unequal-steps`, the bias of the steps for unequal curvatures, in the second online appendix of the constant-speed
paper. The first part repeats the definitions of the laws of the paper word for word. The target is `π ∝ exp (-L)` with `L(x) = Σ_i l_i x_i² / 2`
(`potential`), where `l_i` is the curvature of the group of the coordinate `i`.

* `score_eq`: the score `-∇L` is the function `score` of the other files,
* `equilibrium_eq`: the start in equilibrium is the law `startLaw` of the other files.
-/

open Filter Topology Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Gradient

namespace RTS.UnequalScales

/-! ### The laws of the paper -/

section Laws

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The target** `π ∝ e^{-L}`: the law with the density `e^{-L(x)} / ∫ e^{-L}`. -/
noncomputable def target (L : E → ℝ) : Measure E := volume.tilted fun x => -L x

/-- **The law of a velocity with a uniform direction**: the velocity `v = √D u`, where `u` has the uniform law on the unit sphere, that is
the surface measure divided by the total surface. -/
noncomputable def uniformVelocity (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Measure E :=
  (((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere).map fun u : Metric.sphere (0 : E) 1 => √(dim E) • (u : E)

/-- **The start in equilibrium**: the position has the density `π`, and the velocity has a uniform direction and is independent of the
position. -/
noncomputable def equilibrium (L : E → ℝ) : Measure (State E) := (target L).prod (uniformVelocity E)

/-- The velocity `√D ξ / |ξ|` from a standard normal vector `ξ` has a uniform direction. -/
theorem uniformVelocity_eq [Nontrivial E] : uniformVelocity E = (stdGaussian E).map fun ξ => √(dim E) • ‖ξ‖⁻¹ • ξ := by
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  have k : Measurable fun u : Metric.sphere (0 : E) 1 => √(dim E) • (u : E) := by fun_prop
  have u : uniformVelocity E = (Sampler.unif E).map fun u : Metric.sphere (0 : E) 1 => √(dim E) • (u : E) := rfl
  rw [u, ← ProductStart.dir_law e, Measure.map_map k (ProductStart.dir_meas e)]
  refine Measure.map_congr ?_
  have ne : ∀ᵐ ξ ∂stdGaussian E, ξ ≠ 0 := by
    rw [← GaussianStart.withDensity_L0]
    exact (withDensity_absolutelyContinuous _ _).ae_le (Measure.ae_ne (volume : Measure E) 0)
  filter_upwards [ne] with ξ hξ
  rw [Function.comp_apply, ProductStart.dir_of e hξ]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- A probability law with the density `c exp f` is the tilted measure. -/
theorem tilted_of_density {f : E → ℝ} (mf : Measurable f) {c : ℝ} (c0 : 0 < c) {μ ν : Measure E} [IsProbabilityMeasure μ]
    (h : μ = ν.withDensity fun x => ENNReal.ofReal (c * exp (f x))) : μ = ν.tilted f := by
  have one : ∫⁻ x, ENNReal.ofReal (c * exp (f x)) ∂ν = 1 := by
    have := measure_univ (μ := μ)
    rwa [h, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at this
  have i : ∫ x, c * exp (f x) ∂ν = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => by positivity) (by fun_prop), one, ENNReal.toReal_one]
  rw [integral_const_mul] at i
  have e : ∫ x, exp (f x) ∂ν = c⁻¹ := eq_inv_of_mul_eq_one_right i
  rw [h, Measure.tilted, e]
  congr 1; funext x; rw [div_inv_eq_mul, mul_comm]

end Laws

/-! ### The normal target -/

variable {ι : Type*} {d : ℕ}

/-- **The target**: `L(x) = Σ_i l_i x_i² / 2`, where `l_i` is the curvature of the group of the coordinate `i`. -/
noncomputable def potential (l : ι → ℝ) (grp : Fin d → ι) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ i, l (grp i) * x i ^ 2 / 2

/-- **The score** `-∇L` of the normal target is `-Λ x`. -/
theorem score_eq (l : ι → ℝ) (grp : Fin d → ι) : (fun x => -∇ (potential l grp) x) = score l grp := by
  funext x
  have h : HasFDerivAt (potential l grp) (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (-score l grp x)) x := by
    have a : ∀ i ∈ Finset.univ, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => l (grp i) * y i ^ 2 / 2)
        ((l (grp i) * x i) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) x := fun i _ => by
      have p : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => y i) (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) x :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt
      refine (((p.pow 2).const_mul (l (grp i))).mul_const (1 / 2 : ℝ)).congr_of_eventuallyEq (.of_forall fun y => ?_) |>.congr_fderiv ?_
      · change l (grp i) * y i ^ 2 / 2 = l (grp i) * y i ^ 2 * (1 / 2); ring
      · ext w; simp; ring
    refine (HasFDerivAt.fun_sum a).congr_fderiv ?_
    ext w
    rw [_root_.sum_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [score]; ring
  rw [(hasGradientAt_iff_hasFDerivAt.mpr h).gradient, neg_neg]

/-- The scaling `x ↦ x_i / √l_i` as a linear equivalence. -/
noncomputable def scaleE {l : ι → ℝ} (hl : ∀ g, 0 < l g) (grp : Fin d → ι) : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun := scale l grp
  invFun x := WithLp.toLp 2 fun i => x i * √(l (grp i))
  map_add' x y := by ext i; simp [scale, add_div]
  map_smul' c x := by ext i; simp [scale, mul_div_assoc]
  left_inv x := by ext i; simp [scale, (sqrt_pos.mpr (hl (grp i))).ne']
  right_inv x := by ext i; simp [scale, (sqrt_pos.mpr (hl (grp i))).ne']

/-- The scaling multiplies all volumes by a positive number. -/
theorem scale_volume {l : ι → ℝ} (hl : ∀ g, 0 < l g) (grp : Fin d → ι) :
    ∃ c : ℝ, 0 < c ∧ (volume : Measure (EuclideanSpace ℝ (Fin d))).map (scale l grp) = ENNReal.ofReal c • volume := by
  have det : LinearMap.det (scaleE hl grp : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) ≠ 0 := (LinearEquiv.isUnit_det' _).ne_zero
  refine ⟨_, abs_pos.mpr (inv_ne_zero det), ?_⟩
  have v := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure (EuclideanSpace ℝ (Fin d))) det
  have co : ⇑(scaleE hl grp : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) = scale l grp := rfl
  rw [co] at v
  exact v

/-- The constant in the density of the standard normal law. -/
noncomputable def normalConst (d : ℕ) : ℝ := (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2 * log (2 * π)

theorem potential_scale {l : ι → ℝ} (hl : ∀ g, 0 < l g) (grp : Fin d → ι) (x : EuclideanSpace ℝ (Fin d)) :
    GaussianStart.L0 x = potential l grp (scale l grp x) + normalConst d := by
  rw [GaussianStart.L0, normalConst, EuclideanSpace.real_norm_sq_eq, potential, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change x i ^ 2 / 2 = l (grp i) * (x i / √(l (grp i))) ^ 2 / 2
  rw [div_pow, sq_sqrt (hl _).le, mul_div_cancel₀ _ (hl _).ne']

theorem potential_meas (l : ι → ℝ) (grp : Fin d → ι) : Measurable (potential l grp) := by unfold potential; fun_prop

/-- The mean of a function of the scaled standard normal vector is an integral with the weight `exp (-L)`. -/
theorem lintegral_scale {l : ι → ℝ} (hl : ∀ g, 0 < l g) (grp : Fin d → ι) {c : ℝ} (c0 : 0 < c)
    (vol : (volume : Measure (EuclideanSpace ℝ (Fin d))).map (scale l grp) = ENNReal.ofReal c • volume) {f : EuclideanSpace ℝ (Fin d) → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ y, f y ∂(stdGaussian (EuclideanSpace ℝ (Fin d))).map (scale l grp) =
      ∫⁻ y, ENNReal.ofReal (c * exp (-normalConst d) * exp (-potential l grp y)) * f y := by
  have ms := scale_meas l grp
  have mp := potential_meas l grp
  have m0 : Measurable fun y : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (exp (-(potential l grp y + normalConst d))) := by fun_prop
  have m1 : Measurable fun x : EuclideanSpace ℝ (Fin d) => ENNReal.ofReal (exp (-GaussianStart.L0 x)) := by
    have := GaussianStart.measurable_L0 (E := EuclideanSpace ℝ (Fin d)); fun_prop
  have s1 : ∫⁻ x, f (scale l grp x) ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (exp (-GaussianStart.L0 x)) * f (scale l grp x) := by
    rw [← GaussianStart.withDensity_L0]; exact lintegral_withDensity_eq_lintegral_mul _ m1 (hf.comp ms)
  have s2 : ∫⁻ y, ENNReal.ofReal (exp (-(potential l grp y + normalConst d))) * f y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).map (scale l grp) =
      ∫⁻ x, ENNReal.ofReal (exp (-(potential l grp (scale l grp x) + normalConst d))) * f (scale l grp x) := lintegral_map (m0.mul hf) ms
  rw [lintegral_map hf ms, s1, lintegral_congr fun x => by rw [potential_scale hl grp x], ← s2, vol, lintegral_smul_measure, smul_eq_mul]
  refine (lintegral_const_mul _ (m0.mul hf)).symm.trans (lintegral_congr fun y => ?_)
  change ENNReal.ofReal c * (ENNReal.ofReal (exp (-(potential l grp y + normalConst d))) * f y) = _
  have e : c * exp (-normalConst d) * exp (-potential l grp y) = c * exp (-(potential l grp y + normalConst d)) := by
    rw [mul_assoc, ← exp_add]; congr 2; ring
  rw [e, ENNReal.ofReal_mul c0.le, mul_assoc]

/-- **The normal target**: the scaled standard normal vector has the law with the density proportional to `exp (-L)`. -/
theorem target_eq {l : ι → ℝ} (hl : ∀ g, 0 < l g) (grp : Fin d → ι) : target (potential l grp) = (stdGaussian (EuclideanSpace ℝ (Fin d))).map (scale l grp) := by
  have ms := scale_meas l grp
  have mp := potential_meas l grp
  have pr : IsProbabilityMeasure ((stdGaussian (EuclideanSpace ℝ (Fin d))).map (scale l grp)) := (Measure.isProbabilityMeasure_map_iff ms.aemeasurable).mpr inferInstance
  obtain ⟨c, c0, vol⟩ := scale_volume hl grp
  refine (tilted_of_density (f := fun x => -potential l grp x) (c := c * exp (-normalConst d)) mp.neg (by positivity) ?_).symm
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  rw [lintegral_scale hl grp c0 vol hf]
  exact (lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf).symm

/-- **The start in equilibrium** for the normal target. -/
theorem equilibrium_eq {l : ι → ℝ} (hl : ∀ g, 0 < l g) (hd : 0 < d) (grp : Fin d → ι) : equilibrium (potential l grp) = startLaw l grp := by
  have nt : Nontrivial (EuclideanSpace ℝ (Fin d)) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hd)
  rw [equilibrium, target_eq hl, uniformVelocity_eq, startLaw, normalDraws, Measure.map_prod_map _ _ (scale_meas l grp) (by fun_prop)]
  rfl

end RTS.UnequalScales
