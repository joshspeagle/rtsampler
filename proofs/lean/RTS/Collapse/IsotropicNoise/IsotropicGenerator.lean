import RTS.Collapse.LowRankNoise.RankKCollapse

/-!
# The covariance of isotropic noise and the normalized law (paper: `prop:collapse`(ii), (iii))

`cov_smul_id`: the noise matrix `r I` has the covariance `r² I`. `prob` is the probability law proportional to `e^{-L} dx ⊗ Unif`.
`prob_dil`, `variance_dil`: for a Gaussian `e^{-L}` with mean `m` the law of `e^{-β L}` is the law of `e^{-L}` dilated about `m` by `β^{-1/2}`, so the
variances are larger by the factor `1 / β`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace RTS.AnisoIso

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm AnisoCollapse

section iso
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem cov_smul_id (r : ℝ) : cov (r • ContinuousLinearMap.id ℝ E) = r ^ 2 • ContinuousLinearMap.id ℝ E := by
  ext v
  refine ext_inner_left ℝ fun w => ?_
  change ⟪w, r • ContinuousLinearMap.adjoint (r • ContinuousLinearMap.id ℝ E) v⟫ = ⟪w, r ^ 2 • v⟫
  rw [real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right, real_inner_smul_right]
  change r * ⟪r • w, v⟫ = _
  rw [real_inner_smul_left]; ring

end iso

/-! ### The normalized law -/

section gaussian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- The probability law proportional to `e^{-L} dx ⊗ Unif`. -/
noncomputable def prob (L : E → ℝ) : Measure (Phase E) := (rho L Set.univ)⁻¹ • rho L

/-- Dilation of the position about `m`. -/
def dil (m : E) (r : ℝ) (z : Phase E) : Phase E := (m + r • (z.1 - m), z.2)

theorem measurable_dil (m : E) (r : ℝ) : Measurable (dil m r) := by
  unfold dil; fun_prop

theorem map_volume (m : E) {r : ℝ} (hr : 0 < r) :
    (volume : Measure E).map (fun x => m + r • (x - m)) = ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • volume := by
  have h1 : (volume : Measure E).map (fun x => x - m) = volume := (measurePreserving_sub_right volume m).map_eq
  have h3 : (volume : Measure E).map (fun x => m + x) = volume := (measurePreserving_add_left volume m).map_eq
  have e : (fun x : E => m + r • (x - m)) = (fun x => m + x) ∘ (fun x => r • x) ∘ fun x => x - m := rfl
  have ma : AEMeasurable (fun x : E => m + x) volume := (measurable_const_add m).aemeasurable
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) (by fun_prop), h1,
    Measure.map_addHaar_smul volume hr.ne', Measure.map_smul _ ma, h3]

/-- `L - L m` is homogeneous of degree two about `m`, as for a Gaussian density with mean `m`. -/
def Quadr (L : E → ℝ) (m : E) : Prop := ∀ (t : ℝ) (v : E), L (m + t • v) = L m + t ^ 2 * (L (m + v) - L m)

theorem lint_dil (m : E) {r : ℝ} (hr : 0 < r) {G : Phase E → ℝ≥0∞} (mG : Measurable G) :
    ∫⁻ z, G z ∂((volume : Measure E).prod (unif E)) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹|⁻¹ * ∫⁻ z, G (dil m r z) ∂((volume : Measure E).prod (unif E)) := by
  have q0 : 0 < |(r ^ Module.finrank ℝ E)⁻¹| := by positivity
  have h1 : ((volume : Measure E).prod (unif E)).map (dil m r) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| • (volume : Measure E).prod (unif E) := by
    have h2 := Measure.map_prod_map (volume : Measure E) (unif E)
      (by fun_prop : Measurable fun x : E => m + r • (x - m)) measurable_id
    rw [map_volume m hr, Measure.map_id, Measure.prod_smul_left] at h2
    exact h2.symm
  have h3 : ∫⁻ z, G (dil m r z) ∂((volume : Measure E).prod (unif E)) =
      ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹| * ∫⁻ z, G z ∂((volume : Measure E).prod (unif E)) := by
    rw [← lintegral_map mG (measurable_dil m r), h1, lintegral_smul_measure, smul_eq_mul]
  rw [h3, ← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr q0).le, inv_mul_cancel₀ q0.ne', ENNReal.ofReal_one, one_mul]

theorem weight_dil {L : E → ℝ} {m : E} (h : Quadr L m) {β r : ℝ} (hr : β * r ^ 2 = 1) (x : E) :
    exp (-(β * L (m + r • (x - m)))) = exp ((1 - β) * L m) * exp (-L x) := by
  have e1 : β * L (m + r • (x - m)) = L x - (1 - β) * L m := by
    have := h r (x - m)
    rw [add_sub_cancel] at this
    rw [this, mul_add, ← mul_assoc, hr]; ring
  rw [e1, ← exp_add]; congr 1; ring

theorem rho_dil {L : E → ℝ} (hL : Measurable L) {m : E} (h : Quadr L m) {β : ℝ} (hβ : 0 < β) :
    ∃ C : ℝ≥0∞, C ≠ 0 ∧ C ≠ ∞ ∧ rho (fun x => β * L x) = C • (rho L).map (dil m (√β)⁻¹) := by
  have hr : 0 < (√β)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hβ)
  have hr2 : β * (√β)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hβ.le]; exact mul_inv_cancel₀ hβ.ne'
  obtain ⟨r, er⟩ : ∃ r, r = (√β)⁻¹ := ⟨_, rfl⟩
  rw [← er] at hr hr2 ⊢
  have q0 : 0 < |(r ^ Module.finrank ℝ E)⁻¹|⁻¹ := by positivity
  have md : Measurable (dil m r) := measurable_dil m r
  have mβ : Measurable fun x => β * L x := hL.const_mul β
  refine ⟨ENNReal.ofReal |(r ^ Module.finrank ℝ E)⁻¹|⁻¹ * ENNReal.ofReal (exp ((1 - β) * L m)),
    mul_ne_zero (ENNReal.ofReal_pos.mpr q0).ne' (ENNReal.ofReal_pos.mpr (exp_pos _)).ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, ?_⟩
  refine Measure.ext_of_lintegral _ fun f mf => ?_
  have m1 : Measurable fun z : Phase E => ENNReal.ofReal (exp (-(β * L z.1))) * f z := by fun_prop
  have m2 : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1)) * f (dil m r z) :=
    (by fun_prop : Measurable fun z : Phase E => ENNReal.ofReal (exp (-L z.1))).mul (mf.comp md)
  have e0 : ∫⁻ z, f (dil m r z) ∂rho L =
      ∫⁻ z : Phase E, ENNReal.ofReal (exp (-L z.1)) * f (dil m r z) ∂((volume : Measure E).prod (unif E)) :=
    lintegral_rho hL (mf.comp md)
  rw [lintegral_smul_measure, lintegral_map mf md, lintegral_rho mβ mf, e0, smul_eq_mul, lint_dil m hr m1, mul_assoc,
    ← lintegral_const_mul _ m2]
  congr 1
  refine lintegral_congr fun z => ?_
  have e : ENNReal.ofReal (exp (-(β * L (dil m r z).1))) =
      ENNReal.ofReal (exp ((1 - β) * L m)) * ENNReal.ofReal (exp (-L z.1)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← weight_dil h hr2 z.1]; rfl
  rw [e, mul_assoc]

/-- `prop:collapse`(iii): for a Gaussian density `e^{-L}` with mean `m`, the probability law with the density
`e^{-β L}` is the law `e^{-L}` dilated about `m` by `β^{-1/2}`. -/
theorem prob_dil {L : E → ℝ} (hL : Measurable L) {m : E} (h : Quadr L m) {β : ℝ} (hβ : 0 < β) :
    prob (fun x => β * L x) = (prob L).map (dil m (√β)⁻¹) := by
  obtain ⟨C, C0, C1, e⟩ := rho_dil hL h hβ
  have md : Measurable (dil m (√β)⁻¹) := measurable_dil m _
  rw [prob, prob, e, Measure.map_smul _ md.aemeasurable, smul_smul]
  congr 1
  rw [_root_.smul_apply, Measure.map_apply md MeasurableSet.univ, Set.preimage_univ, smul_eq_mul,
    ENNReal.mul_inv (Or.inl C0) (Or.inl C1), mul_right_comm, ENNReal.inv_mul_cancel C0 C1, one_mul]

/-- `prop:collapse`(iii): every linear function of the position has under `e^{-β L}` the variance that it has
under `e^{-L}`, times `1 / β`. For `β = (k - 1) / (D - 1)` the factor is `(D - 1) / (k - 1)`. -/
theorem variance_dil {L : E → ℝ} (hL : Measurable L) {m : E} (h : Quadr L m) {β : ℝ} (hβ : 0 < β)
    [IsProbabilityMeasure (prob L)] (a : E) :
    Var[fun z : Phase E => ⟪a, z.1⟫; prob fun x => β * L x] = β⁻¹ * Var[fun z : Phase E => ⟪a, z.1⟫; prob L] := by
  have md : Measurable (dil m (√β)⁻¹) := measurable_dil m _
  have mf : Measurable fun z : Phase E => ⟪a, z.1⟫ := by fun_prop
  rw [prob_dil hL h hβ, variance_map mf.aemeasurable md.aemeasurable]
  have e : (fun z : Phase E => ⟪a, z.1⟫) ∘ dil m (√β)⁻¹ = fun z => (⟪a, m⟫ - (√β)⁻¹ * ⟪a, m⟫) + (√β)⁻¹ * ⟪a, z.1⟫ := by
    funext z
    simp only [Function.comp_apply, dil, inner_add_right, real_inner_smul_right, inner_sub_right]
    ring
  rw [e, variance_const_add (mf.const_mul _).aestronglyMeasurable, variance_const_mul, inv_pow, Real.sq_sqrt hβ.le]

end gaussian

end RTS.AnisoIso
