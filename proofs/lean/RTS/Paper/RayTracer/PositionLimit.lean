import RTS.Paper.RayTracer.WeakNoise
import RTS.Paper.RayTracer.Process
import RTS.Collapse.IsotropicNoise.StateNoiseFriction
import RTS.Collapse.LowRankNoise.CollapseLimitAdditions

/-!
# The limit of small steps for errors that depend on the position

This file proves the part (i) of the proposition in `NoiseByPosition.lean`. The estimates of the score are `s(y) + h^{-1/2} G(y) ζ` with a standard normal vector
`ζ` and a matrix `G(y)` that depends on the position.

**Where to look.** `diffusionOperator` describes the limit process, and `diffusion_limit` is the result. The last section translates stationary distributions of the
chain and their weak limits to the units of the archive, for `Collapse.lean`.

**Notation.** A matrix is a continuous linear map from `E` to `E`, and `ContinuousLinearMap.adjoint` is the transpose. The archive uses the unit vector `u = v/√D` and
the time in units of the length of the path. Its function `tang a φ` is the derivative of `φ` along the turn of `u` toward `a`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.Paper.RayTracer

set_option linter.unusedSectionVars false

/-! ### Definitions for the statement -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The part of `w` that is orthogonal to the velocity `v` of length `√D`. -/
noncomputable def across (v w : E) : E := w - (⟪v, w⟫ / dim E) • v

/-- **The derivative of `φ` along the turn** of the velocity `v` toward the vector `w`. -/
noncomputable def alongTurn (w : E) (φ : E → ℝ) (v : E) : ℝ := fderiv ℝ φ v (across v w)

/-- **The rate of change of the mean of `f`** along the diffusion in the state `z = (x, v)`. The position moves with `v`. The velocity turns toward the score as
in (1). It also turns toward the columns `G(x) e_j` of the noise matrix with independent random rates, which gives the second derivatives along these turns. The
factor `D/(D-1)` is the one in (1). -/
noncomputable def diffusionOperator [FiniteDimensional ℝ E] (s : E → E) (G : E → E →L[ℝ] E) (f : State E → ℝ) (z : State E) : ℝ :=
  fderiv ℝ f z (z.2, 0) + dim E / (dim E - 1) * alongTurn (s z.1) (fun v => f (z.1, v)) z.2 +
    (dim E / (dim E - 1)) ^ 2 / 2 *
      ∑ j, alongTurn (G z.1 (stdOrthonormalBasis ℝ E j)) (alongTurn (G z.1 (stdOrthonormalBasis ℝ E j)) fun v => f (z.1, v)) z.2

end Definitions

/-! ### The operator in the units of the archive -/

section Diffusion

open Sampler (Phase KK measurable_KK)
open AnisoKick (shear_KK proj quad)
open AnisoGenerator (up genG)
open AnisoInvariance (cov)
open AnisoLimitLaw (lfst)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem across_eq (hD : 2 ≤ Module.finrank ℝ E) (u w : E) : across (√(dim E) • u) w = proj u w := by
  have d0 := dim_pos hD
  rw [across, proj, real_inner_smul_left, smul_smul]
  congr 2
  rw [div_mul_eq_mul_div, mul_right_comm, mul_self_sqrt d0.le, mul_div_cancel_left₀ _ d0.ne']

theorem root_root : √√(dim E) ^ 2 = √(dim E) := sq_sqrt (sqrt_nonneg _)

/-- The derivative along a turn in both units. -/
theorem tang_scaled (hD : 2 ≤ Module.finrank ℝ E) (w : E) (φ : E → ℝ) (u : E) :
    RTS.tang w (fun y => φ (√(dim E) • y)) u = √(dim E) * alongTurn w φ (√(dim E) • u) := by
  rw [alongTurn, across_eq hD]
  change fderiv ℝ (fun y => φ (√(dim E) • y)) u (proj u w) = _
  rw [fderiv_comp_smul]
  rfl

theorem tang_twice (hD : 2 ≤ Module.finrank ℝ E) (w : E) (φ : E → ℝ) (u : E) :
    RTS.tang w (RTS.tang w fun y => φ (√(dim E) • y)) u = dim E * alongTurn w (alongTurn w φ) (√(dim E) • u) := by
  have e : (RTS.tang w fun y => φ (√(dim E) • y)) = √(dim E) • fun u => alongTurn w φ (√(dim E) • u) :=
    funext fun u => tang_scaled hD w φ u
  have k := tang_scaled hD w (alongTurn w φ) u
  rw [e]
  change fderiv ℝ (√(dim E) • fun u => alongTurn w φ (√(dim E) • u)) u (proj u w) = _
  rw [fderiv_const_smul_field, Pi.smul_apply]
  change √(dim E) * RTS.tang w (fun y => alongTurn w φ (√(dim E) • y)) u = _
  rw [k, ← mul_assoc, mul_self_sqrt (dim_pos hD).le]

/-- The operator of the limit in both units. -/
theorem operator_eq (hD : 2 ≤ Module.finrank ℝ E) (s : E → E) (G : E → E →L[ℝ] E) {f : State E → ℝ} (hf : ContDiff ℝ 3 f) (x : Phase E) :
    √(dim E) * AnisoGenerator.gen (1 / 2) (dim E - 1)⁻¹ √√(dim E) s G (fun p : E × E => f (p.1, √(dim E) • p.2)) (up x) =
      diffusionOperator s G f (ofUnit x) := by
  have d0 := dim_pos hD
  have d1 : 0 < dim E - 1 := by linarith [one_lt_dim hD]
  have rr : √(dim E) * √(dim E) = dim E := mul_self_sqrt d0.le
  have hu := Sampler.norm_dir x.2
  obtain ⟨F, hF⟩ : ∃ F, F = fun p : E × E => f (p.1, √(dim E) • p.2) := ⟨_, rfl⟩
  let Λ : E × E →L[ℝ] E × E := (ContinuousLinearMap.fst ℝ E E).prod (√(dim E) • ContinuousLinearMap.snd ℝ E E)
  have cF : ContDiff ℝ 2 F := hF ▸ (hf.of_le (by norm_num)).comp Λ.contDiff
  have c1 : ContDiff ℝ 1 F := cF.of_le one_le_two
  have cg : ContDiff ℝ 2 fun v => F (x.1, v) := cF.comp (contDiff_prodMk_right x.1)
  have sl : (fun v => F (x.1, v)) = fun v => f (x.1, √(dim E) • v) := by rw [hF]
  have move : fderiv ℝ F (up x) ((x.2 : E), 0) * √(dim E) = fderiv ℝ f (ofUnit x) ((ofUnit x).2, 0) := by
    have h : fderiv ℝ F (up x) = (fderiv ℝ f (Λ (up x))).comp Λ := by
      rw [hF]; exact (((hf.differentiable (by norm_num)) (Λ (up x))).hasFDerivAt.comp (up x) Λ.hasFDerivAt).fderiv
    have h' : fderiv ℝ F (up x) ((x.2 : E), 0) = fderiv ℝ f (ofUnit x) ((x.2 : E), √(dim E) • (0 : E)) := by rw [h]; rfl
    rw [h', smul_zero, mul_comm, ← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero]; rfl
  -- The first and the second derivative along a turn.
  have one : ∀ w, fderiv ℝ F (up x) (0, proj (x.2 : E) w) = √(dim E) * alongTurn w (fun v => f (x.1, v)) (ofUnit x).2 := fun w => by
    have t := tang_scaled hD w (fun v => f (x.1, v)) (x.2 : E)
    rw [← sl] at t
    exact (AnisoInvariance.slice_fderiv c1 x.1 (x.2 : E) (proj (x.2 : E) w)).symm.trans t
  have two : ∀ w, 2 * fderiv ℝ F (up x) (0, quad (1 / 2) (x.2 : E) w) +
      fderiv ℝ (fderiv ℝ F) (up x) (0, proj (x.2 : E) w) (0, proj (x.2 : E) w) =
        dim E * alongTurn w (alongTurn w fun v => f (x.1, v)) (ofUnit x).2 := fun w => by
    have k := AnisoInvariance.tang_tang cg w hu
    have k1 := AnisoInvariance.slice_fderiv c1 x.1 (x.2 : E) (quad (1 / 2) (x.2 : E) w)
    have k2 := AnisoInvariance.slice_second cF x.1 (x.2 : E) (proj (x.2 : E) w) (proj (x.2 : E) w)
    have t := tang_twice hD w (fun v => f (x.1, v)) (x.2 : E)
    rw [← sl, k, k2] at t
    change _ = fderiv ℝ F (up x) _ at k1
    change _ = dim E * alongTurn w (alongTurn w fun v => f (x.1, v)) (ofUnit x).2 at t
    rw [← t, ← k1, quad, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    change _ + fderiv ℝ (fderiv ℝ F) (up x) _ _ = fderiv ℝ (fderiv ℝ F) (up x) _ _ - _ - _
    ring
  have split : ((x.2 : E), (dim E - 1)⁻¹ • proj (x.2 : E) (s x.1) +
      ((dim E - 1)⁻¹ * √√(dim E)) ^ 2 • ∑ j, quad (1 / 2) (x.2 : E) (G x.1 (stdOrthonormalBasis ℝ E j))) =
      ((x.2 : E), (0 : E)) + (dim E - 1)⁻¹ • ((0 : E), proj (x.2 : E) (s x.1)) +
        ((dim E - 1)⁻¹ * √√(dim E)) ^ 2 • ∑ j, ((0 : E), quad (1 / 2) (x.2 : E) (G x.1 (stdOrthonormalBasis ℝ E j))) := by
    refine Prod.ext ?_ ?_ <;> simp [Prod.fst_sum, Prod.snd_sum]
  have g : AnisoGenerator.gen (1 / 2) (dim E - 1)⁻¹ √√(dim E) s G F (up x) = fderiv ℝ F (up x) ((x.2 : E), 0) +
      (dim E - 1)⁻¹ * fderiv ℝ F (up x) (0, proj (x.2 : E) (s x.1)) + ((dim E - 1)⁻¹ * √√(dim E)) ^ 2 / 2 *
        ∑ j, (2 * fderiv ℝ F (up x) (0, quad (1 / 2) (x.2 : E) (G x.1 (stdOrthonormalBasis ℝ E j))) +
          fderiv ℝ (fderiv ℝ F) (up x) (0, proj (x.2 : E) (G x.1 (stdOrthonormalBasis ℝ E j)))
            (0, proj (x.2 : E) (G x.1 (stdOrthonormalBasis ℝ E j)))) := by
    change fderiv ℝ F (up x) ((x.2 : E), (dim E - 1)⁻¹ • proj (x.2 : E) (s x.1) +
      ((dim E - 1)⁻¹ * √√(dim E)) ^ 2 • ∑ j, quad (1 / 2) (x.2 : E) (G x.1 (stdOrthonormalBasis ℝ E j))) + _ = _
    rw [split, map_add, map_add, map_smul, map_smul, map_sum, Finset.sum_add_distrib, ← Finset.mul_sum, smul_eq_mul, smul_eq_mul]
    change _ + ((dim E - 1)⁻¹ * √√(dim E)) ^ 2 / 2 * ∑ j, fderiv ℝ (fderiv ℝ F) (up x)
      (0, proj (x.2 : E) (G x.1 (stdOrthonormalBasis ℝ E j))) (0, proj (x.2 : E) (G x.1 (stdOrthonormalBasis ℝ E j))) = _
    ring
  rw [← hF, g, one]
  simp only [two]
  rw [← Finset.mul_sum, diffusionOperator, ← move, mul_pow, root_root]
  change _ = _ + dim E / (dim E - 1) * alongTurn (s x.1) (fun v => f (x.1, v)) (ofUnit x).2 + (dim E / (dim E - 1)) ^ 2 / 2 *
    ∑ j, alongTurn (G x.1 (stdOrthonormalBasis ℝ E j)) (alongTurn (G x.1 (stdOrthonormalBasis ℝ E j)) fun v => f (x.1, v)) (ofUnit x).2
  generalize alongTurn (s x.1) (fun v => f (x.1, v)) (ofUnit x).2 = P2
  generalize ∑ j, alongTurn (G x.1 (stdOrthonormalBasis ℝ E j)) (alongTurn (G x.1 (stdOrthonormalBasis ℝ E j)) fun v => f (x.1, v)) (ofUnit x).2 = P3
  generalize fderiv ℝ F (up x) ((x.2 : E), 0) = P1
  generalize √(dim E) = r at rr
  generalize dim E = D at rr d1 ⊢
  subst rr
  field_simp

variable [MeasurableSpace E] [BorelSpace E]

/-- **The means along the limit process** change at the rate given by the operator. -/
theorem forward_equation (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) {s : E → E} (hs : LocallyLipschitz s) {G : E → E →L[ℝ] E} (hG : LocallyLipschitz G)
    {f : State E → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) (t : ℝ≥0) {z : State E} (hz : ‖z.2‖ = √(dim E)) :
    ∫ y, f y ∂limitProcess e hs hG √√(dim E) t z - f z =
      ∫ r in (0 : ℝ)..t, ∫ y, diffusionOperator s G f y ∂limitProcess e hs hG √√(dim E) r.toNNReal z := by
  have r0 := root_pos hD
  obtain ⟨w, rfl⟩ := range_ofUnit hD hz
  have hF : ContDiff ℝ 3 fun p : E × E => f (p.1, √(dim E) • p.2) := hf.comp (contDiff_fst.prodMk (contDiff_snd.const_smul _))
  have cF : HasCompactSupport fun p : E × E => f (p.1, √(dim E) • p.2) :=
    cf.comp_homeomorph ((Homeomorph.refl E).prodCongr (Homeomorph.smulOfNeZero √(dim E) r0.ne') : E × E ≃ₜ E × E)
  have A := AnisoProcess.forward (measurable_KK (E := E)) shear_KK (dim E - 1)⁻¹ √√(dim E) (hs.comp lfst) (hG.comp lfst) hF cF (t * root E) w
  have on : ∀ (r : ℝ≥0) (φ : State E → ℝ), ∫ y, φ y ∂limitProcess e hs hG √√(dim E) r (ofUnit w) =
      ∫ x, φ (ofUnit x) ∂AnisoProcess.P measurable_KK shear_KK (dim E - 1)⁻¹ √√(dim E) (hs.comp lfst) (hG.comp lfst) (r * root E) w :=
    fun r φ => by rw [limitProcess, lift_ofUnit hD, (ofUnit_emb hD).integral_map]
  rw [on]
  refine Eq.trans A ?_
  have c1 : ((t * root E : ℝ≥0) : ℝ) = t * √(dim E) := by rw [NNReal.coe_mul]; rfl
  have sub : ∀ φ : ℝ → ℝ, ∫ r in (0 : ℝ)..(t * √(dim E)), φ r = ∫ r in (0 : ℝ)..t, √(dim E) * φ (r * √(dim E)) := fun φ => by
    have k := intervalIntegral.smul_integral_comp_mul_right (f := φ) (a := 0) (b := (t : ℝ)) √(dim E)
    rw [zero_mul, smul_eq_mul] at k
    rw [← k, intervalIntegral.integral_const_mul]
  rw [c1, sub]
  refine intervalIntegral.integral_congr fun r _ => ?_
  have c2 : (r * √(dim E)).toNNReal = r.toNNReal * root E := by
    rw [Real.toNNReal_mul' (sqrt_nonneg _)]
    congr 1
    exact Real.toNNReal_of_nonneg _
  rw [on, c2, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x => operator_eq hD s G hf x)

/-- A kernel on the states with the speed `√D` keeps a distribution if and only if it does so in the units of the archive. -/
theorem lift_invariant_iff (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) {κ : Kernel (Phase E) (Phase E)} {μ : Measure (Phase E)} :
    (lift e κ).Invariant (μ.map ofUnit) ↔ κ.Invariant μ := by
  refine ⟨fun h => ?_, lift_invariant hD e⟩
  refine (ofUnit_emb hD).map_injective ?_
  refine Eq.trans (Measure.ext fun A hA => ?_) h.def
  rw [Measure.bind_apply hA (lift e κ).measurable.aemeasurable, lintegral_map (Kernel.measurable_coe _ hA) ofUnit_meas,
    Measure.map_apply ofUnit_meas hA, Measure.bind_apply (ofUnit_meas hA) κ.measurable.aemeasurable]
  exact lintegral_congr fun x => by rw [lift_ofUnit hD, Measure.map_apply ofUnit_meas hA]

theorem equilibrium_prob {L : E → ℝ} (hL : Integrable fun x => exp (-L x)) [Nontrivial E] : IsProbabilityMeasure (equilibrium L) := by
  have pT : IsProbabilityMeasure (target L) := isProbabilityMeasure_tilted hL
  rw [equilibrium, uniformVelocity_eq, prod_ofUnit]
  exact (Measure.isProbabilityMeasure_map_iff ofUnit_meas.aemeasurable).mpr inferInstance

/-- The limit process keeps the speed `√D`. -/
theorem limitProcess_speed (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) {s : E → E} {K : E → E →L[ℝ] E} (hs : LocallyLipschitz s) (hK : LocallyLipschitz K)
    (τ : ℝ) (t : ℝ≥0) {z : State E} (hz : ‖z.2‖ = √(dim E)) : ∀ᵐ y ∂limitProcess e hs hK τ t z, ‖y.2‖ = √(dim E) := by
  obtain ⟨w, rfl⟩ := range_ofUnit hD hz
  rw [limitProcess, lift_ofUnit hD]
  exact (ae_map_iff ofUnit_meas.aemeasurable speed_set).mpr (.of_forall speed_ofUnit)

/-- **The limit of small steps** for the errors `h^{-1/2} G(y) ζ`, and when it keeps the distribution in Proposition 1(i). -/
theorem diffusion_limit (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (cL : ContDiff ℝ 2 L) (iL : Integrable fun x => exp (-L x))
    {G : E → E →L[ℝ] E} (hG : LocallyLipschitz G) :
    ∃ P : ℝ≥0 → Kernel (State E) (State E), MarkovProcess P ∧
      (∀ (t : ℝ≥0) (z : State E), ‖z.2‖ = √(dim E) → ∀ᵐ y ∂P t z, ‖y.2‖ = √(dim E)) ∧
      (∀ (start : Measure (State E)) [IsProbabilityMeasure start], (∀ᵐ z ∂start, ‖z.2‖ = √(dim E)) →
        ConvergesTo (fun h => pass h 0 fun ζ y => score L y + (√h)⁻¹ • G y ζ) (normalDraws E) start P) ∧
      ((∀ t, (P t).Invariant (equilibrium L)) ↔ ∀ x, ∃ a : ℝ, G x ∘L ContinuousLinearMap.adjoint (G x) = a • ContinuousLinearMap.id ℝ E) ∧
      ∀ f : State E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f → ∀ (t : ℝ≥0) (z : State E), ‖z.2‖ = √(dim E) →
        ∫ y, f y ∂P t z - f z = ∫ r in (0 : ℝ)..t, ∫ y, diffusionOperator (score L) G f y ∂P r.toNNReal z := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  have r0 := root_pos hD
  have d1 : 0 < dim E - 1 := by linarith [one_lt_dim hD]
  have cN : ContDiff ℝ 2 (normalized L) := cL.add contDiff_const
  have sN : score (normalized L) = score L := by funext x; rw [score, score, gradient_normalized]
  have gr : ∀ x w, fderiv ℝ (normalized L) x w = -⟪score L x, w⟫ := fun x w => by
    rw [← sN, score, inner_neg_left, neg_neg, gradient, InnerProductSpace.toDual_symm_apply]
  have hs : FlowInvariance.Score (normalized L) (score L) := AnisoLimitCollapse.score_of cN gr
  have pr : IsProbabilityMeasure (Sampler.rho (normalized L)) := by
    refine (Measure.isProbabilityMeasure_map_iff (ofUnit_meas (E := E)).aemeasurable).mp ?_
    rw [← equilibrium_normalized iL]; exact equilibrium_prob iL
  refine ⟨limitProcess e hs.lip hG √√(dim E), limitProcess_markov hD e _ _ _, fun t _ hz => limitProcess_speed hD e _ _ _ t hz, fun start _ sp h h0 => ?_, ?_, fun f hf cf t z hz =>
    forward_equation hD e hs.lip hG hf cf t hz⟩
  · have A := converges hD e hs.lip hG √√(dim E) start sp h h0
    have eF : ∀ i, pass (h i) 0 (fun ζ y => score L y + (√(h i))⁻¹ • G y ζ) =
        pass (h i) 0 fun ζ y => score L y + (√√(dim E) / √(h i * √(dim E))) • G y ζ := fun i => by
      have q : √√(dim E) / √(h i * √(dim E)) = (√(h i))⁻¹ := by
        rw [sqrt_mul (h0 i).le, mul_comm, ← div_div, div_self (sqrt_pos.mpr r0).ne', one_div]
      rw [q]
    simp only [eF]
    exact A
  · have eL : (fun x => (dim E - 1)⁻¹ * Sampler.cod E * normalized L x) = normalized L := by
      funext x
      rw [cod_eq hD, inv_mul_cancel₀ d1.ne', one_mul]
    have fin : IsFiniteMeasure (Sampler.rho fun x => (dim E - 1)⁻¹ * Sampler.cod E * normalized L x) := by rw [eL]; infer_instance
    have k := AnisoLimitLaw.keeps_iff (measurable_KK (E := E)) shear_KK (dim E - 1)⁻¹ √√(dim E) hs hG
      (mul_ne_zero (inv_pos.mpr d1).ne' (sqrt_pos.mpr r0).ne') (by linarith [one_lt_dim hD] : dim E ≠ 2 * (1 / 2))
    rw [eL] at k
    refine Iff.trans ?_ k
    rw [equilibrium_normalized iL]
    refine ⟨fun h t => ?_, fun h t => (lift_invariant_iff hD e).mpr (h _)⟩
    have rE : root E ≠ 0 := fun h => r0.ne' (congrArg NNReal.toReal h)
    have h1 := (lift_invariant_iff hD e).mp (h (t / root E))
    rwa [div_mul_cancel₀ _ rE] at h1

end Diffusion

/-! ### Stationary distributions and their weak limits in the units of the archive -/

section Stationary

open Sampler (Phase KK)
open AnisoGenerator (stepG)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem ofUnit_closed (hD : 2 ≤ Module.finrank ℝ E) : IsClosedEmbedding (ofUnit : Phase E → State E) :=
  IsClosedEmbedding.id.prodMap ((Homeomorph.smulOfNeZero √(dim E) (root_pos hD).ne').isClosedEmbedding.comp
    Metric.isClosed_sphere.isClosedEmbedding_subtypeVal)

/-- **Weak limits of distributions on a closed subset** come from weak limits in this subset. -/
theorem weak_limit {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [NormalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [HasOuterApproxClosed Y] {J : X → Y} (hJ : IsClosedEmbedding J) {μs : ℕ → ProbabilityMeasure X} {νs : ℕ → ProbabilityMeasure Y}
    (hs : ∀ i, (νs i : Measure Y) = (μs i : Measure X).map J) {ν : ProbabilityMeasure Y} (h : Tendsto νs atTop (𝓝 ν)) :
    ∃ μ : ProbabilityMeasure X, (ν : Measure Y) = (μ : Measure X).map J ∧ Tendsto μs atTop (𝓝 μ) := by
  have mJ := hJ.measurableEmbedding
  have one : ∀ i, (νs i : Measure Y) (Set.range J) = 1 := fun i => by
    rw [hs, mJ.map_apply, Set.preimage_range, measure_univ]
  have full : (ν : Measure Y) (Set.range J) = 1 := by
    refine le_antisymm prob_le_one ?_
    have := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hJ.isClosed_range
    simpa only [one, limsup_const] using this
  have back : ((ν : Measure Y).comap J).map J = ν := by
    rw [mJ.map_comap]
    exact Measure.restrict_eq_self_of_ae_mem ((prob_compl_eq_zero_iff hJ.isClosed_range.measurableSet).mpr full)
  have p : IsProbabilityMeasure ((ν : Measure Y).comap J) := by
    refine (Measure.isProbabilityMeasure_map_iff mJ.measurable.aemeasurable).mp ?_
    rw [back]; infer_instance
  refine ⟨(⟨(ν : Measure Y).comap J, p⟩ : ProbabilityMeasure X), back.symm, ?_⟩
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto] at h
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  obtain ⟨g, -, hg⟩ := BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding f hJ
  have e : ∀ x, f x = g (J x) := fun x => (congrFun hg x).symm
  have k1 : ∀ i, ∫ x, f x ∂(μs i : Measure X) = ∫ y, g y ∂(νs i : Measure Y) := fun i => by
    rw [hs, mJ.integral_map]; simp only [e]
  have k2 : ∫ x, f x ∂((ν : Measure Y).comap J) = ∫ y, g y ∂(ν : Measure Y) := by
    nth_rewrite 2 [← back]
    rw [mJ.integral_map]; simp only [e]
  simp only [k1]
  change Tendsto _ atTop (𝓝 (∫ x, f x ∂((ν : Measure Y).comap J)))
  rw [k2]
  exact h g

theorem pass_field_meas {s : E → E} {K : E → E →L[ℝ] E} (hs : LocallyLipschitz s) (hK : LocallyLipschitz K) (h τ : ℝ) :
    Measurable fun q : State E × (E × E) => pass h 0 (fun ζ y => s y + (τ / √(h * √(dim E))) • K y ζ) q.1 q.2 := by
  have c : Continuous fun p : E × E => s p.2 + (τ / √(h * √(dim E))) • K p.2 p.1 :=
    (hs.continuous.comp continuous_snd).add (((hK.continuous.comp continuous_snd).clm_apply continuous_fst).const_smul _)
  exact pass_meas h 0 c.measurable

theorem step_field_meas (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) {s : E → E} {K : E → E →L[ℝ] E} (hs : LocallyLipschitz s)
    (hK : LocallyLipschitz K) (τ : ℝ) :
    Measurable fun p : Phase E × E => stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ (h * √(dim E)) p.1 p.2 := by
  refine (ofUnit_emb hD).measurable_comp_iff.mp ?_
  have e : (ofUnit ∘ fun p : Phase E × E => stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ (h * √(dim E)) p.1 p.2) =
      fun p => pass h 0 (fun ζ y => s y + (τ / √(h * √(dim E))) • K y ζ) (ofUnit p.1) (p.2, 0) :=
    funext fun p => (pass_field hD h0 s K τ p.1 (p.2, 0)).symm
  rw [e]
  exact (pass_field_meas hs hK h τ).comp ((ofUnit_meas.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const))

/-- Stationary distributions of the paper as stationary distributions of the archive. -/
theorem stationary_field (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) {s : E → E} {K : E → E →L[ℝ] E} (hs : LocallyLipschitz s)
    (hK : LocallyLipschitz K) (τ : ℝ) {μ : Measure (State E)}
    (st : StationaryLaw (pass h 0 fun ζ y => s y + (τ / √(h * √(dim E))) • K y ζ) (normalDraws E) μ) :
    ∃ μ' : Measure (Phase E), IsProbabilityMeasure μ' ∧
      AnisoKernel.Stationary (stdGaussian E) (stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ (h * √(dim E))) μ' ∧ μ = μ'.map ofUnit := by
  have mS := step_field_meas hD h0 hs hK τ
  obtain ⟨μ', p', st', e⟩ := (stationary_iff (F' := fun z (ω : E × E) => stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ
    (h * √(dim E)) z ω.1) (ofUnit_emb hD) speed_ofUnit (fun z hz => range_ofUnit hD hz) (mS.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
      (pass_field_meas hs hK h τ) fun z ω => pass_field hD h0 s K τ z ω).mp st
  refine ⟨μ', p', ?_, e⟩
  have q : μ'.prod (stdGaussian E) = (μ'.prod (normalDraws E)).map (Prod.map id Prod.fst) := by
    have := Measure.map_prod_map μ' (normalDraws E) measurable_id (measurable_fst (α := E) (β := E))
    rw [Measure.map_id, normalDraws, (measurePreserving_fst (μ := stdGaussian E) (ν := stdGaussian E)).map_eq] at this
    exact this
  rw [AnisoKernel.Stationary, q, Measure.map_map mS (measurable_id.prodMap measurable_fst)]
  exact st'

end Stationary

end RTS.Paper.RayTracer
