import RTS.Paper.RayTracer.WeakNoise
import RTS.Paper.RayTracer.Process
import RTS.Collapse.IsotropicNoise.StateNoiseFriction
import RTS.Collapse.LowRankNoise.CollapseLimitAdditions
import RTS.Bias.ReferenceSamplers.ConstantFrictionUniform

/-!
# State-dependent isotropic noise (`prop:position`, Proposition 10)

The paper:

> **Proposition 10 (State-dependent isotropic noise).** Replace the constant noise amplitude in (7) with state-dependent isotropic errors
> `σ(x) ζ`, where `ζ ~ N(0, I)` is drawn independently at each step.
>
> (i) Let `π` be regular, let `σ(x) = h^{-1/2} g(x)` for a bounded Lipschitz function `g`, and run the unrefreshed ray tracer from `ρ`. As
> `h → 0` at fixed `D`, the chain converges in finite-dimensional distributions to a diffusion that leaves `ρ` invariant.
>
> (ii) Let `π = N(0, I)` and `σ(x)² = σ̄² φ_β(x₁)` with slope `0 < β ≤ 1` and `φ_β(z) = c_β exp(max{-2, min{2, β z - ½ β²}})`, where `c_β`
> normalizes `E_π φ_β(x₁) = 1`. Run SGHMC with average-calibrated friction `γ = σ̄² h/2` and zero added noise. For fixed `γ` and all
> sufficiently small `h`, stationary distributions exist and every stationary distribution satisfies
> `E(x₁³ - 3 x₁) = (4 γ²/(2 γ² + 1)) β + O(β³ + h)`. (26)

Here `ρ` is the distribution in Proposition 1(i). The function `φ_β` is written `T_β` below.

**Where to look.** `noisyAt` is a score with errors of the size `σ(x)`, `diffusionOperator` describes the diffusion in part (i), `noiseProfile` is `φ_β`,
`sghmcAt` is the step of SGHMC, and `noise_by_position` at the end is the proposition. Regular targets are defined in `WeakNoise.lean`, and convergence in
finite-dimensional distributions is defined in `Process.lean`. The Online Supplement states part (ii) for every function with the conditions `Profile`
(`prop:s-profile`), and this is `noise_by_position_general`.

**Notation.** `equilibrium L` is the distribution in Proposition 1(i). A coordinate `x₁` is `⟪a, x⟫` with a vector `a` of length one. `gaussianReal 0 1` is the
standard normal distribution on the real numbers, and `σ₀` stands for `σ̄`.

**Differences from the paper.**
* "A diffusion" is written out: a Markov process whose means change at the rate that a differential operator of the second order gives. This operator contains
  the velocity, the turn toward the score, and the Laplace operator of the sphere of velocities with the factor `(D/(D-1))² g(x)²/2`, where `g(x)²/2` is the
  noise friction at `x`.
* The proof of the part (i) does not need that `g` is bounded.
* The constant `c_β` is written as one over the mean of the exponential function. `noiseProfile_mean` says that `T_β(x₁)` then has the mean one.
* `O(β³ + h)` is a bound `C (β³ + h)` for all `h ≤ h₀`. The numbers `C` and `h₀` depend on `γ` and `D`, and they do not depend on `β` and `h`. In the general
  version they also depend on the number `A` of the conditions.

**The conditions can hold.** The function `g` of `field_example` satisfies the conditions of the part (i). The conditions of the part (ii) are conditions on
numbers, for example `σ₀ = √(2 γ/h)`, and the function `T_β` satisfies the general conditions `Profile` (`noiseProfile_conditions`).
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.Paper.RayTracer

set_option linter.unusedSectionVars false

/-! ### Definitions for the statement -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **The score with errors that depend on the position**, `ŝ(y) = s(y) + σ(y) ζ`. -/
def noisyAt (s : E → E) (σ : E → ℝ) (ζ y : E) : E := s y + σ y • ζ

/-- The part of `w` that is orthogonal to the velocity `v` of length `√D`. -/
noncomputable def across (v w : E) : E := w - (⟪v, w⟫ / dim E) • v

/-- **The Laplace operator of the sphere** of all velocities with the length `√D`, for a function `φ` of the velocity. -/
noncomputable def sphereLaplacian [FiniteDimensional ℝ E] (φ : E → ℝ) (v : E) : ℝ :=
  ∑ i, fderiv ℝ (fderiv ℝ φ) v (across v (stdOrthonormalBasis ℝ E i)) (across v (stdOrthonormalBasis ℝ E i)) - (dim E - 1) / dim E * fderiv ℝ φ v v

/-- **The rate of change of the mean of `f`** along the diffusion in the state `z = (x, v)`: the position moves with `v`, the velocity turns toward the score as
in (1), and it diffuses on the sphere. The number `g(x)²/2` is the noise friction `σ(x)² h/2`, and `(D/(D-1))²` comes from the factor `D/(D-1)` in (1). -/
noncomputable def diffusionOperator [FiniteDimensional ℝ E] (s : E → E) (g : E → ℝ) (f : State E → ℝ) (z : State E) : ℝ :=
  fderiv ℝ f z (z.2, 0) + dim E / (dim E - 1) * fderiv ℝ f z (0, across z.2 (s z.1)) +
    (dim E / (dim E - 1)) ^ 2 * (g z.1 ^ 2 / 2) * sphereLaplacian (fun v => f (z.1, v)) z.2

/-- **The function** `T_β(z) = c_β exp(max{-2, min{2, β z - ½ β²}})` of the part (ii). The constant `c_β` is one over the mean of the exponential function under
`N(0, 1)`, so that `T_β(x₁)` has the mean one. -/
noncomputable def noiseProfile (β z : ℝ) : ℝ :=
  (∫ y, exp (max (-2) (min 2 (β * y - β ^ 2 / 2))) ∂gaussianReal 0 1)⁻¹ * exp (max (-2) (min 2 (β * z - β ^ 2 / 2)))

/-- **A step of SGHMC** for `N(0, I)` with the friction `γ` and without added noise, from `z = (x, v)`: `x' = x + h v` and `v' = (1 - γ h) v + h ŝ(x')`. -/
noncomputable def sghmcAt (h γ : ℝ) (σ : E → ℝ) (z : State E) (ζ : E) : State E :=
  (z.1 + h • z.2, (1 - γ * h) • z.2 + h • noisyAt (fun y => -y) σ ζ (z.1 + h • z.2))

/-- **General conditions on a function `T_β`** in place of `noiseProfile β`, for the statement of the Online Supplement: it is continuous with values between
zero and `A`, it has the mean one under `N(0, 1)`, and it is close to `1 + β z + (β²/2)(z² - 1) + (β³/6)(z³ - 3 z)`. -/
structure Profile (A β : ℝ) (T : ℝ → ℝ) : Prop where
  continuous : Continuous T
  nonneg : ∀ z, 0 ≤ T z
  le : ∀ z, T z ≤ A
  mean : ∫ z, T z ∂gaussianReal 0 1 = 1
  near : ∀ z, |T z - 1 - β * z - β ^ 2 / 2 * (z ^ 2 - 1) - β ^ 3 / 6 * (z ^ 3 - 3 * z)| ≤ A * β ^ 4 * (1 + |z|) ^ A

end Definitions

/-! ### From the archive to these definitions -/

section Diffusion

open Sampler (Phase KK measurable_KK)
open AnisoKick (shear_KK proj)
open AnisoGenerator (up genG)
open AnisoLimitLaw (lfst)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem across_eq (hD : 2 ≤ Module.finrank ℝ E) (u w : E) : across (√(dim E) • u) w = proj u w := by
  have d0 := dim_pos hD
  rw [across, proj, real_inner_smul_left, smul_smul]
  congr 2
  rw [div_mul_eq_mul_div, mul_right_comm, mul_self_sqrt d0.le, mul_div_cancel_left₀ _ d0.ne']

theorem second_scaled {φ : E → ℝ} (r : ℝ) (u a b : E) :
    fderiv ℝ (fderiv ℝ fun w => φ (r • w)) u a b = r ^ 2 * fderiv ℝ (fderiv ℝ φ) (r • u) a b := by
  have e : fderiv ℝ (fun w => φ (r • w)) = fun w => r • fderiv ℝ φ (r • w) := funext fun w => fderiv_comp_smul r
  rw [e]
  have e2 : (fun w => r • fderiv ℝ φ (r • w)) = r • fun w => fderiv ℝ φ (r • w) := rfl
  rw [e2, fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul]
  change r * (r * fderiv ℝ (fderiv ℝ φ) (r • u) a b) = _
  ring

/-- The Laplace operator of the unit sphere is that of the sphere of radius `√D` with the factor `D`. -/
theorem lap_scaled (hD : 2 ≤ Module.finrank ℝ E) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ) {u : E} (hu : ‖u‖ = 1) :
    AnisoIso.lap (fun w => φ (√(dim E) • w)) u = dim E * sphereLaplacian φ (√(dim E) • u) := by
  have d0 := dim_pos hD
  have c : ContDiff ℝ 2 fun w => φ (√(dim E) • w) := hφ.comp (contDiff_const_smul _)
  rw [AnisoIso.lap_eq c hu, sphereLaplacian]
  simp only [across_eq hD, second_scaled, sq_sqrt d0.le]
  rw [← Finset.mul_sum, fderiv_comp_smul, map_smul, mul_sub]
  congr 1
  change (dim E - 1) * (√(dim E) * fderiv ℝ φ (√(dim E) • u) u) = dim E * ((dim E - 1) / dim E * (√(dim E) * fderiv ℝ φ (√(dim E) • u) u))
  field_simp

theorem root_root : √√(dim E) ^ 2 = √(dim E) := sq_sqrt (sqrt_nonneg _)

/-- The operator of the limit in both units. -/
theorem operator_eq (hD : 2 ≤ Module.finrank ℝ E) (s : E → E) (g : E → ℝ) {f : State E → ℝ} (hf : ContDiff ℝ 3 f) (x : Phase E) :
    √(dim E) * AnisoGenerator.gen (1 / 2) (dim E - 1)⁻¹ √√(dim E) s (fun y => g y • ContinuousLinearMap.id ℝ E)
      (fun p : E × E => f (p.1, √(dim E) • p.2)) (up x) = diffusionOperator s g f (ofUnit x) := by
  have d0 := dim_pos hD
  have d1 : 0 < dim E - 1 := by linarith [one_lt_dim hD]
  have rr : √(dim E) * √(dim E) = dim E := mul_self_sqrt d0.le
  let Λ : E × E →L[ℝ] E × E := (ContinuousLinearMap.fst ℝ E E).prod (√(dim E) • ContinuousLinearMap.snd ℝ E E)
  have cF : ContDiff ℝ 3 fun p : E × E => f (p.1, √(dim E) • p.2) := hf.comp Λ.contDiff
  have dF : ∀ a b : E, fderiv ℝ (fun p : E × E => f (p.1, √(dim E) • p.2)) (up x) (a, b) = fderiv ℝ f (ofUnit x) (a, √(dim E) • b) := fun a b => by
    have h := (((hf.differentiable (by norm_num)) (Λ (up x))).hasFDerivAt.comp (up x) Λ.hasFDerivAt).fderiv
    have h' : fderiv ℝ (fun p : E × E => f (p.1, √(dim E) • p.2)) (up x) = (fderiv ℝ f (Λ (up x))).comp Λ := h
    rw [h']; rfl
  have cov : AnisoInvariance.cov ((fun y => g y • ContinuousLinearMap.id ℝ E) x.1) = g x.1 ^ 2 • ContinuousLinearMap.id ℝ E := AnisoIso.cov_smul_id (g x.1)
  rw [AnisoIso.iso_gen (1 / 2) (dim E - 1)⁻¹ √√(dim E) s (K := fun y => g y • ContinuousLinearMap.id ℝ E) cov (cF.of_le (by norm_num)), dF, dF]
  have cx : ContDiff ℝ 2 fun v : E => f (x.1, v) := (hf.of_le (by norm_num)).comp (contDiff_prodMk_right x.1)
  have l := lap_scaled hD cx (Sampler.norm_dir x.2)
  have l' : AnisoIso.lap (fun v => (fun p : E × E => f (p.1, √(dim E) • p.2)) (x.1, v)) (x.2 : E) =
      dim E * sphereLaplacian (fun v => f (x.1, v)) (√(dim E) • (x.2 : E)) := l
  rw [l', diffusionOperator]
  have a1 : fderiv ℝ f (ofUnit x) ((ofUnit x).2, 0) = √(dim E) * fderiv ℝ f (ofUnit x) ((x.2 : E), √(dim E) • 0) := by
    rw [smul_zero, ← smul_eq_mul, ← map_smul, Prod.smul_mk, smul_zero]; rfl
  have a2 : fderiv ℝ f (ofUnit x) (0, across (ofUnit x).2 (s (ofUnit x).1)) * √(dim E) =
      fderiv ℝ f (ofUnit x) (0, √(dim E) • proj (x.2 : E) (s x.1)) := by
    rw [show across (ofUnit x).2 (s (ofUnit x).1) = proj (x.2 : E) (s x.1) from across_eq hD _ _, mul_comm, ← smul_eq_mul, ← map_smul,
      Prod.smul_mk, smul_zero]
  rw [a1, ← a2, mul_pow, root_root]
  change _ = _ + dim E / (dim E - 1) * fderiv ℝ f (ofUnit x) (0, across (ofUnit x).2 (s (ofUnit x).1)) +
    (dim E / (dim E - 1)) ^ 2 * (g x.1 ^ 2 / 2) * sphereLaplacian (fun v => f (x.1, v)) (√(dim E) • (x.2 : E))
  generalize fderiv ℝ f (ofUnit x) (0, across (ofUnit x).2 (s (ofUnit x).1)) = P2
  generalize sphereLaplacian (fun v => f (x.1, v)) (√(dim E) • (x.2 : E)) = P3
  have b1 : √(dim E) * ((dim E - 1)⁻¹ * (P2 * √(dim E))) = dim E / (dim E - 1) * P2 := by
    rw [show √(dim E) * ((dim E - 1)⁻¹ * (P2 * √(dim E))) = √(dim E) * √(dim E) * (dim E - 1)⁻¹ * P2 by ring, rr]; rfl
  have b2 : √(dim E) * ((dim E - 1)⁻¹ ^ 2 * √(dim E) / 2 * g x.1 ^ 2 * (dim E * P3)) = (dim E / (dim E - 1)) ^ 2 * (g x.1 ^ 2 / 2) * P3 := by
    rw [show √(dim E) * ((dim E - 1)⁻¹ ^ 2 * √(dim E) / 2 * g x.1 ^ 2 * (dim E * P3)) =
      √(dim E) * √(dim E) * (dim E - 1)⁻¹ ^ 2 / 2 * g x.1 ^ 2 * (dim E * P3) by ring, rr]
    field_simp
  rw [mul_add, mul_add, b1, b2]

variable [MeasurableSpace E] [BorelSpace E]

theorem ll_id {g : E → ℝ} (hg : LocallyLipschitz g) : LocallyLipschitz fun y : E => g y • ContinuousLinearMap.id ℝ E := BiasNoise.ll_smul_id hg

/-- **The means along the limit process** change at the rate given by the operator. -/
theorem forward_equation (hD : 2 ≤ Module.finrank ℝ E) (e : Dir E) {s : E → E} (hs : LocallyLipschitz s) {g : E → ℝ} (hg : LocallyLipschitz g)
    {f : State E → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) (t : ℝ≥0) {z : State E} (hz : ‖z.2‖ = √(dim E)) :
    ∫ y, f y ∂limitProcess e hs (ll_id hg) √√(dim E) t z - f z =
      ∫ r in (0 : ℝ)..t, ∫ y, diffusionOperator s g f y ∂limitProcess e hs (ll_id hg) √√(dim E) r.toNNReal z := by
  have r0 := root_pos hD
  obtain ⟨w, rfl⟩ := range_ofUnit hD hz
  let Λ : E × E → E × E := fun p => (p.1, √(dim E) • p.2)
  have cΛ : ContDiff ℝ 3 Λ := contDiff_fst.prodMk (contDiff_snd.const_smul _)
  have hF : ContDiff ℝ 3 fun p : E × E => f (p.1, √(dim E) • p.2) := hf.comp cΛ
  have cF : HasCompactSupport fun p : E × E => f (p.1, √(dim E) • p.2) :=
    cf.comp_homeomorph ((Homeomorph.refl E).prodCongr (Homeomorph.smulOfNeZero √(dim E) r0.ne') : E × E ≃ₜ E × E)
  have A := AnisoProcess.forward (measurable_KK (E := E)) shear_KK (dim E - 1)⁻¹ √√(dim E) (hs.comp lfst) ((ll_id hg).comp lfst) hF cF (t * root E) w
  have on : ∀ (r : ℝ≥0) (φ : State E → ℝ), ∫ y, φ y ∂limitProcess e hs (ll_id hg) √√(dim E) r (ofUnit w) =
      ∫ x, φ (ofUnit x) ∂AnisoProcess.P measurable_KK shear_KK (dim E - 1)⁻¹ √√(dim E) (hs.comp lfst) ((ll_id hg).comp lfst) (r * root E) w :=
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
  exact integral_congr_ae (.of_forall fun x => operator_eq hD s g hf x)

/-- **The part (i).** -/
theorem diffusion_limit (hD : 2 ≤ Module.finrank ℝ E) {L : E → ℝ} (R : Regular L) {g : E → ℝ} (hg : LocallyLipschitz g) :
    ∃ P : ℝ≥0 → Kernel (State E) (State E), MarkovProcess P ∧
      ConvergesTo (fun h => pass h 0 (noisyAt (score L) fun x => g x / √h)) (normalDraws E) (equilibrium L) P ∧
      (∀ t, (P t).Invariant (equilibrium L)) ∧
      ∀ f : State E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f → ∀ (t : ℝ≥0) (z : State E), ‖z.2‖ = √(dim E) →
        ∫ y, f y ∂P t z - f z = ∫ r in (0 : ℝ)..t, ∫ y, diffusionOperator (score L) g f y ∂P r.toNNReal z := by
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  have r0 := root_pos hD
  have cN : ContDiff ℝ 2 (normalized L) := (R.smooth.of_le (by norm_num)).add contDiff_const
  have sN : score (normalized L) = score L := by funext x; rw [score, score, gradient_normalized]
  have gr : ∀ x w, fderiv ℝ (normalized L) x w = -⟪score L x, w⟫ := fun x w => by
    rw [← sN, score, inner_neg_left, neg_neg, gradient, InnerProductSpace.toDual_symm_apply]
  have hs : FlowInvariance.Score (normalized L) (score L) := AnisoLimitCollapse.score_of cN gr
  have pT : IsProbabilityMeasure (target L) := isProbabilityMeasure_tilted R.integrable
  have pe : IsProbabilityMeasure (equilibrium L) := by
    have : equilibrium L = ((target L).prod (Sampler.unif E)).map ofUnit := by rw [equilibrium, uniformVelocity_eq, prod_ofUnit]
    rw [this]; exact (Measure.isProbabilityMeasure_map_iff ofUnit_meas.aemeasurable).mpr inferInstance
  have pr : IsProbabilityMeasure (Sampler.rho (normalized L)) := by
    refine (Measure.isProbabilityMeasure_map_iff (ofUnit_meas (E := E)).aemeasurable).mp ?_
    rw [← equilibrium_normalized R.integrable]; exact pe
  refine ⟨limitProcess e hs.lip (ll_id hg) √√(dim E), limitProcess_markov hD e _ _ _, fun h h0 => ?_, fun t => ?_, fun f hf cf t z hz =>
    forward_equation hD e hs.lip hg hf cf t hz⟩
  · have sp : ∀ᵐ z ∂equilibrium L, ‖z.2‖ = √(dim E) := by
      rw [equilibrium_normalized R.integrable]
      exact (ae_map_iff ofUnit_meas.aemeasurable speed_set).mpr (.of_forall speed_ofUnit)
    have A := converges hD e hs.lip (ll_id hg) √√(dim E) (equilibrium L) sp h h0
    have eF : ∀ i, pass (h i) 0 (noisyAt (score L) fun x => g x / √(h i)) =
        pass (h i) 0 fun ζ y => score L y + (√√(dim E) / √(h i * √(dim E))) • (g y • ContinuousLinearMap.id ℝ E) ζ := fun i => by
      congr 1
      funext ζ y
      have q : √√(dim E) / √(h i * √(dim E)) = 1 / √(h i) := by
        rw [sqrt_mul (h0 i).le, mul_comm, ← div_div, div_self (sqrt_pos.mpr r0).ne']
      rw [noisyAt, q, div_eq_mul_one_div, mul_comm (g y), mul_smul]
      rfl
    simp only [eF]
    exact A
  · have eL : (fun x => (dim E - 1)⁻¹ * Sampler.cod E * normalized L x) = normalized L := by
      funext x
      rw [cod_eq hD, inv_mul_cancel₀ (by linarith [one_lt_dim hD]), one_mul]
    have fin : IsFiniteMeasure (Sampler.rho fun x => (dim E - 1)⁻¹ * Sampler.cod E * normalized L x) := by rw [eL]; infer_instance
    have k := AnisoLimitLaw.keeps (measurable_KK (E := E)) shear_KK (dim E - 1)⁻¹ √√(dim E) hs (ll_id hg)
      (.inr fun x => ⟨_, AnisoIso.cov_smul_id (g x)⟩) (t * root E)
    rw [eL] at k
    rw [equilibrium_normalized R.integrable]
    exact lift_invariant hD e k

end Diffusion

section Skewness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Stationary distributions of SGHMC in the archive, which has the states `(x, v) = (z 0, z 1)`. -/
theorem sghmcAt_iff {h γ : ℝ} {σ : E → ℝ} (hσ : Measurable σ) (μ : Measure (State E)) : Stationary (sghmcAt h γ σ) (stdGaussian E) μ ↔
    ∃ μ' : Measure (Fin 2 → E), IsProbabilityMeasure μ' ∧ ConstFrictionChain.next h γ 0 σ μ' = μ' ∧ μ = μ'.map fun z => (z 0, z 1) := by
  let J : (Fin 2 → E) ≃ᵐ E × E := MeasurableEquiv.finTwoArrow
  have mF : Measurable fun q : State E × E => sghmcAt h γ σ q.1 q.2 := by
    have m1 : Measurable fun q : State E × E => q.1.1 + h • q.1.2 := by fun_prop
    have m2 : Measurable fun q : State E × E => σ (q.1.1 + h • q.1.2) := hσ.comp m1
    exact m1.prodMk (((by fun_prop : Measurable fun q : State E × E => (1 - γ * h) • q.1.2)).add
      ((m1.neg.add (m2.smul measurable_snd)).const_smul h))
  have mC := ConstFrictionChain.chain_meas (h := h) (Γ := γ) (Q₀ := 0) hσ
  have m0 : Measurable fun w : Fin 2 → E => w 0 := measurable_pi_apply 0
  have draw : (Measure.pi fun _ : Fin 2 => stdGaussian E).map (fun w => w 0) = stdGaussian E :=
    (measurePreserving_eval (fun _ : Fin 2 => stdGaussian E) 0).map_eq
  have key : ∀ μ' : Measure (Fin 2 → E), IsProbabilityMeasure μ' →
      ((μ'.map J).prod (stdGaussian E)).map (fun q => sghmcAt h γ σ q.1 q.2) = (ConstFrictionChain.next h γ 0 σ μ').map J := fun μ' _ => by
    nth_rewrite 1 [← draw]
    rw [Measure.map_prod_map _ _ J.measurable m0, Measure.map_map mF (J.measurable.prodMap m0), ConstFrictionChain.next, ConstFrictionChain.push,
      Measure.map_map J.measurable mC]
    congr 1
    funext q
    refine Prod.ext rfl ?_
    change (1 - γ * h) • q.1 1 + h • (-(q.1 0 + h • q.1 1) + σ (q.1 0 + h • q.1 1) • q.2 0) =
      (1 - γ * h) • q.1 1 + h • (-(q.1 0 + h • q.1 1) + σ (q.1 0 + h • q.1 1) • q.2 0) + √0 • q.2 1
    rw [sqrt_zero, zero_smul, add_zero]
  constructor
  · rintro ⟨p, st⟩
    have back : (μ.map J.symm).map J = μ := by rw [Measure.map_map J.measurable J.symm.measurable]; simp
    have p' : IsProbabilityMeasure (μ.map J.symm) := (Measure.isProbabilityMeasure_map_iff J.symm.measurable.aemeasurable).mpr p
    refine ⟨μ.map J.symm, p', ?_, back.symm⟩
    have k := key _ p'
    rw [back, st] at k
    have k2 := congrArg (Measure.map J.symm) k
    rw [Measure.map_map J.symm.measurable J.measurable] at k2
    simp only [MeasurableEquiv.symm_comp_self, Measure.map_id] at k2
    exact k2.symm
  · rintro ⟨μ', p', st, rfl⟩
    refine ⟨(Measure.isProbabilityMeasure_map_iff J.measurable.aemeasurable).mpr p', ?_⟩
    have k := key μ' p'
    rw [st] at k
    exact k

/-- A single function `T_β` with the conditions `Profile` is a member of a family with the conditions of the archive, and the constants of this family depend only
on `A`. The other members are exponential functions with the exponent cut at `± 1`. -/
theorem family (A : ℝ) : ∃ (M A' : ℝ) (n : ℕ), 1 ≤ M ∧ ∀ (β : ℝ) (T : ℝ → ℝ), 0 < β → β ≤ 1 → Profile A β T →
    ∃ F : ℝ → ℝ → ℝ, ConstFriction.Profile F M A' n ∧ F β = T := by
  obtain ⟨Ac, P⟩ := ConstFriction.clipped (b := 1) one_pos
  refine ⟨max A (exp (2 * 1)), max |A| |Ac|, max ⌈A⌉₊ 7, P.one.trans (le_max_right _ _), fun β T β0 β1 H =>
    ⟨fun b => if b = β then T else ConstFriction.Tc 1 b, ?_, by simp⟩⟩
  refine ⟨P.one.trans (le_max_right _ _), fun b b0 b1 => ?_, fun b b0 b1 y => ?_, fun b b0 b1 y => ?_, fun b b0 b1 y => ?_, fun b b0 b1 => ?_⟩
  · by_cases e : b = β
    · simp only [e, ↓reduceIte]; exact H.continuous
    · simp only [e, ↓reduceIte]; exact P.cont b b0 b1
  · by_cases e : b = β
    · simp only [e, ↓reduceIte]; exact H.nonneg y
    · simp only [e, ↓reduceIte]; exact P.nonneg b b0 b1 y
  · by_cases e : b = β
    · simp only [e, ↓reduceIte]; exact (H.le y).trans (le_max_left _ _)
    · simp only [e, ↓reduceIte]; exact (P.le b b0 b1 y).trans (le_max_right _ _)
  · have y1 : 1 ≤ 1 + |y| := le_add_of_nonneg_right (abs_nonneg y)
    have b4 : 0 ≤ b ^ 4 := by positivity
    by_cases e : b = β
    · simp only [e, ↓reduceIte]
      have k1 : (1 + |y|) ^ A ≤ (1 + |y|) ^ (max ⌈A⌉₊ 7) := by
        rw [← rpow_natCast]
        exact rpow_le_rpow_of_exponent_le y1 ((Nat.le_ceil A).trans (by exact_mod_cast le_max_left _ _))
      have k2 : T y - ConstFrictionMoments.T3 β y = T y - 1 - β * y - β ^ 2 / 2 * (y ^ 2 - 1) - β ^ 3 / 6 * (y ^ 3 - 3 * y) := by
        rw [ConstFrictionMoments.T3]; ring
      rw [k2]
      calc _ ≤ A * β ^ 4 * (1 + |y|) ^ A := H.near y
        _ ≤ |A| * β ^ 4 * (1 + |y|) ^ A := by gcongr; exact le_abs_self A
        _ ≤ max |A| |Ac| * β ^ 4 * (1 + |y|) ^ (max ⌈A⌉₊ 7) := by gcongr; exact le_max_left _ _
    · simp only [e, ↓reduceIte]
      calc _ ≤ Ac * b ^ 4 * (1 + |y|) ^ 7 := P.near b b0 b1 y
        _ ≤ |Ac| * b ^ 4 * (1 + |y|) ^ 7 := by gcongr; exact le_abs_self Ac
        _ ≤ max |A| |Ac| * b ^ 4 * (1 + |y|) ^ (max ⌈A⌉₊ 7) := by
            gcongr
            · exact le_max_right _ _
            · exact le_max_right _ _
  · by_cases e : b = β
    · simp only [e, ↓reduceIte]; exact H.mean
    · simp only [e, ↓reduceIte]; exact P.mean b b0 b1

/-- **The part (ii)** for every function `T_β` with the conditions `Profile`. -/
theorem skewness (A : ℝ) {γ : ℝ} (hγ : 0 < γ) : ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (β : ℝ) (T : ℝ → ℝ), 0 < β → β ≤ 1 → Profile A β T →
    ∀ h σ₀ : ℝ, 0 < h → h ≤ h₀ → noiseFriction σ₀ h = γ → ∀ a : E, ‖a‖ = 1 →
      (∃ μ, Stationary (sghmcAt h γ fun x => √(σ₀ ^ 2 * T ⟪a, x⟫)) (stdGaussian E) μ) ∧
      ∀ μ, Stationary (sghmcAt h γ fun x => √(σ₀ ^ 2 * T ⟪a, x⟫)) (stdGaussian E) μ →
        Integrable (fun z => ⟪a, z.1⟫ ^ 3 - 3 * ⟪a, z.1⟫) μ ∧
        |∫ z, (⟪a, z.1⟫ ^ 3 - 3 * ⟪a, z.1⟫) ∂μ - 4 * γ ^ 2 / (2 * γ ^ 2 + 1) * β| ≤ C * (β ^ 3 + h) := by
  obtain ⟨M, A', n, hM, fam⟩ := family A
  obtain ⟨C, h₀, -, h00, -, H⟩ := RevWCf.const_friction_unif (A := A') (n := n) hM E hγ
  refine ⟨C, h₀, h00, fun β T β0 β1 P h σ₀ h0 hh e a ha => ?_⟩
  obtain ⟨F, hF, eF⟩ := fam β T β0 β1 P
  have e' : 1 * (σ₀ ^ 2 * h / 2) = γ := by rw [one_mul]; exact e
  obtain ⟨ex, all⟩ := H F hF β 1 h (σ₀ ^ 2) β0 β1 le_rfl h0 hh e' a ha
  have q0 : 2 * (γ - σ₀ ^ 2 * h / 2) * h = 0 := by rw [show σ₀ ^ 2 * h / 2 = γ from e]; ring
  rw [q0, eF] at ex all
  have mσ : Measurable fun x : E => √(σ₀ ^ 2 * T ⟪a, x⟫) := by
    have mT : Measurable fun x : E => T ⟪a, x⟫ := P.continuous.measurable.comp (by fun_prop)
    exact (mT.const_mul _).sqrt
  refine ⟨?_, fun μ hμ => ?_⟩
  · obtain ⟨μ', p', st⟩ := ex
    exact ⟨_, (sghmcAt_iff mσ _).mpr ⟨μ', p', st, rfl⟩⟩
  · obtain ⟨μ', p', st, rfl⟩ := (sghmcAt_iff mσ μ).mp hμ
    obtain ⟨i1, -, b, -⟩ := all μ' p' st
    have mJ : Measurable fun z : Fin 2 → E => (z 0, z 1) := by fun_prop
    have mG : Measurable fun z : State E => ⟪a, z.1⟫ ^ 3 - 3 * ⟪a, z.1⟫ := by fun_prop
    refine ⟨(integrable_map_measure mG.aestronglyMeasurable mJ.aemeasurable).mpr i1, ?_⟩
    rw [integral_map mJ.aemeasurable mG.aestronglyMeasurable]
    simpa only [div_one, one_mul, ConstFriction.He3] using b

end Skewness

/-! ### The function `T_β` of the paper, and an example for the part (i) -/

section Examples

/-- The function `T_β` in the notation of the archive, where the bound is any number `b`. -/
theorem noiseProfile_eq (β : ℝ) : noiseProfile β = ConstFriction.Tc 2 β := by
  funext z
  rw [ConstFriction.Tc, div_eq_inv_mul]
  rfl

/-- **The function `T_β` satisfies the general conditions**, with one number `A` for all `β`. -/
theorem noiseProfile_conditions : ∃ A, ∀ β, 0 < β → β ≤ 1 → Profile A β (noiseProfile β) := by
  obtain ⟨A, P⟩ := ConstFriction.clipped two_pos
  obtain ⟨M, hM⟩ : ∃ M, M = max 7 (max (exp (2 * 2)) A) := ⟨_, rfl⟩
  have m1 : 7 ≤ M := hM ▸ le_max_left _ _
  have m2 : exp (2 * 2) ≤ M := hM ▸ (le_max_left _ _).trans (le_max_right _ _)
  have m3 : A ≤ M := hM ▸ (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, fun β b0 b1 => ?_⟩
  rw [noiseProfile_eq]
  refine ⟨P.cont β b0 b1, P.nonneg β b0 b1, fun z => (P.le β b0 b1 z).trans m2, P.mean β b0 b1, fun z => ?_⟩
  have w : 1 ≤ 1 + |z| := by linarith [abs_nonneg z]
  have e : ConstFriction.Tc 2 β z - 1 - β * z - β ^ 2 / 2 * (z ^ 2 - 1) - β ^ 3 / 6 * (z ^ 3 - 3 * z) =
      ConstFriction.Tc 2 β z - ConstFrictionMoments.T3 β z := by unfold ConstFrictionMoments.T3; ring
  rw [e]
  have p : (1 + |z|) ^ 7 ≤ (1 + |z|) ^ M := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le w (by exact_mod_cast m1)
  have M0 : 0 ≤ M := by linarith
  exact (P.near β b0 b1 z).trans (mul_le_mul (mul_le_mul_of_nonneg_right m3 (by positivity)) p (by positivity) (by positivity))

/-- **The constant `c_β` gives `T_β(x₁)` the mean one** under `π = N(0, I)`. -/
theorem noiseProfile_mean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {β : ℝ}
    (b0 : 0 < β) (b1 : β ≤ 1) {a : E} (ha : ‖a‖ = 1) : ∫ x, noiseProfile β ⟪a, x⟫ ∂stdGaussian E = 1 := by
  obtain ⟨A, P⟩ := noiseProfile_conditions
  rw [← (P β b0 b1).mean, ← NoiseMoments.law_inner ha, integral_map (by fun_prop) (P β b0 b1).continuous.aestronglyMeasurable]

/-- **The conditions of the part (i) can hold**, for example for `N(0, I)` and `g(x) = min (1, |x|)`. -/
theorem field_example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Regular (fun x : E => ‖x‖ ^ 2 / 2) ∧ (∃ C, ∀ x : E, |min 1 ‖x‖| ≤ C) ∧ ∃ K, LipschitzWith K fun x : E => min 1 ‖x‖ :=
  ⟨regular_normal, ⟨1, fun x => by rw [abs_of_nonneg (le_min zero_le_one (norm_nonneg x))]; exact min_le_left _ _⟩,
    1, lipschitzWith_one_norm.const_min 1⟩

end Examples

/-! ### The statement of the Online Supplement and the proposition -/

section Theorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **The part (ii) for every function `T_β` with the conditions `Profile`**, a statement of the Online Supplement (`prop:s-profile`). Let SGHMC run on
`N(0, I)` with the errors `σ(x)² = σ₀² T(x₁)` and the friction `γ = σ₀² h/2`. For all small `h` there are stationary distributions, and each of them is
skewed. -/
theorem noise_by_position_general {A γ : ℝ} (hγ : 0 < γ) : ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ (β : ℝ) (T : ℝ → ℝ), 0 < β → β ≤ 1 → Profile A β T →
    ∀ h σ₀ : ℝ, 0 < h → h ≤ h₀ → noiseFriction σ₀ h = γ → ∀ a : E, ‖a‖ = 1 →
      (∃ μ, Stationary (sghmcAt h γ fun x => √(σ₀ ^ 2 * T ⟪a, x⟫)) (stdGaussian E) μ) ∧
      ∀ μ, Stationary (sghmcAt h γ fun x => √(σ₀ ^ 2 * T ⟪a, x⟫)) (stdGaussian E) μ →
        Integrable (fun z => ⟪a, z.1⟫ ^ 3 - 3 * ⟪a, z.1⟫) μ ∧
        |∫ z, (⟪a, z.1⟫ ^ 3 - 3 * ⟪a, z.1⟫) ∂μ - 4 * γ ^ 2 / (2 * γ ^ 2 + 1) * β| ≤ C * (β ^ 3 + h) :=
  skewness A hγ

/-- **Proposition 10 (State-dependent isotropic noise).** -/
theorem noise_by_position (hD : 2 ≤ Module.finrank ℝ E) :
    -- (i) For a regular target and errors of the size `σ(x) = h^{-1/2} g(x)` there is a process `P`,
    (∀ (L : E → ℝ) (g : E → ℝ), Regular L → (∃ C, ∀ x, |g x| ≤ C) → (∃ K, LipschitzWith K g) →
      ∃ P : ℝ≥0 → Kernel (State E) (State E), MarkovProcess P ∧
        -- to which the chain from the distribution in Proposition 1(i) converges,
        ConvergesTo (fun h => pass h 0 (noisyAt (score L) fun x => g x / √h)) (normalDraws E) (equilibrium L) P ∧
        -- and which leaves this distribution invariant.
        (∀ t, (P t).Invariant (equilibrium L)) ∧
        -- The process is the diffusion with the operator `diffusionOperator`.
        ∀ f : State E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f → ∀ (t : ℝ≥0) (z : State E), ‖z.2‖ = √(dim E) →
          ∫ y, f y ∂P t z - f z = ∫ r in (0 : ℝ)..t, ∫ y, diffusionOperator (score L) g f y ∂P r.toNNReal z) ∧
    -- (ii) Let SGHMC run on `N(0, I)` with the errors `σ(x)² = σ₀² T_β(x₁)` and the friction `γ = σ₀² h/2`.
    ∀ γ : ℝ, 0 < γ → ∃ C h₀ : ℝ, 0 < h₀ ∧ ∀ β : ℝ, 0 < β → β ≤ 1 → ∀ h σ₀ : ℝ, 0 < h → h ≤ h₀ → noiseFriction σ₀ h = γ → ∀ a : E, ‖a‖ = 1 →
      -- There are stationary distributions,
      (∃ μ, Stationary (sghmcAt h γ fun x => √(σ₀ ^ 2 * noiseProfile β ⟪a, x⟫)) (stdGaussian E) μ) ∧
      -- and under each of them `E(x₁³ - 3 x₁)` is `(4 γ²/(2 γ² + 1)) β` up to an error of at most `C (β³ + h)`.
      ∀ μ, Stationary (sghmcAt h γ fun x => √(σ₀ ^ 2 * noiseProfile β ⟪a, x⟫)) (stdGaussian E) μ →
        Integrable (fun z => ⟪a, z.1⟫ ^ 3 - 3 * ⟪a, z.1⟫) μ ∧
        |∫ z, (⟪a, z.1⟫ ^ 3 - 3 * ⟪a, z.1⟫) ∂μ - 4 * γ ^ 2 / (2 * γ ^ 2 + 1) * β| ≤ C * (β ^ 3 + h) := by
  obtain ⟨A, P⟩ := noiseProfile_conditions
  refine ⟨fun _ _ R _ ⟨_, hg⟩ => diffusion_limit hD R hg.locallyLipschitz, fun γ hγ => ?_⟩
  obtain ⟨C, h₀, h00, H⟩ := noise_by_position_general (E := E) (A := A) hγ
  exact ⟨C, h₀, h00, fun β b0 b1 => H β _ b0 b1 (P β b0 b1)⟩

end Theorem

end RTS.Paper.RayTracer
