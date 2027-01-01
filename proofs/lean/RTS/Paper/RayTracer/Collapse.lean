import RTS.Paper.RayTracer.Process
import RTS.Collapse.LowRankNoise.CollapseLimitAdditions

/-!
# Subspace collapse (`thm:collapse`, Theorem 9)

The paper (the noisy subspace `𝒮` is `V` in Lean, and below):

> **Theorem 9 (Subspace collapse).** Let `𝒮 ⊂ ℝ^D` be a subspace of dimension `k` with `2 ≤ k < D`, let `x_𝒮` and `x_⊥` denote the
> orthogonal projections of `x` onto `𝒮` and `𝒮^⊥`, and let `π(x) = π_𝒮(x_𝒮) π_⊥(x_⊥)` with `log π` twice continuously differentiable. Let
> the gradient errors in (7) be Gaussian with covariance `σ² (D/k) P_𝒮`, where `P_𝒮` is orthogonal projection onto `𝒮`, and run
> Algorithm 1 with `γ_r = 0` and no full refreshment. Define the collapsed manifold `𝒞 = {(x, v) : v_⊥ = 0, ∇ log π_⊥(x_⊥) = 0}`.
>
> (i) For every `h > 0`, the set `𝒞` is forward-invariant and `x_⊥` remains constant inside `𝒞`.
>
> (ii) As `h → 0` at fixed `D` and `γ_n > 0`, the chain restricted to `𝒞` converges in finite-dimensional distributions to a diffusion
> preserving the density proportional to `π_𝒮^{(k-1)/(D-1)}` (when integrable) paired with an independent velocity `v_𝒮` uniform on the
> sphere of radius `√D` in `𝒮`.
>
> (iii) Suppose `k ≥ 4`, `log π_⊥` is bounded above with three continuous derivatives, and
> `(1/√D) sup |∇ log π_𝒮(x_𝒮)| < (D/(D-1)) ((k-3)/k) γ_n`. (25) Then every weak limit of stationary distributions as `h → 0` at fixed `D`
> and `γ_n` concentrates on `𝒞`.

**Where to look.** `productPotential` is the target, `noisyInside` is the score with errors in `V`, `collapsed` is the set `𝒞`, `collapsedLaw` is the
distribution in the part (ii), and `collapse` is the theorem. Convergence in finite-dimensional distributions is defined in `Process.lean`.

**Notation.** `π_V = e^{-L_V}` and `π_⊥ = e^{-L_⊥}`, so `L(x) = L_V(x_V) + L_⊥(x_⊥)` and `score L_V = ∇ log π_V`. The components `x_V` and `x_⊥` are
`inside V x` and `outside V x`, and `Vᗮ` is the orthogonal complement of `V`. `errorSize γ_n h` is the size `σ` of the errors for which
`γ_n = σ² h/2`. `pass h 0 s` is a step without a refresh.

**Differences from the paper.**
* That `log π` has two continuous derivatives is stated for `log π_V` and `log π_⊥`.
* The part (ii) names the stationary point `x₀ = x_⊥`, which does not change by the part (i), and the distribution of the state for this `x₀`.
* The limit in the part (ii) is a Markov process. That it is a diffusion is proved in the text (`lem:s-small-steps`).
* The number `M` in the part (iii) is any bound for `|∇ log π_V|`, for example the supremum. The condition `2 ≤ k` is not used there.

**The conditions can hold**, for example for the target of `collapse_example`.
-/

open MeasureTheory ProbabilityTheory Real Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace RTS.Paper.RayTracer

set_option linter.unusedSectionVars false

/-! ### Definitions for the statement -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The component `x_V` of `x` in the subspace `V`. -/
noncomputable def inside (V : Submodule ℝ E) (x : E) : V := V.orthogonalProjectionOnto x

/-- The component `x_⊥` of `x` orthogonal to `V`. -/
noncomputable def outside (V : Submodule ℝ E) (x : E) : Vᗮ := Vᗮ.orthogonalProjectionOnto x

/-- **The target** `π(x) = π_V(x_V) π_⊥(x_⊥)`: the function `L(x) = L_V(x_V) + L_⊥(x_⊥)`. -/
noncomputable def productPotential (V : Submodule ℝ E) (LV : V → ℝ) (Lp : Vᗮ → ℝ) (x : E) : ℝ := LV (inside V x) + Lp (outside V x)

/-- **The score with errors in `V`**, `ŝ(y) = s(y) + σ √(D/k) P_V ζ`. For `ζ ~ N(0, I)` the error has the covariance `σ² (D/k) P_V`. -/
noncomputable def noisyInside (V : Submodule ℝ E) (s : E → E) (σ : ℝ) (ζ y : E) : E := s y + (σ * √(dim E / dim V)) • (inside V ζ : E)

/-- **The size `σ` of the errors** for which the noise friction `σ² h/2` is `γ_n`. -/
noncomputable def errorSize (γn h : ℝ) : ℝ := √(2 * γn / h)

/-- **The set `𝒞`** of the states with `v_⊥ = 0` and `∇ log π_⊥(x_⊥) = 0`. -/
def collapsed (V : Submodule ℝ E) (Lp : Vᗮ → ℝ) : Set (State E) :=
  {z | ‖z.2‖ = √(dim E) ∧ outside V z.2 = 0 ∧ score Lp (outside V z.1) = 0}

/-- **The distribution in the part (ii)** for the fixed component `x₀`: the component `x_V` has the density proportional to `π_V^{(k-1)/(D-1)}`, and `v_V` is
independent of it and has a uniform direction and the length `√D`. (`uniformVelocity V` has the length `√k`.) -/
noncomputable def collapsedLaw [MeasurableSpace E] [BorelSpace E] (V : Submodule ℝ E) (LV : V → ℝ) (x₀ : Vᗮ) : Measure (State E) :=
  ((target fun x : V => (dim V - 1) / (dim E - 1) * LV x).prod (uniformVelocity V)).map
    fun w => ((x₀ : E) + (w.1 : E), √(dim E / dim V) • (w.2 : E))

end Definitions

/-! ### From the archive to these definitions -/

section Bridge

open Sampler (Phase KK measurable_KK)
open AnisoGenerator (stepG)
open AnisoCollapse (emb man)
open AnisoLimitCollapse (PE ll_score)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : Submodule ℝ E}

theorem fderiv_score {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] (L : F → ℝ) (x w : F) :
    fderiv ℝ L x w = -⟪score L x, w⟫ := by
  rw [score, inner_neg_left, neg_neg, gradient, InnerProductSpace.toDual_symm_apply]

theorem score_product {LV : V → ℝ} {Lp : Vᗮ → ℝ} (cV : ContDiff ℝ 1 LV) (cp : ContDiff ℝ 1 Lp) :
    score (productPotential V LV Lp) = AnisoCollapse.score V (score LV) (score Lp) := by
  funext x
  refine ext_inner_right ℝ fun w => ?_
  have h := AnisoCollapse.score_grad V cV cp (fderiv_score LV) (fderiv_score Lp) x w
  have h' := fderiv_score (productPotential V LV Lp) x w
  have e : fderiv ℝ (productPotential V LV Lp) x w = -⟪AnisoCollapse.score V (score LV) (score Lp) x, w⟫ := h
  linarith

theorem score_of {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L : F → ℝ} (h : ContDiff ℝ 2 L) :
    FlowInvariance.Score L (score L) := AnisoLimitCollapse.score_of h (fderiv_score L)

/-- The score with errors in `V` in the notation of the archive. -/
theorem noisyInside_eq (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (s : E → E) (σ : ℝ) :
    noisyInside V s σ = fun ζ y => s y + (σ * √(h * √(dim E)) / √(h * √(dim E))) • (√(dim E / dim V) • V.starProjection) ζ := by
  have r0 : √(h * √(dim E)) ≠ 0 := (sqrt_pos.mpr (mul_pos h0 (root_pos hD))).ne'
  funext ζ y
  rw [noisyInside, mul_div_cancel_right₀ _ r0, mul_smul]
  rfl

theorem errorSize_eq (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) {γn : ℝ} (gn : 0 ≤ γn) :
    errorSize γn h * √(h * √(dim E)) = √(2 * γn * √(dim E)) := by
  have r0 := root_pos hD
  rw [errorSize, ← sqrt_mul (by positivity)]
  congr 1
  field_simp

variable [MeasurableSpace E] [BorelSpace E]

/-- The states of `𝒞` are those of the archive. -/
theorem mem_collapsed {Lp : Vᗮ → ℝ} (hD : 2 ≤ Module.finrank ℝ E) {w : Phase E} : ofUnit w ∈ collapsed V Lp ↔ w ∈ man V (score Lp) := by
  have r0 := (root_pos hD).ne'
  have e : outside V (ofUnit w).2 = 0 ↔ (w.2 : E) ∈ V := by
    rw [outside, ofUnit, map_smul, smul_eq_zero_iff_right r0, Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
  exact ⟨fun h => ⟨e.mp h.2.1, h.2.2⟩, fun h => ⟨speed_ofUnit w, e.mpr h.1, h.2⟩⟩

theorem collapsed_meas {Lp : Vᗮ → ℝ} (cp : ContDiff ℝ 2 Lp) : MeasurableSet (collapsed V Lp) := by
  have c : Continuous (score Lp) := (score_of cp).lip.continuous
  have c1 : Continuous fun z : State E => outside V z.2 := Vᗮ.orthogonalProjectionOnto.continuous.comp continuous_snd
  have c2 : Continuous fun z : State E => score Lp (outside V z.1) :=
    c.comp (Vᗮ.orthogonalProjectionOnto.continuous.comp continuous_fst)
  exact ((isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_eq c1 continuous_const).inter (isClosed_eq c2 continuous_const))).measurableSet

/-- **The part (i).** -/
theorem stays (hD : 2 ≤ Module.finrank ℝ E) {LV : V → ℝ} {Lp : Vᗮ → ℝ} (cV : ContDiff ℝ 2 LV) (cp : ContDiff ℝ 2 Lp) {h : ℝ} (h0 : 0 < h)
    (σ : ℝ) {z : State E} (hz : z ∈ collapsed V Lp) (ω : ℕ → E × E) (n : ℕ) :
    path (pass h 0 (noisyInside V (score (productPotential V LV Lp)) σ)) z ω n ∈ collapsed V Lp ∧
      outside V (path (pass h 0 (noisyInside V (score (productPotential V LV Lp)) σ)) z ω n).1 = outside V z.1 := by
  induction n with
  | zero => exact ⟨hz, rfl⟩
  | succ n ih =>
    obtain ⟨w, hw⟩ := range_ofUnit hD ih.1.1
    have m := ih.1
    rw [← hw, mem_collapsed hD] at m
    have A := AnisoCollapse.man_invariant (score LV) √(dim E / dim V) (dim E - 1)⁻¹ (σ * √(h * √(dim E))) (h * √(dim E)) m (ω n).1
    have e : path (pass h 0 (noisyInside V (score (productPotential V LV Lp)) σ)) z ω (n + 1) = ofUnit (AnisoGenerator.step KK
        (AnisoCollapse.score V (score LV) (score Lp)) (fun _ => √(dim E / dim V) • V.starProjection) (dim E - 1)⁻¹ (σ * √(h * √(dim E)))
          (h * √(dim E)) w (ω n).1) := by
      rw [path, ← hw, noisyInside_eq hD h0, score_product (cV.of_le (by norm_num)) (cp.of_le (by norm_num)),
        pass_field hD h0 _ (fun _ => √(dim E / dim V) • V.starProjection)]
      rfl
    rw [e]
    refine ⟨(mem_collapsed hD).mpr A.1, ?_⟩
    rw [← ih.2, ← hw]
    exact A.2

/-- The normalized distribution of the archive. -/
theorem prob_eq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [Nontrivial F] {L : F → ℝ} (iL : Integrable fun x => exp (-L x)) :
    IsFiniteMeasure (Sampler.rho L) ∧ AnisoIso.prob L = (target L).prod (Sampler.unif F) := by
  have I0 : 0 < ∫ x, exp (-L x) := integral_exp_pos iL
  have m : Sampler.rho L Set.univ = ENNReal.ofReal (∫ x, exp (-L x)) := by
    rw [Sampler.rho, ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := Sampler.unif F), mul_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ofReal_integral_eq_lintegral_ofReal iL (.of_forall fun _ => (exp_pos _).le)]
  refine ⟨⟨by rw [m]; exact ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [AnisoIso.prob, m, target_eq, Measure.prod_smul_left, ENNReal.ofReal_inv_of_pos I0]
  rfl

/-- **The distribution in the part (ii)** is invariant for the limit process of the archive. -/
theorem collapsed_invariant (hk : 2 ≤ Module.finrank ℝ V) (hD : 2 ≤ Module.finrank ℝ E) {LV : V → ℝ} {Lp : Vᗮ → ℝ} (cV : ContDiff ℝ 2 LV)
    (cp : ContDiff ℝ 2 Lp) (iV : Integrable fun x : V => exp (-((dim V - 1) / (dim E - 1) * LV x))) {x₀ : Vᗮ} (h0 : score Lp x₀ = 0) (r τ : ℝ)
    (e : Dir E) (t : ℝ≥0) :
    (lift e (PE (score_of cV).lip (score_of cp).lip r (dim E - 1)⁻¹ τ t)).Invariant (collapsedLaw V LV x₀) := by
  have nt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have eL : (fun x : V => (dim E - 1)⁻¹ * Sampler.cod V * LV x) = fun x => (dim V - 1) / (dim E - 1) * LV x := by
    funext x; rw [cod_eq hk]; ring
  obtain ⟨fin, pe⟩ := prob_eq iV
  have fin' : IsFiniteMeasure (Sampler.rho fun x : V => (dim E - 1)⁻¹ * Sampler.cod V * LV x) := by rw [eL]; exact fin
  have A := AnisoLimitCollapse.data_prob (score_of cV) r (dim E - 1)⁻¹ τ t
  rw [eL, pe] at A
  have B := lift_invariant hD e ((AnisoLimitCollapse.lift_iff (score_of cV).lip (score_of cp).lip r (dim E - 1)⁻¹ τ h0 t _).mpr A)
  -- The distribution in the units of the paper.
  have k0 : 0 < dim V := dim_pos hk
  have m1 : Measurable (emb V (x₀ : E)) := by
    have c : Continuous (emb V (x₀ : E)) := by
      refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)
      exact continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_snd)
    exact c.measurable
  have m2 : Measurable fun w : V × V => ((x₀ : E) + (w.1 : E), √(dim E / dim V) • (w.2 : E)) := by fun_prop
  have law : collapsedLaw V LV x₀ = (((target fun x : V => (dim V - 1) / (dim E - 1) * LV x).prod (Sampler.unif V)).map (emb V (x₀ : E))).map ofUnit := by
    rw [collapsedLaw, uniformVelocity_eq, prod_ofUnit, Measure.map_map m2 ofUnit_meas, Measure.map_map ofUnit_meas m1]
    congr 1
    funext w
    refine Prod.ext rfl ?_
    change √(dim E / dim V) • ((√(dim V) • (w.2 : V) : V) : E) = √(dim E) • ((w.2 : V) : E)
    rw [Submodule.coe_smul, smul_smul, sqrt_div' _ k0.le, div_mul_cancel₀ _ (sqrt_pos.mpr k0).ne']
  rw [law]
  exact B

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

theorem step_field_meas (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) {s : E → E} {K : E → E →L[ℝ] E} (hs : LocallyLipschitz s)
    (hK : LocallyLipschitz K) (τ : ℝ) :
    Measurable fun p : Phase E × E => stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ (h * √(dim E)) p.1 p.2 := by
  have c : Continuous fun p : E × E => s p.2 + (τ / √(h * √(dim E))) • K p.2 p.1 :=
    (hs.continuous.comp continuous_snd).add (((hK.continuous.comp continuous_snd).clm_apply continuous_fst).const_smul _)
  have mF := pass_meas (s := fun ζ y => s y + (τ / √(h * √(dim E))) • K y ζ) h 0 c.measurable
  refine (ofUnit_emb hD).measurable_comp_iff.mp ?_
  have e : (ofUnit ∘ fun p : Phase E × E => stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ (h * √(dim E)) p.1 p.2) =
      fun p => pass h 0 (fun ζ y => s y + (τ / √(h * √(dim E))) • K y ζ) (ofUnit p.1) (p.2, 0) :=
    funext fun p => (pass_field hD h0 s K τ p.1 (p.2, 0)).symm
  rw [e]
  have m : Measurable fun p : Phase E × E => ((ofUnit p.1 : State E), (p.2, (0 : E))) :=
    (ofUnit_meas.comp measurable_fst).prodMk (measurable_snd.prodMk measurable_const)
  have := mF.comp m
  exact this

/-- Stationary distributions of the paper as stationary distributions of the archive. -/
theorem stationary_field (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) {s : E → E} {K : E → E →L[ℝ] E} (hs : LocallyLipschitz s)
    (hK : LocallyLipschitz K) (τ : ℝ) {μ : Measure (State E)}
    (st : StationaryLaw (pass h 0 fun ζ y => s y + (τ / √(h * √(dim E))) • K y ζ) (normalDraws E) μ) :
    ∃ μ' : Measure (Phase E), IsProbabilityMeasure μ' ∧
      AnisoKernel.Stationary (stdGaussian E) (stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ (h * √(dim E))) μ' ∧ μ = μ'.map ofUnit := by
  have H := AnisoProcess.plain_reg (measurable_KK (E := E)) AnisoKick.shear_KK (dim E - 1)⁻¹ τ (hs.comp AnisoLimitLaw.lfst)
    (hK.comp AnisoLimitLaw.lfst)
  have c : Continuous fun p : E × E => s p.2 + (τ / √(h * √(dim E))) • K p.2 p.1 :=
    (hs.continuous.comp continuous_snd).add (((hK.continuous.comp continuous_snd).clm_apply continuous_fst).const_smul _)
  have mF := pass_meas (s := fun ζ y => s y + (τ / √(h * √(dim E))) • K y ζ) h 0 c.measurable
  have mS : Measurable fun p : Phase E × E => stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ (h * √(dim E)) p.1 p.2 := by
    have := step_field_meas hD h0 hs hK τ
    exact this
  have mF' : Measurable fun q : Phase E × (E × E) =>
      stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ (h * √(dim E)) q.1 q.2.1 := by
    have m : Measurable fun q : Phase E × (E × E) => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact mS.comp m
  obtain ⟨μ', p', st', e⟩ := (stationary_iff (F' := fun z (ω : E × E) => stepG KK (fun p => s p.1) (fun p => K p.1) (dim E - 1)⁻¹ τ
    (h * √(dim E)) z ω.1) (ofUnit_emb hD) speed_ofUnit (fun z hz => range_ofUnit hD hz) mF' mF fun z ω => pass_field hD h0 s K τ z ω).mp st
  refine ⟨μ', p', ?_, e⟩
  have q : μ'.prod (stdGaussian E) = (μ'.prod (normalDraws E)).map (Prod.map id Prod.fst) := by
    have := Measure.map_prod_map μ' (normalDraws E) measurable_id (measurable_fst (α := E) (β := E))
    rw [Measure.map_id, normalDraws, (measurePreserving_fst (μ := stdGaussian E) (ν := stdGaussian E)).map_eq] at this
    exact this
  rw [AnisoKernel.Stationary, q, Measure.map_map mS (measurable_id.prodMap measurable_fst)]
  exact st'

/-- **The part (iii).** -/
theorem carried (hD : 2 ≤ Module.finrank ℝ E) {LV : V → ℝ} {Lp : Vᗮ → ℝ} (cV : ContDiff ℝ 2 LV) (hk : 4 ≤ Module.finrank ℝ V)
    (cp : ContDiff ℝ 3 Lp) {m : ℝ} (hm : ∀ x, m ≤ Lp x) {γn M : ℝ} (gn : 0 < γn) (hM : ∀ x, ‖score LV x‖ ≤ M)
    (small : 1 / √(dim E) * M < dim E / (dim E - 1) * ((dim V - 3) / dim V) * γn) {h : ℕ → ℝ} (h0 : ∀ i, 0 < h i) (hh : Tendsto h atTop (𝓝 0))
    {μs : ℕ → ProbabilityMeasure (State E)}
    (st : ∀ i, StationaryLaw (pass (h i) 0 (noisyInside V (score (productPotential V LV Lp)) (errorSize γn (h i)))) (normalDraws E) (μs i : Measure (State E)))
    {μ : ProbabilityMeasure (State E)} (hμ : Tendsto μs atTop (𝓝 μ)) : ∀ᵐ z ∂(μ : Measure (State E)), z ∈ collapsed V Lp := by
  have cp2 : ContDiff ℝ 2 Lp := cp.of_le (by norm_num)
  have r0 := root_pos hD
  have d0 := dim_pos hD
  have d1 : 0 < dim E - 1 := by linarith [one_lt_dim hD]
  have k0 : 0 < dim V := dim_pos (by omega)
  obtain ⟨sdl, snl⟩ := And.intro (score_of cV).lip (score_of cp2).lip
  -- Stationary distributions of the archive.
  have A : ∀ i, ∃ μ' : ProbabilityMeasure (Phase E), AnisoKernel.Stationary (stdGaussian E) (stepG KK (fun p =>
      AnisoCollapse.score V (score LV) (score Lp) p.1) (fun _ => √(dim E / dim V) • V.starProjection) (dim E - 1)⁻¹ √(2 * γn * √(dim E))
        (h i * √(dim E))) (μ' : Measure (Phase E)) ∧ (μs i : Measure (State E)) = (μ' : Measure (Phase E)).map ofUnit := fun i => by
    have b := st i
    rw [noisyInside_eq hD (h0 i), errorSize_eq hD (h0 i) gn.le, score_product (cV.of_le (by norm_num)) (cp.of_le (by norm_num))] at b
    obtain ⟨μ', p', s', e'⟩ := stationary_field hD (h0 i) (K := fun _ => √(dim E / dim V) • V.starProjection) (ll_score sdl snl)
      (LocallyLipschitz.const _) √(2 * γn * √(dim E)) b
    exact ⟨⟨μ', p'⟩, s', e'⟩
  choose μ' s' e' using A
  obtain ⟨ν, eν, lν⟩ := weak_limit (ofUnit_closed hD) e' hμ
  -- The steps of the archive are at most one from some index on.
  have hr : Tendsto (fun i => h i * √(dim E)) atTop (𝓝 0) := by simpa using hh.mul_const √(dim E)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually (gt_mem_nhds one_pos))
  have inv := ExAnisoLimit.limit_of_stationary (V := V) sdl snl √(dim E / dim V) (dim E - 1)⁻¹ √(2 * γn * √(dim E)) (l := atTop)
    (h := fun i => h (i + N) * √(dim E)) (fun i => mul_pos (h0 _) r0) (fun i => (hN _ (Nat.le_add_left N i)).le)
    ((tendsto_add_atTop_iff_nat N).mpr hr) (μs := fun i => μ' (i + N)) (fun i => s' (i + N)) ((tendsto_add_atTop_iff_nat N).mpr lν)
  have nt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have key : (dim E - 1)⁻¹ * M < AnisoTransverse.rate (dim E - 1)⁻¹ √(2 * γn * √(dim E)) √(dim E / dim V) * (Module.finrank ℝ V - 3) := by
    have e1 : AnisoTransverse.rate (dim E - 1)⁻¹ √(2 * γn * √(dim E)) √(dim E / dim V) =
        (dim E - 1)⁻¹ * (√(dim E) * (dim E / (dim E - 1) * (1 / dim V) * γn)) := by
      rw [AnisoTransverse.rate, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
      field_simp
    have e2 : M < √(dim E) * (dim E / (dim E - 1) * ((dim V - 3) / dim V) * γn) := by
      rw [one_div, inv_mul_lt_iff₀ r0] at small; exact small
    calc (dim E - 1)⁻¹ * M < (dim E - 1)⁻¹ * (√(dim E) * (dim E / (dim E - 1) * ((dim V - 3) / dim V) * γn)) :=
          mul_lt_mul_of_pos_left e2 (inv_pos.mpr d1)
      _ = _ := by rw [e1, show ((Module.finrank ℝ V : ℕ) : ℝ) = dim V from rfl]; ring
  have C := AnisoLimitCollapse.carried (score_of cV) snl √(dim E / dim V) (dim E - 1)⁻¹ √(2 * γn * √(dim E)) (inv_pos.mpr d1) cp
    (fderiv_score Lp) hm (fun x => mul_le_mul_of_nonneg_left (hM x) (inv_pos.mpr d1).le) key (ν : Measure (Phase E)) inv
  rw [eν]
  refine (ae_map_iff ofUnit_meas.aemeasurable (collapsed_meas cp2)).mpr ?_
  filter_upwards [C] with w hw using (mem_collapsed hD).mpr hw

end Bridge

/-! ### The theorem -/

section Theorem

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 9 (Subspace collapse).** Here `k = dim V` and `D = dim E`. -/
theorem collapse (V : Submodule ℝ E) (hk : 2 ≤ Module.finrank ℝ V) (hkD : Module.finrank ℝ V < Module.finrank ℝ E) {LV : V → ℝ} {Lp : Vᗮ → ℝ}
    (smoothV : ContDiff ℝ 2 LV) (smoothP : ContDiff ℝ 2 Lp) :
    -- (i) For every `h`, a chain in `𝒞` never leaves it, and `x_⊥` stays fixed.
    (∀ h σ : ℝ, 0 < h → ∀ z ∈ collapsed V Lp, ∀ (ω : ℕ → E × E) (n : ℕ),
      path (pass h 0 (noisyInside V (score (productPotential V LV Lp)) σ)) z ω n ∈ collapsed V Lp ∧
      outside V (path (pass h 0 (noisyInside V (score (productPotential V LV Lp)) σ)) z ω n).1 = outside V z.1) ∧
    -- (ii) For `h → 0` at a fixed `γ_n > 0` there is a process `P`,
    (∀ γn : ℝ, 0 < γn → ∃ P : ℝ≥0 → Kernel (State E) (State E), MarkovProcess P ∧
      -- to which the chain with any start in `𝒞` converges,
      (∀ (start : Measure (State E)) [IsProbabilityMeasure start], (∀ᵐ z ∂start, z ∈ collapsed V Lp) →
        ConvergesTo (fun h => pass h 0 (noisyInside V (score (productPotential V LV Lp)) (errorSize γn h))) (normalDraws E) start P) ∧
      -- and which leaves the distribution with the power of `π_V` invariant.
      ((Integrable fun x : V => exp (-((dim V - 1) / (dim E - 1) * LV x))) → ∀ x₀ : Vᗮ, score Lp x₀ = 0 →
        ∀ t, (P t).Invariant (collapsedLaw V LV x₀))) ∧
    -- (iii) Weak limits of stationary distributions are concentrated on `𝒞`.
    (4 ≤ Module.finrank ℝ V → ContDiff ℝ 3 Lp → (∃ m, ∀ x, m ≤ Lp x) → ∀ γn M : ℝ, 0 < γn → (∀ x, ‖score LV x‖ ≤ M) →
      1 / √(dim E) * M < dim E / (dim E - 1) * ((dim V - 3) / dim V) * γn →
        ∀ (h : ℕ → ℝ) (μ : ℕ → ProbabilityMeasure (State E)) (μ₀ : ProbabilityMeasure (State E)), (∀ i, 0 < h i) → Tendsto h atTop (𝓝 0) →
          (∀ i, StationaryLaw (pass (h i) 0 (noisyInside V (score (productPotential V LV Lp)) (errorSize γn (h i)))) (normalDraws E)
            (μ i : Measure (State E))) →
          Tendsto μ atTop (𝓝 μ₀) → ∀ᵐ z ∂(μ₀ : Measure (State E)), z ∈ collapsed V Lp) := by
  have hD : 2 ≤ Module.finrank ℝ E := by omega
  have nt : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e⟩ := SphereMoments.dir_nonempty (E := E)
  refine ⟨fun h σ h0 z hz ω n => stays hD smoothV smoothP h0 σ hz ω n, fun γn gn => ?_, fun h4 c3 ⟨m, hm⟩ γn M g0 hM small h μ μ₀ h0 hh st lim =>
    carried hD smoothV h4 c3 hm g0 hM small h0 hh st lim⟩
  have ls := AnisoLimitCollapse.ll_score (V := V) (score_of smoothV).lip (score_of smoothP).lip
  have lK : LocallyLipschitz fun _ : E => √(dim E / dim V) • V.starProjection := LocallyLipschitz.const _
  refine ⟨limitProcess e ls lK √(2 * γn * √(dim E)), limitProcess_markov hD e ls lK _, fun start _ hs h h0 => ?_, fun iV x₀ hx t =>
    collapsed_invariant hk hD smoothV smoothP iV hx _ _ e _⟩
  have A := converges hD e ls lK √(2 * γn * √(dim E)) start (hs.mono fun z hz => hz.1) h h0
  have eF : ∀ i, pass (h i) 0 (noisyInside V (score (productPotential V LV Lp)) (errorSize γn (h i))) =
      pass (h i) 0 fun ζ y => AnisoCollapse.score V (score LV) (score Lp) y +
        (√(2 * γn * √(dim E)) / √(h i * √(dim E))) • (√(dim E / dim V) • V.starProjection) ζ := fun i => by
    rw [noisyInside_eq hD (h0 i), errorSize_eq hD (h0 i) gn.le, score_product (smoothV.of_le (by norm_num)) (smoothP.of_le (by norm_num))]
  simp only [eF]
  exact A

/-- **The conditions can hold.** For `k ≥ 4`, `π_V ∝ (1 + |x|²)^{-A}` and a normal `π_⊥` the potentials satisfy the assumptions of the part (iii) with `M = A`,
and the inequality (25) holds for every large noise friction. -/
theorem collapse_example (V : Submodule ℝ E) {A : ℝ} (hA : 0 ≤ A) :
    ContDiff ℝ 2 (fun x : V => A * log (1 + ‖x‖ ^ 2)) ∧ ContDiff ℝ 3 (fun x : Vᗮ => ‖x‖ ^ 2 / 2) ∧ (∀ x : Vᗮ, 0 ≤ ‖x‖ ^ 2 / 2) ∧
    (∀ x : V, ‖score (fun x : V => A * log (1 + ‖x‖ ^ 2)) x‖ ≤ A) ∧ score (fun x : Vᗮ => ‖x‖ ^ 2 / 2) 0 = 0 := by
  refine ⟨AnisoCollapsed.student_diff A, (contDiff_norm_sq ℝ).div_const 2, fun x => by positivity, fun x => ?_, by rw [score_normal]; simp⟩
  have e : score (fun x : V => A * log (1 + ‖x‖ ^ 2)) x = AnisoCollapsed.student A x := by
    refine ext_inner_right ℝ fun w => ?_
    have h1 := fderiv_score (fun x : V => A * log (1 + ‖x‖ ^ 2)) x w
    have h2 := AnisoCollapsed.student_grad A x w
    have h3 : fderiv ℝ (fun x : V => A * log (1 + ‖x‖ ^ 2)) x w = -⟪AnisoCollapsed.student A x, w⟫ := h2
    linarith
  rw [e]
  exact AnisoCollapsed.student_bound hA x

end Theorem

end RTS.Paper.RayTracer
