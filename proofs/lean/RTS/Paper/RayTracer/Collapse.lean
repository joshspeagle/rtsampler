import RTS.Paper.RayTracer.PositionLimit
import RTS.Paper.RayTracer.CollapseTime
import RTS.Collapse.LowRankNoise.CollapseLimitAdditions

/-!
# Subspace collapse (`thm:collapse`, Theorem 9)

The paper (the noisy subspace `𝒮` is `V` in Lean, and below):

> **Theorem 9 (Subspace collapse).** Let `𝒮 ⊂ ℝ^D` be a subspace of dimension `k` with `2 ≤ k < D`, let `x_𝒮` and `x_⊥` denote the orthogonal projections of
> `x` onto `𝒮` and `𝒮^⊥`, and let `π(x) = π_𝒮(x_𝒮) π_⊥(x_⊥)` with `log π` twice continuously differentiable. Let the gradient errors in (7) be Gaussian with
> covariance `σ² (D/k) P_𝒮`, where `P_𝒮` is orthogonal projection onto `𝒮`, and run Algorithm 1 with `γ_r = 0` and no full refreshment. Define the collapsed
> manifold `𝒞 = {(x, v) : v_⊥ = 0, ∇ log π_⊥(x_⊥) = 0}`.
>
> (i) For every `h > 0`, the set `𝒞` is forward-invariant and `x_⊥` remains constant inside `𝒞`.
>
> (ii) As `h → 0` at fixed `D` and `γ_n > 0`, the chain converges from every start in finite-dimensional distributions to a diffusion. On `𝒞` this diffusion
> preserves the density proportional to `π_𝒮^{(k-1)/(D-1)}` (when integrable) paired with an independent velocity `v_𝒮` uniform on the sphere of radius `√D`
> in `𝒮`.
>
> (iii) Suppose `k ≥ 4`, `log π_⊥` is bounded above with three continuous derivatives, and `Δ = (D/(D-1)) ((k-3)/k) γ_n - (1/√D) sup |∇ log π_𝒮(x_𝒮)| > 0`.
> (27) Then the diffusion in (ii) satisfies from every start `∫₀^∞ E[(π_⊥(x_⊥)/sup π_⊥)^{2/(D-1)} |v_⊥|²/D] dt ≤ (D-1)/(2 D Δ)`, (28) and every weak limit of
> stationary distributions of the chain as `h → 0` at fixed `D` and `γ_n` concentrates on `𝒞`.

**Where to look.** `productPotential` is the target, `noisyInside` is the score with errors in `V`, `collapsed` is the set `𝒞`, `collapsedLaw` is the
distribution in the part (ii), and `collapse` is the theorem. Convergence in finite-dimensional distributions is defined in `Process.lean`.

**Notation.** `π_V = e^{-L_V}` and `π_⊥ = e^{-L_⊥}`, so `L(x) = L_V(x_V) + L_⊥(x_⊥)` and `score L_V = ∇ log π_V`. The components `x_V` and `x_⊥` are
`inside V x` and `outside V x`, and `Vᗮ` is the orthogonal complement of `V`. `errorSize γ_n h` is the size `σ` of the errors for which
`γ_n = σ² h/2`. `pass h 0 s` is a step without a refresh.

**Differences from the paper.**
* That `log π` has two continuous derivatives is stated for `log π_V` and `log π_⊥`.
* "A diffusion" is written out: a Markov process whose means change at the rate that `diffusionOperator` (`PositionLimit.lean`) gives, with the matrix
  `subspaceNoise V γ_n` of the errors.
* In (28) the number `m` is any lower bound of `L_⊥`, and `(π_⊥/sup π_⊥)^{2/(D-1)}` is the case `m = inf L_⊥`. The theorem also says that the integral over
  all times exists. The condition `k ≥ 4` follows from `Δ > 0` and is not written there.
* The part (ii) names the stationary point `x₀ = x_⊥`, which does not change by the part (i), and the distribution of the state for this `x₀`.
* The number `M` in the part (iii) is any bound for `|∇ log π_V|`, for example the supremum.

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

/-- **The matrix** `G = √(2 γ_n D/k) P_V` for which these errors are `h^{-1/2} G ζ` at the noise friction `γ_n`. -/
noncomputable def subspaceNoise (V : Submodule ℝ E) (γn : ℝ) (_ : E) : E →L[ℝ] E := √(2 * γn * (dim E / dim V)) • V.starProjection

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

theorem noisyInside_field (hD : 2 ≤ Module.finrank ℝ E) {h : ℝ} (h0 : 0 < h) (s : E → E) {γn : ℝ} (gn : 0 ≤ γn) :
    noisyInside V s (errorSize γn h) = fun ζ y => s y + (√√(dim E) / √(h * √(dim E))) • subspaceNoise V γn y ζ := by
  have r0 := sqrt_pos.mpr (root_pos hD)
  have e : errorSize γn h * √(dim E / dim V) = √√(dim E) / √(h * √(dim E)) * √(2 * γn * (dim E / dim V)) := by
    rw [errorSize, sqrt_mul h0.le, div_mul_cancel_right₀ r0.ne', sqrt_div (by positivity), sqrt_mul (by positivity : 0 ≤ 2 * γn)]
    ring
  funext ζ y
  rw [noisyInside, e, mul_smul]
  rfl

/-- **The noiseless directions keep a velocity for a bounded time**, in the units of the paper. -/
theorem velocity_share (hD : 2 ≤ Module.finrank ℝ E) (hk : 0 < Module.finrank ℝ V) (e : Dir E) {LV : V → ℝ} {Lp : Vᗮ → ℝ} (cV : ContDiff ℝ 2 LV)
    (cp : ContDiff ℝ 3 Lp) {m M γn Δ : ℝ} (gn : 0 ≤ γn) (hm : ∀ x, m ≤ Lp x) (hM : ∀ x, ‖score LV x‖ ≤ M)
    (hΔ : Δ = dim E / (dim E - 1) * ((dim V - 3) / dim V) * γn - 1 / √(dim E) * M) (Δ0 : 0 < Δ) {z : State E} (hz : ‖z.2‖ = √(dim E)) {g : ℝ → ℝ}
    (hg : ∀ t, g t = ∫ y, exp (-(2 / (dim E - 1) * (Lp (outside V y.1) - m))) * (‖outside V y.2‖ ^ 2 / dim E)
      ∂limitProcess e (ll_score (V := V) (score_of cV).lip (score_of (cp.of_le (by norm_num))).lip)
        (LocallyLipschitz.const (√(2 * γn * (dim E / dim V)) • V.starProjection)) √√(dim E) t.toNNReal z) :
    IntegrableOn g (Set.Ioi 0) ∧ ∫ t in Set.Ioi 0, g t ≤ (dim E - 1) / (2 * dim E * Δ) := by
  have r0 := root_pos hD
  have d0 := dim_pos hD
  have d1 : 0 < dim E - 1 := by linarith [one_lt_dim hD]
  have k0 : 0 < dim V := by exact_mod_cast hk
  have rr : √(dim E) * √(dim E) = dim E := mul_self_sqrt d0.le
  obtain ⟨w, rfl⟩ := range_ofUnit hD hz
  have A := fun T : ℝ => occupation (V := V) (c := (dim E - 1)⁻¹) (τ := √√(dim E)) (r := √(2 * γn * (dim E / dim V))) (inv_pos.mpr d1).le (score_of cV).lip cp
    (score_of (cp.of_le (by norm_num))).lip (fderiv_score Lp) (M := exp (-(2 * (dim E - 1)⁻¹ * m))) (b := (dim E - 1)⁻¹ * M)
    (fun x => exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (hm _) (by positivity)))) (fun x => mul_le_mul_of_nonneg_left (hM x) (inv_pos.mpr d1).le) w
    (T := T)
  -- The integrand in both units.
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun t => ∫ x, AnisoTransverse.wt V (dim E - 1)⁻¹ Lp x.1 * ‖Vᗮ.starProjection (x.2 : E)‖ ^ 2
    ∂PE (score_of cV).lip (score_of (cp.of_le (by norm_num))).lip √(2 * γn * (dim E / dim V)) (dim E - 1)⁻¹ √√(dim E) t.toNNReal w := ⟨_, rfl⟩
  have on : g = fun t => exp (2 * (dim E - 1)⁻¹ * m) * f (t * √(dim E)) := funext fun t => by
    have c2 : (t * √(dim E)).toNNReal = t.toNNReal * root E := by
      rw [Real.toNNReal_mul' (sqrt_nonneg _)]
      congr 1
      exact Real.toNNReal_of_nonneg _
    rw [hg, hf, limitProcess, lift_ofUnit hD, (ofUnit_emb hD).integral_map]
    beta_reduce
    rw [c2, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    have n : ‖outside V (ofUnit x).2‖ ^ 2 / dim E = ‖Vᗮ.starProjection (x.2 : E)‖ ^ 2 := by
      rw [outside, ofUnit, map_smul, norm_smul, mul_pow, norm_of_nonneg r0.le, sq_sqrt d0.le, mul_div_cancel_left₀ _ d0.ne']
      rfl
    beta_reduce
    rw [n, AnisoTransverse.wt, ← mul_assoc, ← exp_add]
    congr 2
    change -(2 / (dim E - 1) * (Lp (outside V x.1) - m)) = 2 * (dim E - 1)⁻¹ * m + -(2 * (dim E - 1)⁻¹ * Lp (outside V x.1))
    ring
  have g0 : ∀ t, 0 ≤ g t := fun t => by rw [hg]; exact integral_nonneg fun y => by positivity
  -- Every finite time.
  have fin : ∀ T : ℝ, 0 ≤ T → IntervalIntegrable g volume 0 T ∧ ∫ t in (0 : ℝ)..T, g t ≤ (dim E - 1) / (2 * dim E * Δ) := fun T T0 => by
    obtain ⟨i, A⟩ := A (T * √(dim E)) (mul_nonneg T0 r0.le)
    rw [← hf] at i
    have sub : ∫ t in (0 : ℝ)..(T * √(dim E)), f t = √(dim E) * ∫ t in (0 : ℝ)..T, f (t * √(dim E)) := by
      have k := intervalIntegral.smul_integral_comp_mul_right (f := f) (a := 0) (b := T) √(dim E)
      rw [zero_mul, smul_eq_mul] at k
      exact k.symm
    change _ * (∫ t in (0 : ℝ)..(T * √(dim E)), (fun t : ℝ => ∫ x, AnisoTransverse.wt V (dim E - 1)⁻¹ Lp x.1 * ‖Vᗮ.starProjection (x.2 : E)‖ ^ 2
      ∂PE (score_of cV).lip (score_of (cp.of_le (by norm_num))).lip √(2 * γn * (dim E / dim V)) (dim E - 1)⁻¹ √√(dim E) t.toNNReal w) t) ≤ _ at A
    rw [← hf, sub] at A
    have p := mul_le_mul_of_nonneg_left A (exp_pos (2 * (dim E - 1)⁻¹ * m)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at p
    constructor
    · have := (i.comp_mul_right (c := √(dim E))).const_mul (exp (2 * (dim E - 1)⁻¹ * m))
      rwa [zero_div, mul_div_cancel_right₀ _ r0.ne', ← on] at this
    · rw [on, intervalIntegral.integral_const_mul, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right p d1.le |>.trans_eq (one_mul _))
      generalize (∫ t in (0 : ℝ)..T, f (t * √(dim E))) = J
      rw [AnisoTransverse.rate, mul_pow, sq_sqrt (sqrt_nonneg _), sq_sqrt (by positivity), hΔ]
      change _ = _ * (2 * (((dim E - 1)⁻¹ ^ 2 * √(dim E)) / 2 * (2 * γn * (dim E / dim V)) * (dim V - 3) - (dim E - 1)⁻¹ * M) * (√(dim E) * J)) * _
      generalize exp (2 * (dim E - 1)⁻¹ * m) = X
      generalize √(dim E) = q at rr r0 ⊢
      generalize dim V = k at k0 ⊢
      generalize dim E = D at rr d1 d0 ⊢
      subst rr
      have n : q ^ 2 - 1 ≠ 0 := by rw [sq]; exact d1.ne'
      field_simp
  -- All times.
  have int : IntegrableOn g (Set.Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded ((dim E - 1) / (2 * dim E * Δ)) 0 (b := fun n : ℕ => (n : ℝ))
      (fun n => (intervalIntegrable_iff_integrableOn_Ioc_of_le n.cast_nonneg).mp (fin n n.cast_nonneg).1) tendsto_natCast_atTop_atTop (.of_forall fun n => ?_)
    simp only [Real.norm_of_nonneg (g0 _)]
    exact (fin n n.cast_nonneg).2
  exact ⟨int, le_of_tendsto' (intervalIntegral_tendsto_integral_Ioi 0 int tendsto_natCast_atTop_atTop) fun n : ℕ => (fin n n.cast_nonneg).2⟩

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
    -- (ii) For `h → 0` at a fixed `γ_n > 0` there is a process `P` on the states with the speed `√D`,
    (∀ γn : ℝ, 0 < γn → ∃ P : ℝ≥0 → Kernel (State E) (State E), MarkovProcess P ∧
      (∀ (t : ℝ≥0) (z : State E), ‖z.2‖ = √(dim E) → ∀ᵐ y ∂P t z, ‖y.2‖ = √(dim E)) ∧
      -- to which the chain with any start converges. It is the diffusion with the operator `diffusionOperator`.
      (∀ (start : Measure (State E)) [IsProbabilityMeasure start], (∀ᵐ z ∂start, ‖z.2‖ = √(dim E)) →
        ConvergesTo (fun h => pass h 0 (noisyInside V (score (productPotential V LV Lp)) (errorSize γn h))) (normalDraws E) start P) ∧
      (∀ f : State E → ℝ, ContDiff ℝ 3 f → HasCompactSupport f → ∀ (t : ℝ≥0) (z : State E), ‖z.2‖ = √(dim E) →
        ∫ y, f y ∂P t z - f z = ∫ r in (0 : ℝ)..t, ∫ y, diffusionOperator (score (productPotential V LV Lp)) (subspaceNoise V γn) f y ∂P r.toNNReal z) ∧
      -- It leaves the distribution with the power of `π_V` on `𝒞` invariant.
      ((Integrable fun x : V => exp (-((dim V - 1) / (dim E - 1) * LV x))) → ∀ x₀ : Vᗮ, score Lp x₀ = 0 →
        ∀ t, (P t).Invariant (collapsedLaw V LV x₀)) ∧
      -- (iii) Let `Δ > 0` be the number in (27). From every start the integral over all times of the noiseless share `|v_⊥|²/D`, weighted with a power of
      -- `π_⊥/sup π_⊥`, exists and is at most the number in (28).
      (ContDiff ℝ 3 Lp → ∀ m M Δ : ℝ, (∀ x, m ≤ Lp x) → (∀ x, ‖score LV x‖ ≤ M) →
        Δ = dim E / (dim E - 1) * ((dim V - 3) / dim V) * γn - 1 / √(dim E) * M → 0 < Δ → ∀ z : State E, ‖z.2‖ = √(dim E) →
        IntegrableOn (fun t : ℝ => ∫ y, exp (-(2 / (dim E - 1) * (Lp (outside V y.1) - m))) * (‖outside V y.2‖ ^ 2 / dim E) ∂P t.toNNReal z) (Set.Ioi 0) ∧
        ∫ t in Set.Ioi (0 : ℝ), ∫ y, exp (-(2 / (dim E - 1) * (Lp (outside V y.1) - m))) * (‖outside V y.2‖ ^ 2 / dim E) ∂P t.toNNReal z ≤
          (dim E - 1) / (2 * dim E * Δ))) ∧
    -- Weak limits of stationary distributions are concentrated on `𝒞`.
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
  have lK : LocallyLipschitz (subspaceNoise V γn) := LocallyLipschitz.const _
  have eS := score_product (V := V) (smoothV.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)) (smoothP.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
  refine ⟨limitProcess e ls lK √√(dim E), limitProcess_markov hD e ls lK _, fun t _ hz => limitProcess_speed hD e ls lK _ t hz, fun start _ hs h h0 => ?_, fun f hf cf t z hz => ?_, fun iV x₀ hx t =>
    collapsed_invariant hk hD smoothV smoothP iV hx _ _ e _, fun c3 m M Δ hm hM hΔ Δ0 z hz =>
    velocity_share hD (by omega) e smoothV c3 gn.le hm hM hΔ Δ0 hz fun _ => rfl⟩
  · have A := converges hD e ls lK √√(dim E) start hs h h0
    have eF : ∀ i, pass (h i) 0 (noisyInside V (score (productPotential V LV Lp)) (errorSize γn (h i))) =
        pass (h i) 0 fun ζ y => AnisoCollapse.score V (score LV) (score Lp) y + (√√(dim E) / √(h i * √(dim E))) • subspaceNoise V γn y ζ := fun i => by
      rw [noisyInside_field hD (h0 i) _ gn.le, eS]
    simp only [eF]
    exact A
  · rw [eS]; exact forward_equation hD e ls lK hf cf t hz

/-- **The conditions can hold.** For `k ≥ 4`, `π_V ∝ (1 + |x|²)^{-A}` and a normal `π_⊥` the potentials satisfy the assumptions of the part (iii) with `M = A`,
and the inequality (27) holds for every large noise friction. -/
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
