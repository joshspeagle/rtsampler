import RTS.Paper.Thermostat.ScalarFrictionLimit

/-!
# Scalar friction yields anisotropic variances (`prop:one-friction`, Proposition 1)

The paper (writing `γ` for the scalar friction of SGHMC and `x_⋆` for the Gaussian mean, called `Γ` and `m` in the Lean definitions below):

> **Proposition 1 (Scalar friction yields anisotropic variances).** Let `π = N(x_⋆, H⁻¹)`, and suppose the batch-mean error `ζ̄` has a constant
> covariance matrix `Σ ∈ ℝ^{D × D}` independent of `x`. Run SGHMC with any assumed noise level `σ̄² ≥ 0`, scalar friction `γ > 0` with
> `γ ≥ h σ̄² / 2`, and step size satisfying `h² λ_max(H) + 2γh < 4`. From any initial state with finite second moments, the covariance matrix of
> the midpoints `x + (h/2) v` converges to one matrix `S`. With `M = I_D + (h/(2γ)) (Σ - σ̄² I_D)`,
>
> (i) `tr(HS) = tr(M)`, which equals `D` for the exact average noise variance `σ̄² = tr(Σ)/D`.
>
> (ii) `λ_min(M) H⁻¹ ≼ S ≼ λ_max(M) H⁻¹`, and `S = H⁻¹ M` whenever `H` and `Σ` commute.
>
> For `H = I_D`, `Σ ≠ 0`, and `σ̄² = tr(Σ)/D` this gives
>
> `S = (1 - θ) I_D + θ Σ / σ̄²`, `θ = h σ̄² / (2γ) ∈ (0, 1]`.

One step of SGHMC is `x' = x + h v`, `v' = (1 - γh) v + h ḡ(x') + (2γh - h² σ̄²)^{1/2} ξ`.

**Where to look.** `sghmcStep` is equation (5). `one_friction_posterior` is the proposition, and `one_friction` is its last sentence.
`SghmcLimit` in the file `ScalarFrictionLimit.lean` lists the properties of the limit: `trace` with `SghmcLimit.calibrated` is part
(i), and `lower`, `upper` and `commute` are part (ii). `two_directions` is the example with the variances `3/2` and `1/2` that follows the
proposition in the paper.

**Notation.** `ℝ^D` is a Euclidean space `E`, a matrix is a linear map `E →L[ℝ] E`, and `1` is the identity matrix. `gbar x s` is the
estimate `ḡ(x)` of the score at the position `x`, computed from the random draw `s`, whose distribution is `ρ`. `covMatrix` is the
covariance matrix of a random vector, and `mid h z` is the midpoint `x + (h/2) v` of the state `z = (x, v)`.

**Differences from the paper.**
* The paper calls `ḡ` unbiased in the text before the proposition. In Lean this is the assumption `unbiased`: the mean of `ḡ(x)` is the
  score `-H (x - m)`.
* Lean asks that `ḡ(x)` is a measurable function of the position and of the draw.
* The bounds in part (ii) are stated for all numbers `lo` and `up` with `lo I ≼ Σ ≼ up I`. The extreme eigenvalues of `Σ` give `λ_min(M)` and
  `λ_max(M)`.
* `SghmcLimit` also contains the limit of the covariance matrices of the velocities, and `S` entry by entry between eigenvectors of `H`.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

open ScalarFriction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Type*}

/-! ### Definitions -/

/-- **One step of SGHMC**, equation (5), from the state `z = (x, v)`. The random numbers `u = (s, ξ)` are the draw `s` of the batch and
the normal vector `ξ`. The number `σsq` is the noise level that the algorithm assumes. -/
noncomputable def sghmcStep (h Γ σsq : ℝ) (gbar : E → Ω → E) (z : State E) (u : Ω × E) : State E :=
  (z.1 + h • z.2, (1 - Γ * h) • z.2 + h • gbar (z.1 + h • z.2) u.1 + √(2 * Γ * h - h ^ 2 * σsq) • u.2)

/-- The average `σ̄² = tr Σ / D` of the variances of the noise. -/
noncomputable def averageNoise (noiseCov : E →L[ℝ] E) : ℝ :=
  LinearMap.trace ℝ E (noiseCov : E →ₗ[ℝ] E) / Module.finrank ℝ E

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω]

/-- The distribution of all random numbers of a run of SGHMC: the start, and independent pairs `(s, ξ)` for all steps with
`ξ ~ N(0, I_D)`. -/
noncomputable def sghmcLaw (ρ : Measure Ω) [IsProbabilityMeasure ρ] (start : Measure (State E)) :
    Measure (State E × (ℕ → Ω × E)) := start.prod (Measure.infinitePi fun _ => ρ.prod (stdGaussian E))

instance (ρ : Measure Ω) [IsProbabilityMeasure ρ] (start : Measure (State E)) [IsProbabilityMeasure start] :
    IsProbabilityMeasure (sghmcLaw ρ start) := by unfold sghmcLaw; infer_instance

/-! ### One step

The variance of a linear function of the midpoint and the velocity after one step is the variance of another linear function before it,
plus the noise of the step. -/

section noise

variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] {μ : Measure S} [IsProbabilityMeasure μ] {ρ : Measure U}
  [IsProbabilityMeasure ρ]

/-- Noise with mean zero and the variance `c`, given the state, adds `c` to the variance. -/
theorem variance_add_noise {f : S → ℝ} {e : S → U → ℝ} {c : ℝ} (hf : MemLp f 2 μ) (me : Measurable fun q : S × U => e q.1 q.2)
    (e2 : ∀ z, MemLp (e z) 2 ρ) (e0 : ∀ z, ∫ u, e z u ∂ρ = 0) (ec : ∀ z, Var[e z; ρ] = c) :
    MemLp (fun q : S × U => f q.1 + e q.1 q.2) 2 (μ.prod ρ) ∧
      Var[fun q : S × U => f q.1 + e q.1 q.2; μ.prod ρ] = Var[f; μ] + c := by
  have es : ∀ z, ∫ u, e z u ^ 2 ∂ρ = c := fun z => by rw [← ec z, variance_of_integral_eq_zero (e2 z).aemeasurable (e0 z)]
  have he : MemLp (fun q : S × U => e q.1 q.2) 2 (μ.prod ρ) := by
    refine (memLp_two_iff_integrable_sq me.aestronglyMeasurable).mpr ?_
    refine (integrable_prod_iff (me.pow_const 2).aestronglyMeasurable).mpr ⟨.of_forall fun z => (e2 z).integrable_sq, ?_⟩
    simp only [norm_pow, Real.norm_eq_abs, sq_abs, es]
    exact integrable_const _
  have hf' : MemLp (fun q : S × U => f q.1) 2 (μ.prod ρ) := hf.comp_fst ρ
  have i3 : ∫ q : S × U, e q.1 q.2 ∂μ.prod ρ = 0 := by rw [integral_prod _ (he.integrable one_le_two)]; simp [e0]
  have i4 : Var[fun q : S × U => e q.1 q.2; μ.prod ρ] = c := by
    rw [variance_of_integral_eq_zero he.aemeasurable i3, integral_prod _ he.integrable_sq]; simp [es]
  have i5 : cov[fun q : S × U => f q.1, fun q : S × U => e q.1 q.2; μ.prod ρ] = 0 := by
    rw [covariance_eq_sub hf' he, i3, mul_zero, sub_zero]
    exact (integral_prod _ (hf'.integrable_mul he)).trans (by simp [integral_const_mul, e0])
  refine ⟨hf'.add he, ?_⟩
  rw [variance_fun_add hf' he, i4, i5, measurePreserving_fst.variance_fun_comp hf.aemeasurable]; ring

end noise

variable {ρ : Measure Ω} [IsProbabilityMeasure ρ] {gbar : E → Ω → E} {noiseCov H : E →L[ℝ] E} {m : E}

/-- The noise of one step along the vector `a` has mean zero and the variance `h² a · Σ a + (2Γh - h² σ²) |a|²`. -/
theorem step_noise (finite : ∀ x, MemLp (gbar x) 2 ρ) (unbiased : ∀ x, ∫ s, gbar x s ∂ρ = -H (x - m))
    (constant : ∀ x, covMatrix ρ (gbar x) = noiseCov) {h Γ σsq : ℝ} (enough : 0 ≤ 2 * Γ * h - h ^ 2 * σsq) (a x : E) :
    let e : Ω × E → ℝ := fun u => (h * ⟪a, gbar x u.1⟫ + h * ⟪a, H (x - m)⟫) + √(2 * Γ * h - h ^ 2 * σsq) * ⟪a, u.2⟫
    MemLp e 2 (ρ.prod (stdGaussian E)) ∧ ∫ u, e u ∂ρ.prod (stdGaussian E) = 0 ∧
      Var[e; ρ.prod (stdGaussian E)] = h ^ 2 * ⟪a, noiseCov a⟫ + (2 * Γ * h - h ^ 2 * σsq) * ‖a‖ ^ 2 := by
  intro e
  obtain ⟨g1, g2, g3⟩ := NoiseLimit.gm a
  have m0 := (memLp_form (finite x) a).const_mul h
  have mf : MemLp (fun s => h * ⟪a, gbar x s⟫ + h * ⟪a, H (x - m)⟫) 2 ρ := m0.add (memLp_const _)
  have mg := g1.const_mul √(2 * Γ * h - h ^ 2 * σsq)
  have f0 : ∫ s, (h * ⟪a, gbar x s⟫ + h * ⟪a, H (x - m)⟫) ∂ρ = 0 := by
    rw [integral_add (m0.integrable one_le_two) (integrable_const _), integral_const_mul,
      integral_inner ((finite x).integrable one_le_two), unbiased, inner_neg_right]
    simp
  refine ⟨(mf.comp_fst _).add (mg.comp_snd _), ?_, ?_⟩
  · refine (integral_add ((mf.comp_fst _).integrable one_le_two) ((mg.comp_snd _).integrable one_le_two)).trans ?_
    rw [integral_fun_fst (f := fun s => h * ⟪a, gbar x s⟫ + h * ⟪a, H (x - m)⟫), f0,
      integral_fun_snd (f := fun ξ : E => √(2 * Γ * h - h ^ 2 * σsq) * ⟪a, ξ⟫), integral_const_mul, g2]
    simp
  · refine (variance_add_prod mf mg).trans ?_
    rw [variance_add_const m0.aestronglyMeasurable, variance_const_mul, ← covMatrix_form (finite x), constant, variance_const_mul,
      variance_of_integral_eq_zero g1.aemeasurable g2, g3, Real.sq_sqrt enough]

/-- The linear function with the coefficients `y` of the midpoint and the velocity. -/
noncomputable def stateForm (h : ℝ) (m : E) (y : E × E) (z : State E) : ℝ := ⟪y.1, mid h z - m⟫ + ⟪y.2, z.2⟫

theorem stateForm_measurable (h : ℝ) (y : E × E) : Measurable (stateForm h m y) := by unfold stateForm mid; fun_prop

/-- **The variances after one step.** The step acts on the linear functions by `move`, and its noise adds `2Γh e · M e` along the
direction `e` of the kick. -/
theorem variance_step (symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (measurable : Measurable fun q : E × Ω => gbar q.1 q.2)
    (finite : ∀ x, MemLp (gbar x) 2 ρ) (unbiased : ∀ x, ∫ s, gbar x s ∂ρ = -H (x - m))
    (constant : ∀ x, covMatrix ρ (gbar x) = noiseCov) {h Γ σsq : ℝ} (hΓ : 0 < Γ) (enough : 0 ≤ 2 * Γ * h - h ^ 2 * σsq)
    {X : Measure (State E)} [IsProbabilityMeasure X] (hX : ∀ y, MemLp (stateForm h m y) 2 X) (y : E × E) :
    MemLp (stateForm h m y) 2 ((X.prod (ρ.prod (stdGaussian E))).map fun q => sghmcStep h Γ σsq gbar q.1 q.2) ∧
      Var[stateForm h m y; (X.prod (ρ.prod (stdGaussian E))).map fun q => sghmcStep h Γ σsq gbar q.1 q.2] =
        Var[stateForm h m (move H (Γ * h) h y); X] + 2 * (Γ * h) * ⟪kickDir h y, heatRatio h Γ σsq noiseCov (kickDir h y)⟫ := by
  have mb : Measurable fun q : State E × (Ω × E) => gbar (q.1.1 + h • q.1.2) q.2.1 :=
    measurable.comp (by fun_prop : Measurable fun q : State E × (Ω × E) => (q.1.1 + h • q.1.2, q.2.1))
  have mF : Measurable fun q : State E × (Ω × E) => sghmcStep h Γ σsq gbar q.1 q.2 := by unfold sghmcStep; fun_prop
  have e : ∀ q : State E × (Ω × E), stateForm h m y (sghmcStep h Γ σsq gbar q.1 q.2) = stateForm h m (move H (Γ * h) h y) q.1 +
      ((h * ⟪kickDir h y, gbar (q.1.1 + h • q.1.2) q.2.1⟫ + h * ⟪kickDir h y, H (q.1.1 + h • q.1.2 - m)⟫) +
        √(2 * Γ * h - h ^ 2 * σsq) * ⟪kickDir h y, q.2.2⟫) := fun q => by
    obtain ⟨⟨x, v⟩, s, ξ⟩ := q
    have k : ∀ w, ⟪kickDir h y, w⟫ = h / 2 * ⟪y.1, w⟫ + ⟪y.2, w⟫ := fun w => by rw [kickDir_apply, inner_add_left, real_inner_smul_left]
    simp only [stateForm, mid, sghmcStep, move_apply, inner_sub_left, inner_add_left, real_inner_smul_left, symm]
    simp only [k, inner_add_right, inner_sub_right, real_inner_smul_right, map_add, map_sub, _root_.map_smul]; ring
  have noise := fun z : State E => step_noise finite unbiased constant enough (kickDir h y) (z.1 + h • z.2)
  have N := variance_add_noise (hX (move H (Γ * h) h y)) (e := fun (z : State E) (u : Ω × E) =>
      (h * ⟪kickDir h y, gbar (z.1 + h • z.2) u.1⟫ + h * ⟪kickDir h y, H (z.1 + h • z.2 - m)⟫) +
        √(2 * Γ * h - h ^ 2 * σsq) * ⟪kickDir h y, u.2⟫)
    (by fun_prop) (fun z => (noise z).1) (fun z => (noise z).2.1) fun z => (noise z).2.2
  rw [memLp_map_measure_iff (stateForm_measurable h y).aestronglyMeasurable mF.aemeasurable,
    variance_map (stateForm_measurable h y).aemeasurable mF.aemeasurable]
  simp only [Function.comp_def, e]
  refine ⟨N.1, N.2.trans (congrArg _ ?_)⟩
  change _ = 2 * (Γ * h) * ⟪kickDir h y, kickDir h y + (h / (2 * Γ)) • (noiseCov (kickDir h y) - σsq • kickDir h y)⟫
  rw [inner_add_right, real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp; ring

/-! ### The proposition -/

/-- **Proposition 1** (`prop:one-friction`). The score of `N(m, H⁻¹)` at `x` is `-H (x - m)`, and `ḡ(x)` is an unbiased estimate of
it whose covariance matrix `Σ` does not depend on `x`. For every friction `Γ > 0`, every assumed noise level `σ²` with `h σ² ≤ 2Γ` and
every step with `h² λ_max(H) + 2Γh < 4` there are two matrices `S` and `W` with the properties listed in `SghmcLimit`. From every start
with finite second moments the covariance matrices of the midpoints `x + (h/2) v` converge to `S`, and those of the velocities to `W`. -/
theorem one_friction_posterior {Hinv : E →L[ℝ] E}
    -- the posterior `N(m, H⁻¹)`
    (symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (pos : ∀ x, x ≠ 0 → 0 < ⟪x, H x⟫) (inverse : H * Hinv = 1)
    -- the estimates of the score
    (measurable : Measurable fun q : E × Ω => gbar q.1 q.2) (finite : ∀ x, MemLp (gbar x) 2 ρ)
    (unbiased : ∀ x, ∫ s, gbar x s ∂ρ = -H (x - m)) (constant : ∀ x, covMatrix ρ (gbar x) = noiseCov)
    -- the friction, the assumed noise level and the step size
    {h Γ σsq : ℝ} (hh : 0 < h) (hΓ : 0 < Γ) (enough : h * σsq ≤ 2 * Γ) (stable : h ^ 2 * largestEigenvalue H + 2 * Γ * h < 4) :
    ∃ S W : E →L[ℝ] E, SghmcLimit h Γ σsq H Hinv noiseCov S W ∧ ∀ start : Measure (State E), IsProbabilityMeasure start →
      MemLp id 2 start → CovConverges (sghmcLaw ρ start) (fun k ω => mid h (path (sghmcStep h Γ σsq gbar) ω.1 ω.2 k)) S ∧
        CovConverges (sghmcLaw ρ start) (fun k ω => (path (sghmcStep h Γ σsq gbar) ω.1 ω.2 k).2) W := by
  have sC : ∀ x y, ⟪noiseCov x, y⟫ = ⟪x, noiseCov y⟫ := fun x y => by rw [← constant 0]; exact covMatrix_sym (finite 0) x y
  have en : 0 ≤ 2 * Γ * h - h ^ 2 * σsq := by nlinarith
  obtain ⟨S, W, L, sS, sW, conv⟩ := exists_limit symm pos inverse sC hh hΓ stable σsq
  refine ⟨S, W, L, fun start _ start_finite => ?_⟩
  obtain ⟨F, hF⟩ : ∃ F, F = sghmcStep h Γ σsq gbar := ⟨_, rfl⟩
  have mF : Measurable fun q : State E × (Ω × E) => F q.1 q.2 := by
    have : Measurable fun q : State E × (Ω × E) => gbar (q.1.1 + h • q.1.2) q.2.1 :=
      measurable.comp (by fun_prop : Measurable fun q : State E × (Ω × E) => (q.1.1 + h • q.1.2, q.2.1))
    rw [hF]; unfold sghmcStep; fun_prop
  -- the law after `k` steps
  obtain ⟨X, hX⟩ : ∃ X : ℕ → Measure (State E), X = fun k => (fun X : Measure (State E) =>
    (X.prod (ρ.prod (stdGaussian E))).map fun q => F q.1 q.2)^[k] start := ⟨_, rfl⟩
  have law : ∀ k, (sghmcLaw ρ start).map (fun ω => path F ω.1 ω.2 k) = X k := fun k => by rw [hX]; exact law_path mF start k
  have mp : ∀ k, Measurable fun ω : State E × (ℕ → Ω × E) => path F ω.1 ω.2 k := path_measurable mF
  have pX : ∀ k, IsProbabilityMeasure (X k) := fun k => by
    rw [← law]; exact (Measure.isProbabilityMeasure_map_iff (mp k).aemeasurable).mpr inferInstance
  have X0 : X 0 = start := by rw [hX]; rfl
  have next : ∀ k, X (k + 1) = ((X k).prod (ρ.prod (stdGaussian E))).map fun q => sghmcStep h Γ σsq gbar q.1 q.2 := fun k => by
    rw [hX, ← hF]; exact Function.iterate_succ_apply' _ _ _
  -- the start
  have pair : MemLp (fun z : State E => (mid h z - m, z.2)) 2 start :=
    (((ContinuousLinearMap.fst ℝ E E + (h / 2) • ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.snd ℝ E E)).comp_memLp'
      start_finite).sub (memLp_const (m, 0)) |>.ae_eq (.of_forall fun z => by simp [mid])
  have small : ∀ (y : E × E) z, ‖stateForm h m y z‖ ≤ 2 * ‖y‖ * ‖(mid h z - m, z.2)‖ := fun y z => by
    have a := abs_real_inner_le_norm y.1 (mid h z - m)
    have b := abs_real_inner_le_norm y.2 z.2
    have c := mul_le_mul (norm_fst_le y) (norm_fst_le (mid h z - m, z.2)) (norm_nonneg _) (norm_nonneg _)
    have d := mul_le_mul (norm_snd_le y) (norm_snd_le (mid h z - m, z.2)) (norm_nonneg _) (norm_nonneg _)
    refine (abs_add_le _ _).trans ?_
    linarith
  have mem : ∀ k y, MemLp (stateForm h m y) 2 (X k) := fun k => by
    induction k with
    | zero => intro y; rw [X0]; exact pair.of_le_mul (stateForm_measurable h y).aestronglyMeasurable (.of_forall (small y))
    | succ k ih => intro y; rw [next]; exact (variance_step symm measurable finite unbiased constant hΓ en ih y).1
  have lim := conv (u := fun k y => Var[stateForm h m y; X k]) (C := 4 * ∫ z : State E, ‖(mid h z - m, z.2)‖ ^ 2 ∂start)
    (fun y => variance_nonneg _ _) (fun y => ?_) fun k y => ?_
  · have form : ∀ (f : State E → E), Measurable f → ∀ (a : E) (y : E × E) (c : ℝ), (∀ z, ⟪a, f z⟫ = stateForm h m y z + c) → ∀ k,
        MemLp (fun ω => ⟪a, f (path F ω.1 ω.2 k)⟫) 2 (sghmcLaw ρ start) ∧
          Var[fun ω => ⟪a, f (path F ω.1 ω.2 k)⟫; sghmcLaw ρ start] = Var[stateForm h m y; X k] := fun f mf a y c hc k => by
      have g := (mem k y).add (memLp_const c)
      have mg : Measurable fun z => stateForm h m y z + c := (stateForm_measurable h y).add_const c
      rw [← law] at g ⊢
      simp only [hc]
      refine ⟨(memLp_map_measure_iff mg.aestronglyMeasurable (mp k).aemeasurable).mp g, ?_⟩
      rw [← variance_add_const (stateForm_measurable h y).aestronglyMeasurable c, variance_map mg.aemeasurable (mp k).aemeasurable]
      rfl
    have fq := fun a => form (mid h) (by unfold mid; fun_prop) a (a, 0) ⟪a, m⟫ fun z => by simp [stateForm, inner_sub_right]
    have fv := fun a => form Prod.snd measurable_snd a (0, a) 0 fun z => by simp [stateForm]
    rw [← hF]
    exact ⟨covConverges_of_variance (fun k => memLp_of_forms fun a => (fq a k).1) sS fun a => (lim a).1.congr fun k => (fq a k).2.symm,
      covConverges_of_variance (fun k => memLp_of_forms fun a => (fv a k).1) sW fun a => (lim a).2.congr fun k => (fv a k).2.symm⟩
  · simp only [X0]
    have i := pair.integrable_norm_pow two_ne_zero
    refine (variance_le_expectation_sq (stateForm_measurable h y).aestronglyMeasurable).trans ?_
    rw [mul_right_comm, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (i.const_mul _) (.of_forall fun z => ?_)
    change stateForm h m y z ^ 2 ≤ 4 * ‖y‖ ^ 2 * ‖(mid h z - m, z.2)‖ ^ 2
    rw [← sq_abs]
    calc _ ≤ (2 * ‖y‖ * ‖(mid h z - m, z.2)‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (small y z) 2
      _ = _ := by ring
  · simp only [next]; exact (variance_step symm measurable finite unbiased constant hΓ en (mem k) y).2

omit [MeasurableSpace E] [BorelSpace E] in
/-- **The calibrated friction gets the average right.** If the algorithm assumes the average noise `σ² = tr Σ / D`, then `tr(H S) = D` for
every `H` and `Σ`. In coordinates in which the posterior is `N(0, I_D)` this is the sum of the `D` variances. The individual variances can be
wrong (`two_directions`). -/
theorem SghmcLimit.calibrated {Hinv S W : E →L[ℝ] E} {h Γ : ℝ} (L : SghmcLimit h Γ (averageNoise noiseCov) H Hinv noiseCov S W) :
    LinearMap.trace ℝ E (H * S : E →L[ℝ] E) = Module.finrank ℝ E := by
  rw [L.trace, averageNoise]
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ E) with d | d
  · have := Module.finrank_zero_iff.mp d
    rw [d, Subsingleton.elim noiseCov 0]; simp
  · have : (Module.finrank ℝ E : ℝ) ≠ 0 := by positivity
    field_simp; ring

/-! ### The standard normal posterior -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- A symmetric positive semidefinite matrix that is not zero has a positive trace. -/
theorem averageNoise_pos {C : E →L[ℝ] E} (sC : ∀ x y, ⟪C x, y⟫ = ⟪x, C y⟫) (C0 : ∀ x, 0 ≤ ⟪x, C x⟫) (ne : C ≠ 0) : 0 < averageNoise C := by
  obtain ⟨e, he⟩ : ∃ e, e = stdOrthonormalBasis ℝ E := ⟨_, rfl⟩
  have tr : LinearMap.trace ℝ E (C : E →ₗ[ℝ] E) = ∑ i, ⟪e i, C (e i)⟫ := LinearMap.trace_eq_sum_inner _ e
  have z : ∃ i, 0 < ⟪e i, C (e i)⟫ := by
    by_contra! hn
    refine ne ?_
    have k : ∀ i, C (e i) = 0 := fun i => by
      have q := DampCov.cs sC (fun x => by rw [real_inner_comm]; exact C0 x)
        (fun x => (real_inner_le_norm _ _).trans (by nlinarith [C.le_opNorm x, norm_nonneg x] : ‖C x‖ * ‖x‖ ≤ ‖C‖ * ‖x‖ ^ 2))
        (norm_pos_iff.mpr ne) (e i)
      rw [real_inner_comm] at q
      have : ‖C (e i)‖ ^ 2 ≤ 0 := q.trans (by nlinarith [hn i, norm_nonneg C])
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (C (e i))])
    ext x
    rw [← e.sum_repr' x, map_sum]
    simp [k]
  obtain ⟨i, hi⟩ := z
  rw [averageNoise, tr]
  refine div_pos (sum_pos' (fun j _ => C0 _) ⟨i, mem_univ _, hi⟩) ?_
  exact_mod_cast (Fin.pos i)

/-- **The last sentence of Proposition 1.** The posterior is `N(0, I_D)`, the covariance matrix `Σ` of the errors is not zero, and the
algorithm assumes the average noise `σ² = tr Σ / D`. Then `θ = h σ² / (2Γ)` lies in `(0, 1]`, and from every start with finite second moments
the covariance matrices of the midpoints converge to `(1 - θ) I + θ Σ / σ²`. -/
theorem one_friction {ρ : Measure Ω} [IsProbabilityMeasure ρ] {gbar : E → Ω → E} {noiseCov : E →L[ℝ] E}
    -- `ḡ(x)` is an unbiased estimate of the score `-x` of `N(0, I_D)`, and its covariance matrix `Σ ≠ 0` does not depend on `x`
    (measurable : Measurable fun q : E × Ω => gbar q.1 q.2) (finite : ∀ x, MemLp (gbar x) 2 ρ)
    (unbiased : ∀ x, ∫ s, gbar x s ∂ρ = -x) (constant : ∀ x, covMatrix ρ (gbar x) = noiseCov) (noise : noiseCov ≠ 0)
    -- the friction and the step size
    {h Γ σsq θ : ℝ} (hh : 0 < h) (average : σsq = averageNoise noiseCov) (enough : h * σsq / 2 ≤ Γ) (stable : h ^ 2 + 2 * Γ * h < 4)
    (share : θ = h * σsq / (2 * Γ))
    -- a start with finite second moments
    {start : Measure (State E)} [IsProbabilityMeasure start] (start_finite : MemLp id 2 start) :
    -- `θ ∈ (0, 1]`, and the covariance matrix of the midpoints converges to `S`
    0 < θ ∧ θ ≤ 1 ∧ CovConverges (sghmcLaw ρ start) (fun k ω => mid h (path (sghmcStep h Γ σsq gbar) ω.1 ω.2 k))
      ((1 - θ) • 1 + (θ / σsq) • noiseCov) := by
  have sC : ∀ x y, ⟪noiseCov x, y⟫ = ⟪x, noiseCov y⟫ := fun x y => by rw [← constant 0]; exact covMatrix_sym (finite 0) x y
  have C0 : ∀ x, 0 ≤ ⟪x, noiseCov x⟫ := fun x => by rw [← constant 0, covMatrix_form (finite 0)]; exact variance_nonneg _ _
  have σ0 : 0 < σsq := by rw [average]; exact averageNoise_pos sC C0 noise
  have Γ0 : 0 < Γ := lt_of_lt_of_le (by positivity) enough
  have top : h ^ 2 * largestEigenvalue (1 : E →L[ℝ] E) ≤ h ^ 2 := largest_le_of_form (fun _ _ => rfl) (sq_nonneg h) (sq_nonneg h) fun x =>
    le_of_eq (congrArg _ (real_inner_self_eq_norm_sq x))
  obtain ⟨S, W, L, conv⟩ := one_friction_posterior (H := 1) (Hinv := 1) (m := 0) (σsq := σsq) (fun _ _ => rfl)
    (fun x hx => by change 0 < ⟪x, x⟫; rw [real_inner_self_eq_norm_sq]; have := norm_pos_iff.mpr hx; positivity) (one_mul 1) measurable
    finite (fun x => by rw [unbiased, sub_zero]; rfl) constant hh Γ0 (by linarith) (by linarith)
  have e : S = (1 - θ) • 1 + (θ / σsq) • noiseCov := by
    rw [(L.commute (by rw [one_mul, mul_one])).1, one_mul, heatRatio, share, show h * σsq / (2 * Γ) / σsq = h / (2 * Γ) by field_simp]
    module
  rw [share]
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith), share ▸ e ▸ (conv start inferInstance start_finite).1⟩

/-! ### The example with two directions -/

/-- The first coordinate alone receives noise: `Σ = diag(1, 0)`. -/
noncomputable def firstOnly (x s : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := -x + s 0 • EuclideanSpace.single 0 1

/-- **The example after Proposition 1.** The batches act on the first of two parameters alone and supply half of the heat, `θ = 1/2`. The
two sampled variances are `3/2` and `1/2` although their average is one. In particular the assumptions of the proposition can hold. -/
theorem two_directions :
    let P := sghmcLaw (stdGaussian (EuclideanSpace ℝ (Fin 2))) (Measure.dirac (0 : State (EuclideanSpace ℝ (Fin 2))))
    let q := fun k (ω : State (EuclideanSpace ℝ (Fin 2)) × (ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) =>
      mid (1 / 2) (path (sghmcStep (1 / 2) (1 / 4) (1 / 2) firstOnly) ω.1 ω.2 k)
    Tendsto (fun k => Var[fun ω => q k ω 0; P]) atTop (𝓝 (3 / 2)) ∧ Tendsto (fun k => Var[fun ω => q k ω 1; P]) atTop (𝓝 (1 / 2)) := by
  intro P q
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin 2), e = EuclideanSpace.single 0 1 := ⟨_, rfl⟩
  have e1 : ‖e‖ = 1 := by rw [he]; simp
  have at0 : ∀ s : EuclideanSpace ℝ (Fin 2), ⟪e, s⟫ = s 0 := fun s => by rw [he]; simp [EuclideanSpace.inner_single_left]
  have form : ∀ x, firstOnly x = fun s => -x + ⟪e, s⟫ • e := fun x => by ext s : 1; rw [at0, he]; rfl
  have m1 : MemLp (fun s : EuclideanSpace ℝ (Fin 2) => ⟪e, s⟫ • e) 2 (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    (ContinuousLinearMap.toSpanSingleton ℝ e).comp_memLp' (NoiseLimit.gm e).1
  have m2 : ∀ x, MemLp (firstOnly x) 2 (stdGaussian (EuclideanSpace ℝ (Fin 2))) := fun x => by
    rw [form]; exact (memLp_const (-x)).add m1
  -- the covariance matrix of the noise is `diag(1, 0)`
  have cov : ∀ x, covMatrix (stdGaussian (EuclideanSpace ℝ (Fin 2))) (firstOnly x) = outer e := fun x => by
    refine ext_of_form (covMatrix_sym (m2 x)) (fun a b => ?_) fun a => ?_
    · rw [outer_apply, outer_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm a e]; ring
    · rw [real_inner_comm, covMatrix_form (m2 x), form, outer_apply, real_inner_smul_left]
      have : (fun s : EuclideanSpace ℝ (Fin 2) => ⟪a, -x + ⟪e, s⟫ • e⟫) = fun s => ⟪a, e⟫ * ⟪e, s⟫ + ⟪a, -x⟫ := by
        ext s; rw [inner_add_right, real_inner_smul_right]; ring
      rw [this, variance_add_const ((NoiseLimit.gm e).1.aestronglyMeasurable.const_mul _), variance_const_mul,
        variance_of_integral_eq_zero (NoiseLimit.gm e).1.aemeasurable (NoiseLimit.gm e).2.1, (NoiseLimit.gm e).2.2, e1, real_inner_comm a e]
      ring
  have tr : averageNoise (outer e) = 1 / 2 := by
    have t : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin 2)) (outer e : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        ∑ i, ⟪EuclideanSpace.basisFun (Fin 2) ℝ i, outer e (EuclideanSpace.basisFun (Fin 2) ℝ i)⟫ := LinearMap.trace_eq_sum_inner _ _
    rw [averageNoise, t, Fin.sum_univ_two, finrank_euclideanSpace_fin]
    simp [outer_apply, he, EuclideanSpace.inner_single_left]
  have ne : outer e ≠ 0 := fun z => by
    have : outer e e = 0 := by rw [z]; rfl
    rw [outer_apply, real_inner_self_eq_norm_sq, e1] at this
    have : e = 0 := by simpa using this
    rw [this, norm_zero] at e1; norm_num at e1
  have mean : ∀ x, ∫ s, firstOnly x s ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) = -x := fun x => by
    rw [form, integral_add (integrable_const _) (m1.integrable one_le_two), integral_smul_const, (NoiseLimit.gm e).2.1]
    simp
  have meas : Measurable fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => firstOnly q.1 q.2 := by
    simp only [form]; fun_prop
  obtain ⟨-, -, lim⟩ := one_friction (h := 1 / 2) (Γ := 1 / 4) (σsq := 1 / 2) (θ := 1 / 2)
    (start := Measure.dirac (0 : State (EuclideanSpace ℝ (Fin 2)))) meas m2 mean cov ne (by norm_num) tr.symm (by norm_num) (by norm_num)
    (by norm_num) (memLp_dirac (by simp))
  constructor
  · have := lim.variance e
    simp only [at0] at this
    convert this using 2
    change _ = (((1 - 1 / 2 : ℝ) • (1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) + ((1 / 2 : ℝ) / (1 / 2)) • outer e) e) 0
    change _ = ((1 - 1 / 2 : ℝ) • e + ((1 / 2 : ℝ) / (1 / 2)) • outer e e) 0
    rw [outer_apply, real_inner_self_eq_norm_sq, e1, he]
    simp; norm_num
  · have := lim.variance (EuclideanSpace.single 1 1)
    have at1 : ∀ s : EuclideanSpace ℝ (Fin 2), ⟪(EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)), s⟫ = s 1 := fun s => by
      simp [EuclideanSpace.inner_single_left]
    simp only [at1] at this
    convert this using 2
    change _ = ((1 - 1 / 2 : ℝ) • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2)) + ((1 / 2 : ℝ) / (1 / 2)) •
      outer e (EuclideanSpace.single 1 1)) 1
    rw [outer_apply, he]
    simp; norm_num

end RTS.Paper.Thermostat
