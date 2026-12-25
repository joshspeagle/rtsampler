import RTS.Paper.Thermostat.Lemmas
import RTS.Basics.LinearChains.LinearChainLaw

/-!
# Scalar friction yields anisotropic variances (`prop:one-friction`, Proposition 1)

The paper (writing `γ` for the scalar SGHMC friction, called `Γ` in older notes):

> **Proposition 1 (Scalar friction yields anisotropic variances).** Let `π = N(0, I_D)`, and suppose the batch-mean error `ζ̄` has a constant,
> nonzero covariance matrix `Σ ∈ ℝ^{D × D}` independent of `x`. Run SGHMC with the exact average noise variance `σ̄² = tr(Σ)/D`, scalar friction
> `γ ≥ h σ̄² / 2`, and step size satisfying `h² + 2γh < 4`. From any initial state with finite second moments, the covariance matrix of the
> midpoints `x + (h/2) v` converges to
>
> `S = (1 - θ) I_D + θ Σ / σ̄²`, `θ = h σ̄² / (2γ) ∈ (0, 1]`.

One step of SGHMC is
`x' = x + h v`, `v' = (1 - γh) v + h ḡ(x') + (2γh - h² σ̄²)^{1/2} ξ`.

**Where to look.** `sghmcStep` is equation (5), and `one_friction` is the proposition. `two_directions` is the example with the
variances `3/2` and `1/2` that follows it in the paper.

**Notation.** `ℝ^D` is a Euclidean space `E`, a matrix is a linear map `E →L[ℝ] E`, and `1` is the identity matrix. `gbar x s` is the
estimate `ḡ(x)` of the score at the position `x`, computed from the random draw `s`, whose distribution is `ρ`. `covMatrix` is the
covariance matrix of a random vector, and `mid h z` is the midpoint `x + (h/2) v` of the state `z = (x, v)`.

**Differences from the paper.**
* The paper calls `ḡ` unbiased in the text before the proposition. In Lean this is the assumption `unbiased`: the mean of `ḡ(x)` is the
  score of `N(0, I_D)`, which is `-x`.
* Lean asks that `ḡ(x)` is a measurable function of the position and of the draw.
-/

open MeasureTheory ProbabilityTheory Finset Real Filter Topology
open scoped RealInnerProductSpace

namespace RTS.Paper.Thermostat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Type*}

/-! ### Definitions -/

/-- **One step of SGHMC**, equation (5), from the state `z = (x, v)`. The random numbers `u = (s, ξ)` are the draw `s` of the batch and
the normal vector `ξ`. -/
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

/-! ### The proof

The steps are those of the proof in Online Appendix 1, read along one vector `a`. With `q = x + (h/2) v` the pair `(a · q, a · v)` follows a
linear recursion in the plane with the matrix `A` and independent noise. The variances of all combinations `α (a · q) + β (a · v)` then
have a fixed point, and it attracts every start because the powers of `A` tend to zero. -/

section Proof

section noise

variable {S U : Type*} [MeasurableSpace S] [MeasurableSpace U] {μ : Measure S} [IsProbabilityMeasure μ] {ρ : Measure U}
  [IsProbabilityMeasure ρ]

/-- Noise with mean zero and the variance `c`, given the state, adds `c` to the variance. -/
theorem variance_add_noise {f : S → ℝ} {e : S → U → ℝ} {c : ℝ} (hf : MemLp f 2 μ) (me : Measurable fun q : S × U => e q.1 q.2)
    (e2 : ∀ z, MemLp (e z) 2 ρ) (e0 : ∀ z, ∫ u, e z u ∂ρ = 0) (ec : ∀ z, ∫ u, e z u ^ 2 ∂ρ = c) :
    MemLp (fun q : S × U => f q.1 + e q.1 q.2) 2 (μ.prod ρ) ∧
      Var[fun q : S × U => f q.1 + e q.1 q.2; μ.prod ρ] = Var[f; μ] + c := by
  have he : MemLp (fun q : S × U => e q.1 q.2) 2 (μ.prod ρ) := by
    refine (memLp_two_iff_integrable_sq me.aestronglyMeasurable).mpr ?_
    refine (integrable_prod_iff (me.pow_const 2).aestronglyMeasurable).mpr ⟨.of_forall fun z => (e2 z).integrable_sq, ?_⟩
    have : (fun z => ∫ u, ‖e z u ^ 2‖ ∂ρ) = fun _ => c := funext fun z => by
      simp only [norm_pow, Real.norm_eq_abs, sq_abs, ec]
    rw [this]; exact integrable_const _
  have hf' : MemLp (fun q : S × U => f q.1) 2 (μ.prod ρ) := hf.comp_fst ρ
  have hs : MemLp (fun q : S × U => f q.1 + e q.1 q.2) 2 (μ.prod ρ) := hf'.add he
  refine ⟨hs, ?_⟩
  have i1 : ∫ q : S × U, f q.1 ∂μ.prod ρ = ∫ z, f z ∂μ := by rw [integral_fun_fst]; simp
  have i2 : ∫ q : S × U, f q.1 ^ 2 ∂μ.prod ρ = ∫ z, f z ^ 2 ∂μ := by rw [integral_fun_fst (f := fun z => f z ^ 2)]; simp
  have i3 : ∫ q : S × U, e q.1 q.2 ∂μ.prod ρ = 0 := by rw [integral_prod _ (he.integrable one_le_two)]; simp [e0]
  have i4 : ∫ q : S × U, e q.1 q.2 ^ 2 ∂μ.prod ρ = c := by rw [integral_prod _ he.integrable_sq]; simp [ec]
  have j5 : Integrable (fun q : S × U => f q.1 * e q.1 q.2) (μ.prod ρ) := hf'.integrable_mul he
  have i5 : ∫ q : S × U, f q.1 * e q.1 q.2 ∂μ.prod ρ = 0 := by rw [integral_prod _ j5]; simp [integral_const_mul, e0]
  have a : ∫ q : S × U, (f q.1 + e q.1 q.2) ∂μ.prod ρ = ∫ z, f z ∂μ := by
    rw [integral_add (hf'.integrable one_le_two) (he.integrable one_le_two), i1, i3, add_zero]
  have b : ∫ q : S × U, (f q.1 + e q.1 q.2) ^ 2 ∂μ.prod ρ = ∫ z, f z ^ 2 ∂μ + c := by
    have : (fun q : S × U => (f q.1 + e q.1 q.2) ^ 2) = fun q => f q.1 ^ 2 + 2 * (f q.1 * e q.1 q.2) + e q.1 q.2 ^ 2 := by
      ext q; ring
    have j6 : Integrable (fun q : S × U => f q.1 ^ 2 + 2 * (f q.1 * e q.1 q.2)) (μ.prod ρ) := hf'.integrable_sq.add (j5.const_mul 2)
    rw [this, integral_add j6 he.integrable_sq, integral_add hf'.integrable_sq (j5.const_mul 2), integral_const_mul, i2, i4, i5]; ring
  rw [variance_eq_sub hs, variance_eq_sub hf]
  simp only [Pi.pow_apply] at *
  rw [a, b]; ring

end noise

/-- The combination `α (a · q) + β (a · v)` of the midpoint `q` and the velocity `v`. -/
noncomputable def comb (h : ℝ) (a : E) (α β : ℝ) (z : State E) : ℝ := α * ⟪a, mid h z⟫ + β * ⟪a, z.2⟫

/-- The transpose of the matrix `A` of the recursion. -/
noncomputable def recursion (h Γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1 - h ^ 2 / 2, -h; h / 2 * (2 - (Γ * h + h ^ 2 / 2)), 1 - (Γ * h + h ^ 2 / 2)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace Ω] in
/-- One step along the vector `a`: a linear map of the pair `(a · q, a · v)` plus noise. -/
theorem comb_step (h Γ σsq : ℝ) (gbar : E → Ω → E) (a : E) (α β : ℝ) (z : State E) (u : Ω × E) :
    comb h a α β (sghmcStep h Γ σsq gbar z u) =
      comb h a ((1 - h ^ 2 / 2) * α + -h * β) (h / 2 * (2 - (Γ * h + h ^ 2 / 2)) * α + (1 - (Γ * h + h ^ 2 / 2)) * β) z +
        (β + α * h / 2) * (h * ⟪a, gbar (z.1 + h • z.2) u.1 + (z.1 + h • z.2)⟫ + √(2 * Γ * h - h ^ 2 * σsq) * ⟪a, u.2⟫) := by
  simp only [comb, mid, sghmcStep, inner_add_right, real_inner_smul_right]; ring

variable {ρ : Measure Ω} [IsProbabilityMeasure ρ] {gbar : E → Ω → E} {noiseCov : E →L[ℝ] E}

theorem std_mean (a : E) : ∫ ξ, ⟪a, ξ⟫ ∂stdGaussian E = 0 := by
  simpa using integral_strongDual_stdGaussian (innerSL ℝ a)

theorem std_var (a : E) : Var[fun ξ : E => ⟪a, ξ⟫; stdGaussian E] = ‖a‖ ^ 2 := by
  have v := variance_dual_stdGaussian (innerSL ℝ a)
  rw [innerSL_apply_norm] at v
  exact v

theorem std_sq (a : E) : MemLp (fun ξ : E => ⟪a, ξ⟫) 2 (stdGaussian E) ∧ ∫ ξ, ⟪a, ξ⟫ ^ 2 ∂stdGaussian E = ‖a‖ ^ 2 := by
  have m : MemLp (fun ξ : E => ⟪a, ξ⟫) 2 (stdGaussian E) := (IsGaussian.memLp_two_id (μ := stdGaussian E)).const_inner a
  refine ⟨m, ?_⟩
  have w := std_var a
  rw [variance_eq_sub m, std_mean] at w
  simpa using w

/-- The noise of one step along the vector `a` has mean zero and the variance `Q = h² a · Σ a + (2Γh - h² σ̄²) |a|²`. -/
theorem step_noise (finite : ∀ x, MemLp (gbar x) 2 ρ) (unbiased : ∀ x, ∫ s, gbar x s ∂ρ = -x)
    (constant : ∀ x, covMatrix ρ (gbar x) = noiseCov) {h Γ σsq : ℝ} (enough : 0 ≤ 2 * Γ * h - h ^ 2 * σsq) (a x : E) (t : ℝ) :
    let e : Ω × E → ℝ := fun u => t * (h * ⟪a, gbar x u.1 + x⟫ + √(2 * Γ * h - h ^ 2 * σsq) * ⟪a, u.2⟫)
    MemLp e 2 (ρ.prod (stdGaussian E)) ∧ ∫ u, e u ∂ρ.prod (stdGaussian E) = 0 ∧
      ∫ u, e u ^ 2 ∂ρ.prod (stdGaussian E) = t ^ 2 * (h ^ 2 * ⟪a, noiseCov a⟫ + (2 * Γ * h - h ^ 2 * σsq) * ‖a‖ ^ 2) := by
  intro e
  obtain ⟨c, hc⟩ : ∃ c, c = √(2 * Γ * h - h ^ 2 * σsq) := ⟨_, rfl⟩
  have c2 : c ^ 2 = 2 * Γ * h - h ^ 2 * σsq := by rw [hc, Real.sq_sqrt enough]
  obtain ⟨f, hf⟩ : ∃ f : Ω → ℝ, f = fun s => t * h * ⟪a, gbar x s⟫ + t * h * ⟪a, x⟫ := ⟨_, rfl⟩
  have m0 := memLp_form (finite x) a
  have mf : MemLp f 2 ρ := by rw [hf]; exact (m0.const_mul _).add (memLp_const _)
  have f0 : ∫ s, f s ∂ρ = 0 := by
    rw [hf, integral_add ((m0.integrable one_le_two).const_mul _) (integrable_const _), integral_const_mul,
      integral_inner ((finite x).integrable one_le_two), unbiased]
    simp [inner_neg_right]
  have fv : Var[f; ρ] = t ^ 2 * h ^ 2 * ⟪a, noiseCov a⟫ := by
    rw [hf, variance_add_const (m0.aestronglyMeasurable.const_mul _), variance_const_mul, ← covMatrix_form (finite x), constant]; ring
  obtain ⟨g2, gv⟩ := std_sq a
  have N := variance_add_noise (μ := ρ) (ρ := stdGaussian E) (e := fun _ ξ => t * c * ⟪a, ξ⟫) (c := t ^ 2 * c ^ 2 * ‖a‖ ^ 2) mf
    (by fun_prop) (fun _ => g2.const_mul _) (fun _ => by rw [integral_const_mul, std_mean, mul_zero])
    (fun _ => by simp only [mul_pow]; rw [integral_const_mul, gv])
  have ee : e = fun q : Ω × E => f q.1 + t * c * ⟪a, q.2⟫ := by
    ext u; simp only [e, hf, ← hc, inner_add_right]; ring
  rw [ee]
  have z : ∫ q : Ω × E, (f q.1 + t * c * ⟪a, q.2⟫) ∂ρ.prod (stdGaussian E) = 0 := by
    rw [integral_add ((mf.comp_fst _).integrable one_le_two) (((g2.const_mul (t * c)).comp_snd _).integrable one_le_two),
      integral_fun_fst, integral_fun_snd (f := fun ξ : E => t * c * ⟪a, ξ⟫), f0, integral_const_mul, std_mean]
    simp
  refine ⟨N.1, z, ?_⟩
  have V := N.2
  rw [variance_eq_sub N.1, z, fv, c2] at V
  simp only [Pi.pow_apply] at V
  linear_combination V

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

/-- The powers of the recursion tend to zero. -/
theorem recursion_stable {h Γ : ℝ} (hh : 0 < h) (hΓ : 0 < Γ) (stable : h ^ 2 + 2 * Γ * h < 4) (i j : Fin 2) :
    Tendsto (fun k => ((recursion h Γ) ^ k) i j) atTop (𝓝 0) := by
  have sp : ∀ z ∈ spectrum ℂ ((recursion h Γ).map ((↑) : ℝ → ℂ)), ‖z‖ < 1 := fun z hz => by
    refine (Reference.sghmc_stable_iff hh hΓ).mpr stable z ?_
    have k := (LinearLaw.spectrum_two (recursion h Γ) z).mp hz
    have t : (recursion h Γ).trace = 2 - Γ * h - h ^ 2 := by rw [recursion, Matrix.trace_fin_two_of]; ring
    have d : (recursion h Γ).det = 1 - Γ * h := by rw [recursion, Matrix.det_fin_two_of]; ring
    rwa [t, d] at k
  have c := StableFlow.pow_entry _ sp i j
  have e : ∀ k : ℕ, (((recursion h Γ).map ((↑) : ℝ → ℂ)) ^ k) i j = (((recursion h Γ) ^ k) i j : ℝ) := fun k => by
    have : ((recursion h Γ).map ((↑) : ℝ → ℂ)) ^ k = ((recursion h Γ) ^ k).map ((↑) : ℝ → ℂ) :=
      (map_pow (Complex.ofRealHom.mapMatrix (m := Fin 2)) (recursion h Γ) k).symm
    rw [this]; rfl
  simp only [e] at c
  exact_mod_cast (Complex.continuous_re.tendsto _).comp c

end Proof

/-! ### The proposition -/

/-- **Proposition 1** (`prop:one-friction`). -/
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
  -- the matrix `Σ` is symmetric and positive semidefinite
  have sC : ∀ x y, ⟪noiseCov x, y⟫ = ⟪x, noiseCov y⟫ := fun x y => by rw [← constant 0]; exact covMatrix_sym (finite 0) x y
  have C0 : ∀ x, 0 ≤ ⟪x, noiseCov x⟫ := fun x => by rw [← constant 0, covMatrix_form (finite 0)]; exact variance_nonneg _ _
  have σ0 : 0 < σsq := by rw [average]; exact averageNoise_pos sC C0 noise
  have Γ0 : 0 < Γ := lt_of_lt_of_le (by positivity) enough
  have rr : 0 < θ ∧ θ ≤ 1 := by
    rw [share]; exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  refine ⟨rr.1, rr.2, ?_⟩
  have en : 0 ≤ 2 * Γ * h - h ^ 2 * σsq := by nlinarith
  obtain ⟨F, hF⟩ : ∃ F, F = sghmcStep h Γ σsq gbar := ⟨_, rfl⟩
  have mF : Measurable fun q : State E × (Ω × E) => F q.1 q.2 := by
    have m1 : Measurable fun q : State E × (Ω × E) => gbar (q.1.1 + h • q.1.2) q.2.1 :=
      measurable.comp (by fun_prop : Measurable fun q : State E × (Ω × E) => (q.1.1 + h • q.1.2, q.2.1))
    rw [hF]; unfold sghmcStep; fun_prop
  obtain ⟨P, hP⟩ : ∃ P, P = sghmcLaw ρ start := ⟨_, rfl⟩
  have pP : IsProbabilityMeasure P := by rw [hP]; infer_instance
  obtain ⟨X, hX⟩ : ∃ X : ℕ → State E × (ℕ → Ω × E) → State E, X = fun k ω => path F ω.1 ω.2 k := ⟨_, rfl⟩
  have mX : ∀ k, Measurable (X k) := fun k => by rw [hX]; exact path_measurable mF k
  have mc : ∀ a α β, Measurable (comb (E := E) h a α β) := fun a α β => by unfold comb mid; fun_prop
  -- the variances of all combinations of `a · q` and `a · v` follow a recursion
  have go : ∀ (a : E) k, (∀ α β, MemLp (fun ω => comb h a α β (X k ω)) 2 P) ∧
      ∀ α β, Var[fun ω => comb h a α β (X (k + 1) ω); P] =
        Var[fun ω => comb h a ((1 - h ^ 2 / 2) * α + -h * β)
          (h / 2 * (2 - (Γ * h + h ^ 2 / 2)) * α + (1 - (Γ * h + h ^ 2 / 2)) * β) (X k ω); P] +
        (β + α * h / 2) ^ 2 * (h ^ 2 * ⟪a, noiseCov a⟫ + (2 * Γ * h - h ^ 2 * σsq) * ‖a‖ ^ 2) := fun a => by
    have one : ∀ k, (∀ α β, MemLp (fun ω => comb h a α β (X k ω)) 2 P) → ∀ α β,
        MemLp (fun ω => comb h a α β (X (k + 1) ω)) 2 P ∧ Var[fun ω => comb h a α β (X (k + 1) ω); P] =
        Var[fun ω => comb h a ((1 - h ^ 2 / 2) * α + -h * β)
          (h / 2 * (2 - (Γ * h + h ^ 2 / 2)) * α + (1 - (Γ * h + h ^ 2 / 2)) * β) (X k ω); P] +
        (β + α * h / 2) ^ 2 * (h ^ 2 * ⟪a, noiseCov a⟫ + (2 * Γ * h - h ^ 2 * σsq) * ‖a‖ ^ 2) := fun k ih α β => by
      have law : P.map (fun ω => (X k ω, ω.2 k)) = (P.map (X k)).prod (ρ.prod (stdGaussian E)) := by
        rw [hP, hX]; exact law_pair mF start k
      have m2 : Measurable fun ω : State E × (ℕ → Ω × E) => (X k ω, ω.2 k) :=
        (mX k).prodMk ((measurable_pi_apply k).comp measurable_snd)
      have pk : IsProbabilityMeasure (P.map (X k)) := (Measure.isProbabilityMeasure_map_iff (mX k).aemeasurable).mpr inferInstance
      obtain ⟨f, hf⟩ : ∃ f, f = comb (E := E) h a ((1 - h ^ 2 / 2) * α + -h * β)
          (h / 2 * (2 - (Γ * h + h ^ 2 / 2)) * α + (1 - (Γ * h + h ^ 2 / 2)) * β) := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e : State E → Ω × E → ℝ, e = fun z u => (β + α * h / 2) *
          (h * ⟪a, gbar (z.1 + h • z.2) u.1 + (z.1 + h • z.2)⟫ + √(2 * Γ * h - h ^ 2 * σsq) * ⟪a, u.2⟫) := ⟨_, rfl⟩
      have me : Measurable fun q : State E × (Ω × E) => e q.1 q.2 := by
        have m1 : Measurable fun q : State E × (Ω × E) => gbar (q.1.1 + h • q.1.2) q.2.1 :=
          measurable.comp (by fun_prop : Measurable fun q : State E × (Ω × E) => (q.1.1 + h • q.1.2, q.2.1))
        rw [he]; fun_prop
      have st : ∀ ω, comb h a α β (X (k + 1) ω) = f (X k ω) + e (X k ω) (ω.2 k) := fun ω => by
        have : X (k + 1) ω = F (X k ω) (ω.2 k) := by rw [hX]; rfl
        rw [this, hF, comb_step, hf, he]
      have ff : MemLp f 2 (P.map (X k)) := by
        rw [hf]; exact (memLp_map_measure_iff (mc _ _ _).aestronglyMeasurable (mX k).aemeasurable).mpr (ih _ _)
      have sn := fun z : State E => step_noise (h := h) (Γ := Γ) (σsq := σsq) finite unbiased constant en a (z.1 + h • z.2) (β + α * h / 2)
      have N := variance_add_noise ff me (fun z => by rw [he]; exact (sn z).1) (fun z => by rw [he]; exact (sn z).2.1)
        (fun z => by rw [he]; exact (sn z).2.2)
      have mg : Measurable fun q : State E × (Ω × E) => f q.1 + e q.1 q.2 := by
        have : Measurable f := by rw [hf]; exact mc _ _ _
        exact (this.comp measurable_fst).add me
      rw [← law] at N
      constructor
      · have := (memLp_map_measure_iff mg.aestronglyMeasurable m2.aemeasurable).mp N.1
        rw [show (fun ω => comb h a α β (X (k + 1) ω)) = fun ω => f (X k ω) + e (X k ω) (ω.2 k) from funext st]
        exact this
      · have v := N.2
        rw [variance_map mg.aemeasurable m2.aemeasurable] at v
        have w : Var[f; P.map (X k)] = Var[fun ω => f (X k ω); P] := by
          rw [variance_map (by rw [hf]; exact (mc _ _ _).aemeasurable) (mX k).aemeasurable]; rfl
        rw [w] at v
        simp only [st, ← hf]
        exact v
    have mem : ∀ k α β, MemLp (fun ω => comb h a α β (X k ω)) 2 P := fun k => by
      induction k with
      | zero =>
        intro α β
        have c : MemLp (fun z : State E => comb h a α β z) 2 start := by
          have := ((α • (innerSL ℝ a).comp (ContinuousLinearMap.fst ℝ E E + (h / 2) • ContinuousLinearMap.snd ℝ E E)) +
            β • (innerSL ℝ a).comp (ContinuousLinearMap.snd ℝ E E)).comp_memLp' start_finite
          exact this
        rw [hP, hX]; exact c.comp_fst _
      | succ k ih => exact fun α β => (one k ih α β).1
    exact fun k => ⟨mem k, fun α β => (one k (mem k) α β).2⟩
  have two : (0 : ℝ) < 2 - (Γ * h + h ^ 2 / 2) := by nlinarith
  -- the covariance of the midpoints
  have mm : ∀ k, MemLp (fun ω => mid h (X k ω)) 2 P := fun k => memLp_of_forms fun a => by
    simpa [comb] using (go a k).1 1 0
  have XX : (fun k ω => mid h (path (sghmcStep h Γ σsq gbar) ω.1 ω.2 k)) = fun k (ω : State E × (ℕ → Ω × E)) => mid h (X k ω) := by
    rw [hX, hF]
  rw [← hP, XX]
  refine covConverges_of_variance mm (fun x y => ?_) fun a => ?_
  · change ⟪(1 - θ) • x + (θ / σsq) • noiseCov x, y⟫ = ⟪x, (1 - θ) • y + (θ / σsq) • noiseCov y⟫
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, sC]
  -- the distance from the fixed point
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = h ^ 2 * ⟪a, noiseCov a⟫ + (2 * Γ * h - h ^ 2 * σsq) * ‖a‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 2 / (2 - (Γ * h + h ^ 2 / 2)) := ⟨_, rfl⟩
  have V2 : (2 - (Γ * h + h ^ 2 / 2)) * V = 2 := by rw [hV, mul_comm]; exact div_mul_cancel₀ _ two.ne'
  obtain ⟨dist, hdist⟩ : ∃ dist : ℕ → ℝ → ℝ → ℝ, dist = fun k α β =>
      Var[fun ω => comb h a α β (X k ω); P] - Q / (2 * Γ * h) * (α ^ 2 + V * β ^ 2) := ⟨_, rfl⟩
  have next : ∀ k α β, dist (k + 1) α β = dist k ((1 - h ^ 2 / 2) * α + -h * β)
      (h / 2 * (2 - (Γ * h + h ^ 2 / 2)) * α + (1 - (Γ * h + h ^ 2 / 2)) * β) := fun k α β => by
    simp only [hdist]
    rw [(go a k).2, ← hQ]
    have g : Q = Q / (2 * Γ * h) * (2 * Γ * h) := by field_simp
    have id1 : (α ^ 2 + V * β ^ 2) = ((1 - h ^ 2 / 2) * α + -h * β) ^ 2 +
        V * (h / 2 * (2 - (Γ * h + h ^ 2 / 2)) * α + (1 - (Γ * h + h ^ 2 / 2)) * β) ^ 2 + (β + α * h / 2) ^ 2 * (2 * Γ * h) := by
      linear_combination (-(h ^ 2 / 4 * (2 - (Γ * h + h ^ 2 / 2)) * α ^ 2) - h * (1 - (Γ * h + h ^ 2 / 2)) * α * β +
        (Γ * h + h ^ 2 / 2) * β ^ 2) * V2
    rw [id1]
    linear_combination (β + α * h / 2) ^ 2 * g
  have pw : ∀ k (w : Fin 2 → ℝ), dist k (w 0) (w 1) = dist 0 (((recursion h Γ) ^ k).mulVec w 0) (((recursion h Γ) ^ k).mulVec w 1) :=
    fun k => by
      induction k with
      | zero => intro w; simp
      | succ k ih =>
        intro w
        have e0 : (recursion h Γ).mulVec w 0 = (1 - h ^ 2 / 2) * w 0 + -h * w 1 := by simp [recursion, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        have e1 : (recursion h Γ).mulVec w 1 = h / 2 * (2 - (Γ * h + h ^ 2 / 2)) * w 0 + (1 - (Γ * h + h ^ 2 / 2)) * w 1 := by
          simp [recursion, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rw [next, ← e0, ← e1, ih, Matrix.mulVec_mulVec, ← pow_succ]
  -- the distance at the start is a quadratic form, so it is small at small arguments
  have cont : Tendsto (fun w : ℝ × ℝ => dist 0 w.1 w.2) (𝓝 (0, 0)) (𝓝 0) := by
    have m1 : MemLp (fun ω => ⟪a, mid h (X 0 ω)⟫) 2 P := by simpa [comb] using (go a 0).1 1 0
    have m2 : MemLp (fun ω => ⟪a, (X 0 ω).2⟫) 2 P := by simpa [comb] using (go a 0).1 0 1
    have form : ∀ α β, dist 0 α β = α ^ 2 * Var[fun ω => ⟪a, mid h (X 0 ω)⟫; P] +
        2 * (α * (β * cov[fun ω => ⟪a, mid h (X 0 ω)⟫, fun ω => ⟪a, (X 0 ω).2⟫; P])) + β ^ 2 * Var[fun ω => ⟪a, (X 0 ω).2⟫; P] -
        Q / (2 * Γ * h) * (α ^ 2 + V * β ^ 2) := fun α β => by
      simp only [hdist, comb]
      rw [variance_fun_add (m1.const_mul α) (m2.const_mul β), variance_const_mul, variance_const_mul, covariance_const_mul_left,
        covariance_const_mul_right]
    have c : Continuous fun w : ℝ × ℝ => dist 0 w.1 w.2 := by simp only [form]; fun_prop
    have z : dist 0 0 0 = 0 := by rw [form]; ring
    simpa [z] using c.tendsto (0, 0)
  have lim : Tendsto (fun k => dist k 1 0) atTop (𝓝 0) := by
    have e : ∀ k, dist k 1 0 = dist 0 (((recursion h Γ) ^ k) 0 0) (((recursion h Γ) ^ k) 1 0) := fun k => by
      have := pw k ![1, 0]
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    simp only [e]
    have t0 := recursion_stable hh Γ0 stable 0 0
    have t1 := recursion_stable hh Γ0 stable 1 0
    exact cont.comp (t0.prodMk_nhds t1)
  have val : ⟪a, ((1 - θ) • (1 : E →L[ℝ] E) + (θ / σsq) • noiseCov) a⟫ = Q / (2 * Γ * h) * (1 ^ 2 + V * 0 ^ 2) := by
    change ⟪a, (1 - θ) • a + (θ / σsq) • noiseCov a⟫ = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hQ, share]
    field_simp; ring
  rw [val]
  have fin := lim.add_const (Q / (2 * Γ * h) * (1 ^ 2 + V * 0 ^ 2))
  rw [zero_add] at fin
  refine fin.congr fun k => ?_
  simp [hdist, comb]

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
    (ContinuousLinearMap.toSpanSingleton ℝ e).comp_memLp' (std_sq e).1
  have m2 : ∀ x, MemLp (firstOnly x) 2 (stdGaussian (EuclideanSpace ℝ (Fin 2))) := fun x => by
    rw [form]; exact (memLp_const (-x)).add m1
  -- the covariance matrix of the noise is `diag(1, 0)`
  have cov : ∀ x, covMatrix (stdGaussian (EuclideanSpace ℝ (Fin 2))) (firstOnly x) = outer e := fun x => by
    refine ext_of_form (covMatrix_sym (m2 x)) (fun a b => ?_) fun a => ?_
    · rw [outer_apply, outer_apply, real_inner_smul_left, real_inner_smul_right, real_inner_comm a e]; ring
    · rw [real_inner_comm, covMatrix_form (m2 x), form, outer_apply, real_inner_smul_left]
      have : (fun s : EuclideanSpace ℝ (Fin 2) => ⟪a, -x + ⟪e, s⟫ • e⟫) = fun s => ⟪a, e⟫ * ⟪e, s⟫ + ⟪a, -x⟫ := by
        ext s; rw [inner_add_right, real_inner_smul_right]; ring
      rw [this, variance_add_const ((std_sq e).1.aestronglyMeasurable.const_mul _), variance_const_mul, std_var, e1, real_inner_comm a e]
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
    rw [form, integral_add (integrable_const _) (m1.integrable one_le_two), integral_smul_const, std_mean]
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
