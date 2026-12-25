import RTS.Collapse.LimitProcess.GeneratorCovarianceForm

/-!
# The directional thermostat in the small-step limit (paper: `prop:directional`)

The kick vector gets the extra term `-(D-1)/2 Σ_w u`, where `Σ_w = c² τ² h C(y)` is the covariance of its noise
part. The generator of the limit is `u·∇_x + c P_u s·∇_u + γ' ∑ C_ij (V_i V_j - (D-1) u_i V_j)`, and
`e^{-β L} dx ⊗ Unif` with `β = c (D - 1)` is annihilated by it for every `C(x)`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.AnisoDirectional

open Sampler AnisoKick AnisoGenerator AnisoStationary AnisoInvariance AnisoForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The covariance of the noise part of the kick vector is `Σ_w = c² τ² h C`. -/
theorem noise_cov [MeasurableSpace E] [BorelSpace E] (K : E →L[ℝ] E) (c τ : ℝ) {h : ℝ} (h0 : 0 ≤ h) (a b : E) :
    ∫ ζ, ⟪a, (c * τ * √h) • K ζ⟫ * ⟪b, (c * τ * √h) • K ζ⟫ ∂stdGaussian E = (c * τ) ^ 2 * h * ⟪a, cov K b⟫ := by
  let B : E →L[ℝ] E →L[ℝ] ℝ := ((innerSL ℝ a).comp K).smulRight ((innerSL ℝ b).comp K)
  obtain ⟨-, g⟩ := ChainGenerator.gauss_second B
  have hB : ∀ ζ, B ζ ζ = ⟪a, K ζ⟫ * ⟪b, K ζ⟫ := fun ζ => rfl
  simp only [hB] at g
  have e : ∀ ζ, ⟪a, (c * τ * √h) • K ζ⟫ * ⟪b, (c * τ * √h) • K ζ⟫ = (c * τ) ^ 2 * h * (⟪a, K ζ⟫ * ⟪b, K ζ⟫) :=
    fun ζ => by
      rw [real_inner_smul_right, real_inner_smul_right]
      linear_combination ((c * τ) ^ 2 * (⟪a, K ζ⟫ * ⟪b, K ζ⟫)) * Real.sq_sqrt h0
  simp only [e]
  rw [integral_const_mul, g]
  congr 1
  have h1 : ⟪a, cov K b⟫ = ⟪ContinuousLinearMap.adjoint K a, ContinuousLinearMap.adjoint K b⟫ := by
    rw [ContinuousLinearMap.adjoint_inner_left]; rfl
  rw [h1, ← (stdOrthonormalBasis ℝ E).sum_inner_mul_inner]
  refine sum_congr rfl fun j _ => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, real_inner_comm b]

/-- One step of the directional thermostat: the exact kick along
`c h s(y) + c τ √h K(y) ζ - (D-1)/2 Σ_w(y) u`, with `Σ_w = c² τ² h K Kᵀ`. -/
noncomputable def dstep (s : E → E) (K : E → E →L[ℝ] E) (c τ h : ℝ) (z : Phase E) (ζ : E) : Phase E :=
  let y := z.1 + (h / 2) • (z.2 : E)
  let w := kv (s y) (K y) c τ h ζ -
    (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2) • ((c * τ) ^ 2 * h) • cov (K y) (z.2 : E)
  (y + (h / 2) • (KK w z.2 : E), KK w z.2)

/-- The score with the friction of the directional thermostat. -/
noncomputable def dscore (s : E → E) (K : E → E →L[ℝ] E) (c τ : ℝ) (z : E × E) : E :=
  s z.1 - (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2 * (c * τ ^ 2)) • cov (K z.1) z.2

theorem dstep_eq (s : E → E) (K : E → E →L[ℝ] E) (c τ h : ℝ) (z : Phase E) (ζ : E) :
    dstep s K c τ h z ζ = stepG KK (dscore s K c τ) (fun p => K p.1) c τ h z ζ := by
  have e : ∀ y, kv (s y) (K y) c τ h ζ -
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) / 2) • ((c * τ) ^ 2 * h) • cov (K y) (z.2 : E) =
      kv (dscore s K c τ (y, (z.2 : E))) (K y) c τ h ζ := fun y => by
    simp only [kv, dscore]; module
  simp only [dstep, stepG, stepF, e]

theorem continuous_cov {K : E → E →L[ℝ] E} (hK : Continuous K) : Continuous fun z : E × E => cov (K z.1) z.2 := by
  have k : ∀ j, Continuous fun z : E × E => K z.1 (stdOrthonormalBasis ℝ E j) := fun j =>
    (hK.comp continuous_fst).clm_apply continuous_const
  have e : (fun z : E × E => cov (K z.1) z.2) = fun z => ∑ j, ⟪z.2, K z.1 (stdOrthonormalBasis ℝ E j)⟫ •
      K z.1 (stdOrthonormalBasis ℝ E j) := by
    funext z
    change K z.1 (ContinuousLinearMap.adjoint (K z.1) z.2) = _
    conv_lhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' (ContinuousLinearMap.adjoint (K z.1) z.2)]
    rw [_root_.map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  rw [e]
  exact continuous_finsetSum _ fun j _ => by
    have := k j
    fun_prop

theorem continuous_dscore {s : E → E} {K : E → E →L[ℝ] E} (hs : Continuous s) (hK : Continuous K) (c τ : ℝ) :
    Continuous (dscore s K c τ) :=
  (hs.comp continuous_fst).sub ((continuous_cov hK).const_smul _)

/-- The noise part of the limit generator in the paper's form, `γ ∑ C_ij (V_i V_j g - (D-1) u_i V_j g)`. -/
noncomputable def noiseDir (γ : ℝ) (C : E →L[ℝ] E) (g : E → ℝ) (u : E) : ℝ :=
  γ * ∑ i, ∑ j, ⟪stdOrthonormalBasis ℝ E i, C (stdOrthonormalBasis ℝ E j)⟫ *
    (tang (stdOrthonormalBasis ℝ E i) (tang (stdOrthonormalBasis ℝ E j) g) u -
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ⟪u, stdOrthonormalBasis ℝ E i⟫ * tang (stdOrthonormalBasis ℝ E j) g u)

section linear
omit [FiniteDimensional ℝ E]

theorem tang_smul (r : ℝ) (a : E) (g : E → ℝ) (u : E) : tang (r • a) g u = r * tang a g u := by
  have : r • a - ⟪u, r • a⟫ • u = r • (a - ⟪u, a⟫ • u) := by rw [real_inner_smul_right]; module
  rw [tang, this, map_smul, smul_eq_mul]; rfl

theorem tang_sum {ι : Type*} (t : Finset ι) (a : ι → E) (g : E → ℝ) (u : E) :
    tang (∑ i ∈ t, a i) g u = ∑ i ∈ t, tang (a i) g u := by
  have : ∑ i ∈ t, a i - ⟪u, ∑ i ∈ t, a i⟫ • u = ∑ i ∈ t, (a i - ⟪u, a i⟫ • u) := by
    rw [sum_sub_distrib, inner_sum, sum_smul]
  rw [tang, this, _root_.map_sum]; rfl

theorem tang_fun_sum {ι : Type*} (t : Finset ι) (r : ι → ℝ) (a : E) {F : ι → E → ℝ} (hF : ∀ i, ContDiff ℝ 1 (F i))
    (u : E) : tang a (fun v => ∑ i ∈ t, r i * F i v) u = ∑ i ∈ t, r i * tang a (F i) u := by
  have h : HasFDerivAt (fun v => ∑ i ∈ t, r i * F i v) (∑ i ∈ t, r i • fderiv ℝ (F i) u) u :=
    HasFDerivAt.fun_sum fun i _ => (((hF i).differentiable one_ne_zero) u).hasFDerivAt.const_mul (r i)
  rw [tang, h.fderiv, _root_.sum_apply]; rfl

end linear

/-- The corrected noise operator in terms of `C = K Kᵀ`. -/
theorem dirGen_cov (K : E →L[ℝ] E) {g : E → ℝ} (hg : ContDiff ℝ 2 g) (γ : ℝ) (u : E) :
    2 * γ * dirGen (fun j => K (stdOrthonormalBasis ℝ E j)) g u = noiseDir γ (cov K) g u := by
  let b := stdOrthonormalBasis ℝ E
  have hC : ∀ i j, ⟪b i, cov K (b j)⟫ = ∑ l, ⟪b i, K (b l)⟫ * ⟪b j, K (b l)⟫ := fun i j => by
    have h1 : ⟪b i, cov K (b j)⟫ = ⟪ContinuousLinearMap.adjoint K (b i), ContinuousLinearMap.adjoint K (b j)⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [h1, ← b.sum_inner_mul_inner]
    refine sum_congr rfl fun l _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, real_inner_comm (b j)]
  have t1 : ∀ a, ContDiff ℝ 1 (tang a g) := fun a => contDiff_tang (n := 1) a (by rw [one_add_one_eq_two]; exact hg)
  have e1 : ∀ l v, tang (K (b l)) g v = ∑ j, ⟪b j, K (b l)⟫ * tang (b j) g v := fun l v => by
    conv_lhs => rw [← b.sum_repr' (K (b l))]
    rw [tang_sum]
    exact sum_congr rfl fun j _ => tang_smul _ _ _ _
  have e2 : ∀ l, tang (K (b l)) (tang (K (b l)) g) u =
      ∑ i, ∑ j, ⟪b i, K (b l)⟫ * ⟪b j, K (b l)⟫ * tang (b i) (tang (b j) g) u := fun l => by
    have h1 : tang (K (b l)) g = fun v => ∑ j, ⟪b j, K (b l)⟫ * tang (b j) g v := funext (e1 l)
    have h2 : tang (K (b l)) (tang (K (b l)) g) u = ∑ i, ⟪b i, K (b l)⟫ * tang (b i) (tang (K (b l)) g) u := by
      conv_lhs => arg 1; rw [← b.sum_repr' (K (b l))]
      rw [tang_sum]
      exact sum_congr rfl fun j _ => tang_smul _ _ _ _
    rw [h2]
    refine sum_congr rfl fun i _ => ?_
    rw [h1, tang_fun_sum _ _ _ (fun j => t1 (b j)), mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have e3 : ∀ l, ⟪u, K (b l)⟫ = ∑ i, ⟪b i, K (b l)⟫ * ⟪u, b i⟫ := fun l => by
    conv_lhs => rw [← b.sum_repr' (K (b l))]
    rw [inner_sum]
    exact sum_congr rfl fun i _ => real_inner_smul_right _ _ _
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have e4 : ∀ l, tang (K (b l)) (tang (K (b l)) g) u / 2 - n / 2 * ⟪u, K (b l)⟫ * tang (K (b l)) g u =
      1 / 2 * ∑ i, ∑ j, ⟪b i, K (b l)⟫ * ⟪b j, K (b l)⟫ *
        (tang (b i) (tang (b j) g) u - n * ⟪u, b i⟫ * tang (b j) g u) := fun l => by
    have h1 : ⟪u, K (b l)⟫ * tang (K (b l)) g u =
        ∑ i, ∑ j, ⟪b i, K (b l)⟫ * ⟪b j, K (b l)⟫ * (⟪u, b i⟫ * tang (b j) g u) := by
      rw [e3, e1, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have h2 : tang (K (b l)) (tang (K (b l)) g) u / 2 - n / 2 * ⟪u, K (b l)⟫ * tang (K (b l)) g u =
        1 / 2 * (tang (K (b l)) (tang (K (b l)) g) u - n * (⟪u, K (b l)⟫ * tang (K (b l)) g u)) := by ring
    rw [h2, e2, h1, mul_sum, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  have e5 : dirGen (fun j => K (b j)) g u = ∑ l, 1 / 2 * ∑ i, ∑ j, ⟪b i, K (b l)⟫ * ⟪b j, K (b l)⟫ *
        (tang (b i) (tang (b j) g) u - n * ⟪u, b i⟫ * tang (b j) g u) := by
    rw [dirGen, ← hn]; exact sum_congr rfl fun l _ => e4 l
  change 2 * γ * dirGen (fun j => K (b j)) g u = γ * ∑ i, ∑ j, ⟪b i, cov K (b j)⟫ *
    (tang (b i) (tang (b j) g) u - ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * ⟪u, b i⟫ * tang (b j) g u)
  rw [e5, ← hn, ← mul_sum]
  have e6 : ∑ l, ∑ i, ∑ j, ⟪b i, K (b l)⟫ * ⟪b j, K (b l)⟫ *
        (tang (b i) (tang (b j) g) u - n * ⟪u, b i⟫ * tang (b j) g u) =
      ∑ i, ∑ j, ⟪b i, cov K (b j)⟫ * (tang (b i) (tang (b j) g) u - n * ⟪u, b i⟫ * tang (b j) g u) := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [hC, sum_mul]
  rw [e6]; ring

/-- `prop:directional`: the generator of the limit of the directional thermostat is the noise-free generator
plus `𝓛_dir = γ' ∑ C_ij (V_i V_j - (D-1) u_i V_j)`, `γ' = c² τ² / 2`. -/
theorem dir_generator (c τ : ℝ) (s : E → E) (K : E → E →L[ℝ] E) {f : E × E → ℝ} (hf : ContDiff ℝ 2 f)
    (z : Phase E) : genG (1 / 2) c τ (dscore s K c τ) (fun p => K p.1) f (up z) =
      fderiv ℝ f (up z) ((z.2 : E), 0) + c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) +
        noiseDir ((c * τ) ^ 2 / 2) (cov (K z.1)) (fun v => f (z.1, v)) (z.2 : E) := by
  have hu := norm_dir z.2
  have c1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have cg : ContDiff ℝ 2 fun v => f (z.1, v) := hf.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((Module.finrank ℝ E - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
  have h1 : genG (1 / 2) c τ (dscore s K c τ) (fun p => K p.1) f (up z) =
      fderiv ℝ f (up z) ((z.2 : E), 0) + c * fderiv ℝ f (up z) (0, proj (z.2 : E) (dscore s K c τ (up z))) +
        noise (1 / 2) c τ (K z.1) f (up z) := genF_split _ _ _ _ _ _ _
  have h2 : ((0 : E), proj (z.2 : E) (dscore s K c τ (up z))) = (0, proj (z.2 : E) (s z.1)) -
      (n / 2 * (c * τ ^ 2)) • ((0 : E), proj (z.2 : E) (cov (K z.1) z.2)) := by
    refine Prod.ext (by simp) ?_
    simp only [Prod.snd_sub, Prod.smul_snd]
    rw [dscore, ← hn, sub_eq_add_neg, proj_add, ← neg_smul, proj_smul]
    simp only [up]; module
  have h3 : fderiv ℝ f (up z) ((0 : E), proj (z.2 : E) (cov (K z.1) z.2)) =
      ∑ j, ⟪(z.2 : E), K z.1 (stdOrthonormalBasis ℝ E j)⟫ *
        tang (K z.1 (stdOrthonormalBasis ℝ E j)) (fun v => f (z.1, v)) (z.2 : E) := by
    have e1 : fderiv ℝ f (up z) ((0 : E), proj (z.2 : E) (cov (K z.1) z.2)) =
        tang (cov (K z.1) z.2) (fun v => f (z.1, v)) (z.2 : E) := (slice_fderiv c1 z.1 (z.2 : E) _).symm
    have e2 : cov (K z.1) (z.2 : E) = ∑ j, ⟪(z.2 : E), K z.1 (stdOrthonormalBasis ℝ E j)⟫ •
        K z.1 (stdOrthonormalBasis ℝ E j) := by
      change K z.1 (ContinuousLinearMap.adjoint (K z.1) z.2) = _
      conv_lhs => rw [← (stdOrthonormalBasis ℝ E).sum_repr' (ContinuousLinearMap.adjoint (K z.1) z.2)]
      rw [_root_.map_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [map_smul, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
    rw [e1, e2, tang_sum]
    exact sum_congr rfl fun j _ => tang_smul _ _ _ _
  have h4 : noise (1 / 2) c τ (K z.1) f (up z) = (c * τ) ^ 2 / 2 *
      ∑ j, tang (K z.1 (stdOrthonormalBasis ℝ E j)) (tang (K z.1 (stdOrthonormalBasis ℝ E j)) fun v => f (z.1, v))
        (z.2 : E) := by
    rw [noise]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [tang_tang cg _ hu, slice_second hf, slice_fderiv c1, slice_fderiv c1]
    have e1 : ((0 : E), quad (1 / 2) (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j))) =
        (-(‖proj (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j))‖ ^ 2 / 2)) • ((0 : E), (z.2 : E)) -
          (1 / 2 * ⟪(z.2 : E), K z.1 (stdOrthonormalBasis ℝ E j)⟫) •
            ((0 : E), proj (z.2 : E) (K z.1 (stdOrthonormalBasis ℝ E j))) := by
      refine Prod.ext (by simp) (by simp [quad])
    simp only [up]
    rw [e1, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  rw [h1, h2, map_sub, map_smul, smul_eq_mul, h3, h4, ← dirGen_cov (K z.1) cg, dirGen, ← hn, sum_sub_distrib,
    ← sum_div]
  have h5 : ∑ j, n / 2 * ⟪(z.2 : E), K z.1 (stdOrthonormalBasis ℝ E j)⟫ *
      tang (K z.1 (stdOrthonormalBasis ℝ E j)) (fun v => f (z.1, v)) (z.2 : E) =
      n / 2 * ∑ j, ⟪(z.2 : E), K z.1 (stdOrthonormalBasis ℝ E j)⟫ *
        tang (K z.1 (stdOrthonormalBasis ℝ E j)) (fun v => f (z.1, v)) (z.2 : E) := by
    rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  rw [h5]; ring

variable [MeasurableSpace E] [BorelSpace E]

/-- `prop:directional`: `(F_h f - f) / h` tends to that generator uniformly on phase space. -/
theorem dir_limit {s : E → E} {K : E → E →L[ℝ] E} (hs : Continuous s) (hK : Continuous K) (c τ : ℝ)
    {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) :
    TendstoUniformly (fun (h : ℝ) (z : Phase E) => (∫ ζ, f (up (dstep s K c τ h z ζ)) ∂stdGaussian E - f (up z)) / h)
      (fun z => fderiv ℝ f (up z) ((z.2 : E), 0) + c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) +
        noiseDir ((c * τ) ^ 2 / 2) (cov (K z.1)) (fun v => f (z.1, v)) (z.2 : E)) (𝓝[>] 0) := by
  have h := generator_limitG measurable_KK shear_KK (continuous_dscore hs hK c τ) (hK.comp continuous_fst) c τ hf cf
  simp only [Function.comp_def, dir_generator c τ s K (c2_of_c3 hf).1] at h
  simpa only [avgG, ← dstep_eq] using h

/-- `prop:directional`: weak limits, as the step size tends to zero, of stationary laws of the directional
thermostat are annihilated by the generator of the limit. -/
theorem dir_weak_limit {s : E → E} {K : E → E →L[ℝ] E} (hs : Continuous s) (hK : Continuous K) (c τ : ℝ)
    {ι : Type*} {l : Filter ι} [NeBot l] {h : ι → ℝ} (h0 : ∀ᶠ i in l, 0 < h i) (hl : Tendsto h l (𝓝 0))
    {μ : ι → ProbabilityMeasure (Phase E)} {ν : ProbabilityMeasure (Phase E)}
    (st : ∀ᶠ i in l, Stat (dstep s K c τ (h i)) (μ i : Measure (Phase E))) (lim : Tendsto μ l (𝓝 ν))
    {f : E × E → ℝ} (hf : ContDiff ℝ 3 f) (cf : HasCompactSupport f) :
    ∫ z : Phase E, (fderiv ℝ f (up z) ((z.2 : E), 0) + c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) +
      noiseDir ((c * τ) ^ 2 / 2) (cov (K z.1)) (fun v => f (z.1, v)) (z.2 : E)) ∂(ν : Measure (Phase E)) = 0 := by
  have e : ∀ h, dstep s K c τ h = stepG KK (dscore s K c τ) (fun p => K p.1) c τ h := fun h => by
    funext z ζ; exact dstep_eq s K c τ h z ζ
  simp only [e] at st
  have := weak_limitG measurable_KK shear_KK (continuous_dscore hs hK c τ) (hK.comp continuous_fst) c τ h0 hl st lim
    hf cf
  simpa only [dir_generator c τ s K (c2_of_c3 hf).1, Function.comp_def] using this

variable [Nontrivial E]

/-- `prop:directional`(i): the Dirichlet form of the noise operator under the uniform law. -/
theorem noiseDir_dirichlet (γ : ℝ) (K : E →L[ℝ] E) {φ ψ : E → ℝ} (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) :
    ∫ u : Dir E, φ u * noiseDir γ (cov K) ψ u ∂unif E =
      -γ * ∑ i, ∑ j, ⟪stdOrthonormalBasis ℝ E i, cov K (stdOrthonormalBasis ℝ E j)⟫ *
        ∫ u : Dir E, tang (stdOrthonormalBasis ℝ E i) φ u * tang (stdOrthonormalBasis ℝ E j) ψ u ∂unif E := by
  let b := stdOrthonormalBasis ℝ E
  have cφ : ∀ a, Continuous (tang a φ) := fun a =>
    (contDiff_tang (n := 0) a (by simpa using hφ.of_le one_le_two)).continuous
  have cψ : ∀ a, Continuous (tang a ψ) := fun a =>
    (contDiff_tang (n := 0) a (by simpa using hψ.of_le one_le_two)).continuous
  have h := dirGen_dirichlet (volume : Measure E) (fun j => K (b j)) (hφ.of_le one_le_two) hψ
  have h1 : ∫ u : Dir E, φ u * noiseDir γ (cov K) ψ u ∂unif E =
      -γ * ∑ l, ∫ u : Dir E, tang (K (b l)) φ u * tang (K (b l)) ψ u ∂unif E := by
    simp only [← dirGen_cov K hψ γ]
    have e : ∀ u : Dir E, φ u * (2 * γ * dirGen (fun j => K (b j)) ψ u) =
        2 * γ * (φ u * dirGen (fun j => K (b j)) ψ u) := fun u => by ring
    simp only [b] at e h ⊢
    simp only [e]
    rw [integral_const_mul]
    simp only [unif, integral_smul_measure]
    rw [h, ← smul_sum]
    simp only [smul_eq_mul]; ring
  have e1 : ∀ l (g : E → ℝ) v, tang (K (b l)) g v = ∑ j, ⟪b j, K (b l)⟫ * tang (b j) g v := fun l g v => by
    conv_lhs => rw [← b.sum_repr' (K (b l))]
    rw [tang_sum]
    exact sum_congr rfl fun j _ => tang_smul _ _ _ _
  have hC : ∀ i j, ⟪b i, cov K (b j)⟫ = ∑ l, ⟪b i, K (b l)⟫ * ⟪b j, K (b l)⟫ := fun i j => by
    have h1 : ⟪b i, cov K (b j)⟫ = ⟪ContinuousLinearMap.adjoint K (b i), ContinuousLinearMap.adjoint K (b j)⟫ := by
      rw [ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [h1, ← b.sum_inner_mul_inner]
    refine sum_congr rfl fun l _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right, real_inner_comm (b j)]
  have i1 : ∀ i j, Integrable (fun u : Dir E => tang (b i) φ u * tang (b j) ψ u) (unif E) := fun i j =>
    int_unif ((cφ _).mul (cψ _))
  have e2 : ∀ l, ∫ u : Dir E, tang (K (b l)) φ u * tang (K (b l)) ψ u ∂unif E =
      ∑ i, ∑ j, ⟪b i, K (b l)⟫ * ⟪b j, K (b l)⟫ * ∫ u : Dir E, tang (b i) φ u * tang (b j) ψ u ∂unif E := fun l => by
    have e : ∀ u : Dir E, tang (K (b l)) φ u * tang (K (b l)) ψ u =
        ∑ i, ∑ j, ⟪b i, K (b l)⟫ * ⟪b j, K (b l)⟫ * (tang (b i) φ u * tang (b j) ψ u) := fun u => by
      rw [e1, e1, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (i1 i j).const_mul _]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (i1 i j).const_mul _]
    exact sum_congr rfl fun j _ => integral_const_mul _ _
  rw [h1]
  simp only [e2]
  congr 1
  change _ = ∑ i, ∑ j, ⟪b i, cov K (b j)⟫ * ∫ u : Dir E, tang (b i) φ u * tang (b j) ψ u ∂unif E
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [hC, sum_mul]

/-- `prop:directional`(ii): the generator of the limit annihilates `e^{-β L} dx ⊗ Unif` for every noise
covariance `C(x)`, whatever its rank and its dependence on `x`. -/
theorem dir_invariant (c τ : ℝ) {L : E → ℝ} (hL : ContDiff ℝ 1 L) {s : E → E}
    (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) {K : E → E →L[ℝ] E} (hK : Continuous K) {β : ℝ}
    (hβ : β = c * ((Module.finrank ℝ E - 1 : ℕ) : ℝ)) {f : E × E → ℝ} (hf : ContDiff ℝ 2 f)
    (cf : HasCompactSupport f) :
    ∫ z : Phase E, (fderiv ℝ f (up z) ((z.2 : E), 0) + c * fderiv ℝ f (up z) (0, proj (z.2 : E) (s z.1)) +
      noiseDir ((c * τ) ^ 2 / 2) (cov (K z.1)) (fun v => f (z.1, v)) (z.2 : E)) ∂rho (fun x => β * L x) = 0 := by
  have hs := continuous_score hL gr
  have cL := hL.continuous
  have mL : Measurable fun x => β * L x := (continuous_const.mul cL).measurable
  have c1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have cw : Continuous fun z : Phase E => exp (-(β * L z.1)) := by fun_prop
  have cg := (continuous_genG (1 / 2) c τ (continuous_dscore hs hK c τ) (hK.comp continuous_fst) hf).comp continuous_up
  obtain ⟨t1, t2⟩ := integral_transport c hL gr c1 cf hβ
  have i1 : Integrable (fun z : Phase E => exp (-(β * L z.1)) *
      genG (1 / 2) c τ (dscore s K c τ) (fun p => K p.1) f (up z)) ((volume : Measure E).prod (unif E)) :=
    integrable_cpt (cw.mul cg) cf fun z hz => by
      have := genG_zero (1 / 2) c τ (dscore s K c τ) (fun p => K p.1) hz
      simp only [Function.comp_def, this, mul_zero]
  have i3 : Integrable (fun z : Phase E => exp (-(β * L z.1)) *
      noiseDir ((c * τ) ^ 2 / 2) (cov (K z.1)) (fun v => f (z.1, v)) (z.2 : E))
      ((volume : Measure E).prod (unif E)) := by
    refine (i1.sub t1).congr (.of_forall fun z => ?_)
    simp only [Pi.sub_apply, dir_generator c τ s K hf]; ring
  rw [integral_rho mL]
  simp only [mul_add (exp _)]
  simp only [mul_add] at t1 t2
  rw [integral_add t1 i3, t2, zero_add, integral_prod _ i3]
  refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
  dsimp only [Pi.zero_apply]
  have cg : ContDiff ℝ 2 fun v => f (x, v) := hf.comp (contDiff_const.prodMk contDiff_id)
  rw [integral_const_mul]
  have h := noiseDir_dirichlet ((c * τ) ^ 2 / 2) (K x) (φ := fun _ => 1) contDiff_const cg
  have z0 : ∀ (a u : E), tang a (fun _ : E => (1 : ℝ)) u = 0 := fun a u => by simp [tang]
  simp only [one_mul, z0, zero_mul, integral_zero, mul_zero, sum_const_zero] at h
  rw [h, mul_zero]

end RTS.AnisoDirectional
