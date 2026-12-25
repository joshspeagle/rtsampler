import RTS.Accuracy.BiasSize.BochnerPoincare
import RTS.Accuracy.BiasSize.BiasCoefficientAlgorithm

/-!
# The velocity gradient of the solution of the Poisson equation at every friction (paper: `prop:bias-size`)

Let `gen φ = f - c` with `f` a function of the position, `r(x) = E_v φ(x, v)`, `Hess L ≥ η` and let `lam` be a Poincaré constant of the
target `π`. With `C² = (2 + max (γ² - 2 η) 0 / lam) / γ²`:
* `gauss_poinc`: `E_v (φ - r)² ≤ E_v |∇_v φ|²` at every position.
* `dual`: `E [φ (v · Hess ψ v + s · ∇ψ + γ v · ∇ψ)] = 0` for every `ψ(x)` in the class.
* `main`: `E |∇_v φ|² ≤ C² Var_π f`, and `E φ² ≤ (1 + γ² C²) C² Var_π f` if `E φ = 0`.
* `space_grad`: the same on the whole space. `space_poinc`: for `Hess L ≥ m > 0` the constant `lam = m` is allowed.
* `space_low`: for `Hess L ≥ m > 0` one has `C² = max (2 / γ²) (1 / m)`.
There is no condition on the friction and no upper bound for `Hess L`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.HypoGrad

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad GrowExpand
  HypoBoch ExplThird ExplNoise
open ChainBounds (Force)
open ChainGenerator (gauss_second gen)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {Cv γ : ℝ} {s : E → E} {H : E → E →L[ℝ] E}

section slice

omit [FiniteDimensional ℝ E] in
/-- A function in the class at a fixed position, as a function of the velocity. -/
theorem SC_slice (Q : Quad V Cv) {φ : E × E → ℝ} (h : SC V φ) (x : E) : SC (Nz : E × E → ℝ) fun z : E × E => φ (x, z.1) := by
  have C0 := Q.C0
  let L : (E × E) →L[ℝ] E × E := (ContinuousLinearMap.inr ℝ E E).comp (ContinuousLinearMap.fst ℝ E E)
  have eL : (fun z : E × E => φ (x, z.1)) = (fun y => φ ((x, 0) + y)) ∘ L := funext fun z => by simp [L]
  have cφ : ContDiff ℝ ∞ fun y : E × E => φ ((x, 0) + y) := h.1.comp (by fun_prop)
  have nL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun z => by
    change ‖((0 : E), z.1)‖ ≤ 1 * ‖z‖
    rw [norm_up, one_mul]; exact norm_fst_le z
  refine ⟨by rw [eL]; exact cφ.comp L.contDiff, fun k θ θ0 => ?_⟩
  obtain ⟨A, A0, hA⟩ := h.2 k (θ / (Cv + 1)) (by positivity)
  refine ⟨A * exp (θ / (Cv + 1) * (2 * V (x, 0) + Cv)), by positivity, fun z => ?_⟩
  rw [abs_of_nonneg (dn_nonneg _ _ _)]
  have a : dn k (fun z : E × E => φ (x, z.1)) z ≤ dn k φ (x, z.1) := sum_le_sum fun i _ => by
    have e : iteratedFDeriv ℝ i (fun z : E × E => φ (x, z.1)) z =
        (iteratedFDeriv ℝ i (fun y : E × E => φ ((x, 0) + y)) (L z)).compContinuousLinearMap fun _ => L := by
      rw [eL]; exact ContinuousLinearMap.iteratedFDeriv_comp_right L cφ z (by exact_mod_cast le_top)
    have e2 : ((x, (0 : E)) + L z : E × E) = (x, z.1) := by simp [L]
    rw [e, iteratedFDeriv_comp_add_left, e2]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) nL)
  refine a.trans (((le_abs_self _).trans (hA _)).trans ?_)
  rw [mul_assoc, ← exp_add]
  have v := Q.slow (x, 0) (0, z.1)
  rw [norm_up, Prod.mk_add_mk, add_zero, zero_add] at v
  have n : ‖z.1‖ ^ 2 ≤ ‖z‖ ^ 2 := by gcongr; exact norm_fst_le z
  have k1 : θ / (Cv + 1) * V (x, z.1) ≤ θ / (Cv + 1) * (2 * V (x, 0) + Cv * (1 + ‖z.1‖ ^ 2)) := by gcongr
  have k2 : θ / (Cv + 1) * (Cv * ‖z.1‖ ^ 2) ≤ θ * ‖z‖ ^ 2 := by
    have : θ / (Cv + 1) * Cv ≤ θ := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    calc _ = θ / (Cv + 1) * Cv * ‖z.1‖ ^ 2 := by ring
      _ ≤ _ := by gcongr
  gcongr
  change _ ≤ _ + θ * ‖z‖ ^ 2
  linarith [show θ / (Cv + 1) * (2 * V (x, 0) + Cv * (1 + ‖z.1‖ ^ 2)) =
    θ / (Cv + 1) * (2 * V (x, 0) + Cv) + θ / (Cv + 1) * (Cv * ‖z.1‖ ^ 2) by ring]

theorem slice_fd {φ : E × E → ℝ} (h : ContDiff ℝ ∞ φ) (x v : E) : ‖fderiv ℝ (fun v => φ (x, v)) v‖ ^ 2 = ‖gv φ (x, v)‖ ^ 2 := by
  have d : HasFDerivAt (fun v => φ (x, v)) ((fderiv ℝ φ (x, v)).comp (ContinuousLinearMap.inr ℝ E E)) v :=
    ((h.differentiable (by simp)).differentiableAt.hasFDerivAt).comp v (hasFDerivAt_prodMk_right x v)
  rw [← norm_d, gv_norm]
  refine sum_congr rfl fun i _ => ?_
  rw [dir, d.fderiv]; rfl

end slice

section gauss
variable [MeasurableSpace E] [BorelSpace E]

/-- The standard normal law as a tilted measure. -/
theorem gauss_law : (volume : Measure E).tilted (fun x => -(‖x‖ ^ 2 / 2)) = stdGaussian E := by
  have hi : Integrable (fun x : E => exp (-GaussianStart.L0 x)) := by
    simp only [GaussianStart.exp_L0]; exact GaussianStart.integrable_exp.const_mul _
  have one : ∫ x : E, exp (-GaussianStart.L0 x) = 1 := by
    have h : ((volume : Measure E).withDensity fun x : E => ENNReal.ofReal (exp (-GaussianStart.L0 x))) Set.univ = 1 := by
      rw [GaussianStart.withDensity_L0]; exact measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun x => (exp_pos _).le) hi.aestronglyMeasurable, h]; simp
  rw [← MinibatchInstances.tilt_const (volume : Measure E) (fun x => ‖x‖ ^ 2 / 2) (Module.finrank ℝ E / 2 * log (2 * π)),
    ← GaussianStart.withDensity_L0, Measure.tilted]
  congr 1
  funext x
  change ENNReal.ofReal (exp (-GaussianStart.L0 x) / ∫ x : E, exp (-GaussianStart.L0 x)) = _
  rw [one, div_one]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem half_sq (x w : E) : fderiv ℝ (fun x : E => ‖x‖ ^ 2 / 2) x w = -⟪-x, w⟫ := by
  have a : HasFDerivAt (fun x : E => ‖x‖ ^ 2 / 2) ((1 / 2 : ℝ) • (2 • innerSL ℝ x)) x := by
    have := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
    refine this.congr_of_eventuallyEq (.of_forall fun y => ?_)
    change ‖y‖ ^ 2 / 2 = 1 / 2 * ‖y‖ ^ 2; ring
  rw [a.fderiv]; simp

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem half_inw (x : E) : ⟪x, -x⟫ ≤ -1 * ‖x‖ ^ 2 + 0 := by rw [inner_neg_right, real_inner_self_eq_norm_sq]; linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem half_force : ∃ S, Force (fun x : E => -x) S := by
  obtain ⟨S, hS⟩ := LogisticBias.force (CutSharp.BD.const (0 : E)) 1
  exact ⟨S, by simpa using hS⟩

theorem gauss_prd : Prd (Nz : E × E → ℝ) {0} (fun x => -x) (stdGaussian E) := by
  obtain ⟨S, hS⟩ := half_force (E := E)
  have := GrowTheorem.prd_space one_pos (U := fun x : E => ‖x‖ ^ 2 / 2) ((contDiff_norm_sq ℝ).div_const 2) half_sq hS one_pos half_inw
  rwa [gauss_law] at this

/-- **The Gaussian Poincaré inequality** for the velocity at a fixed position. -/
theorem gauss_poinc (Q : Quad V Cv) {φ : E × E → ℝ} (h : SC V φ) (x : E) :
    ∫ v, (φ (x, v) - ∫ w, φ (x, w) ∂stdGaussian E) ^ 2 ∂stdGaussian E ≤ ∫ v, ‖gv φ (x, v)‖ ^ 2 ∂stdGaussian E := by
  obtain ⟨S, hS⟩ := half_force (E := E)
  have sol := solv_space (U := fun x : E => ‖x‖ ^ 2 / 2) ((contDiff_norm_sq ℝ).div_const 2) half_sq hS one_pos half_inw
  rw [gauss_law] at sol
  have t : Test (Nz : E × E → ℝ) {0} fun z : E × E => (fun v => φ (x, v)) z.1 :=
    ⟨SC_slice Q h x, fun g hg z => by rw [Set.mem_singleton_iff.mp hg]; simp⟩
  have k := poinc (H := fun _ => ContinuousLinearMap.id ℝ E) (g := fun v => φ (x, v)) quadN gauss_prd (scs_space hS)
    (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) (fun x => (hasFDerivAt_id x).neg) contDiff_neg sol one_pos
    (fun x w => by simp) t
  simp only [slice_fd h.1, inv_one, one_mul] at k
  exact k

end gauss

section dual
variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The generator is linear. -/
theorem gen_add (Q : Quad V Cv) {φ G : E × E → ℝ} (h : SC V φ) (hG : SC V G) (z : E × E) :
    gen s γ (fun y => φ y + G y) z = gen s γ φ z + gen s γ G z := by
  have V0 := Q.nonneg
  have da : ∀ {u w : E × E → ℝ}, SC V u → SC V w → ∀ c z, dir c (fun y => u y + w y) z = dir c u z + dir c w z :=
    fun {u w} hu hw c z => by
      rw [dir, fderiv_fun_add (hu.1.differentiable (by simp)).differentiableAt (hw.1.differentiable (by simp)).differentiableAt]; rfl
  have l : lap (fun y => φ y + G y) z = lap φ z + lap G z := by
    rw [lap, lap, lap, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : dir (0, stdOrthonormalBasis ℝ E i) (fun y => φ y + G y) =
        fun y => dir (0, stdOrthonormalBasis ℝ E i) φ y + dir (0, stdOrthonormalBasis ℝ E i) G y := funext (da h hG _)
    rw [this, da (SC_dir V0 _ h) (SC_dir V0 _ hG)]
  rw [gen_eq V0 (h.add hG), gen_eq V0 h, gen_eq V0 hG, l]
  have := da h hG (Yg s γ z) z
  simp only [dir] at this
  simp only [along, this]; ring

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The derivative of `v · ∇ψ(x)` in the velocity. -/
theorem dir_G {ψ : E → ℝ} (c : ContDiff ℝ ∞ ψ) (e : E) :
    dir ((0 : E), e) (fun z : E × E => fderiv ℝ ψ z.1 z.2) = fun z => dir e ψ z.1 := funext fun z => by
  rw [dir, (G_fd c z (0, e)).2, map_zero]; simp [dir]

/-- The generator on `v · ∇ψ(x)`. -/
theorem gen_G (Q : Quad V Cv) {ψ : E → ℝ} (t : Test V Γ fun z : E × E => ψ z.1) (z : E × E) :
    gen s γ (fun z : E × E => fderiv ℝ ψ z.1 z.2) z =
      fderiv ℝ (fderiv ℝ ψ) z.1 z.2 z.2 + fderiv ℝ ψ z.1 (s z.1) - γ * fderiv ℝ ψ z.1 z.2 := by
  have c := smooth_of t.1
  have l : lap (fun z : E × E => fderiv ℝ ψ z.1 z.2) z = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [dir_G c, dir, (pos_fd ((contDiff_dir _ c).differentiable (by simp)) z).fderiv]; simp
  rw [gen_eq Q.nonneg (test_G Q t).1, l, along, (G_fd c z (Yg s γ z)).2, Yg, map_sub, map_smul]
  simp only [smul_eq_mul]; ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- A linear function as an inner product. -/
theorem riesz (L : E →L[ℝ] ℝ) : ∃ g : E, ∀ v, ⟪v, g⟫ = L v :=
  ⟨(InnerProductSpace.toDual ℝ E).symm L, fun v => by rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]⟩

theorem lin_mean (L : E →L[ℝ] ℝ) : ∫ v, L v ∂stdGaussian E = 0 := by
  have a : Integrable (fun v : E => v) (stdGaussian E) := (IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable (by norm_num)
  rw [L.integral_comp_comm a, integral_id_stdGaussian, map_zero]

/-- **The duality.** For a solution `φ` with a right side that depends on the position alone, the function
`v · Hess ψ v + s · ∇ψ + γ v · ∇ψ` is orthogonal to `φ`. -/
theorem dual (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    {φ : E × E → ℝ} (h : Test V Γ φ) {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c) {ψ : E → ℝ}
    (t : Test V Γ fun z : E × E => ψ z.1) :
    ∫ z, φ z * (fderiv ℝ (fderiv ℝ ψ) z.1 z.2 z.2 + fderiv ℝ ψ z.1 (s z.1) + γ * fderiv ℝ ψ z.1 z.2)
      ∂pr.prod (stdGaussian E) = 0 := by
  have := P.prob
  have V0 := Q.nonneg
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨G, hG⟩ : ∃ G : E × E → ℝ, G = fun z => fderiv ℝ ψ z.1 z.2 := ⟨_, rfl⟩
  have tG : Test V Γ G := by rw [hG]; exact test_G Q t
  have c1 := smooth_of t.1
  have sφ := (test_gen Q scs ps h γ).1
  have sG := (test_gen Q scs ps tG γ).1
  have dG : ∀ i z, dir (0, b i) G z = dir (b i) ψ z.1 := fun i z => by rw [hG, dir_G c1]
  -- the generator of `φ G` from the generators of three squares
  have tp : Test V Γ fun z => φ z + G z := (TS V0 Γ).add_mem h tG
  have m1 := mean_gen Q P scs (test_sq V0 tp) γ
  have m2 := mean_gen Q P scs (test_sq V0 h) γ
  have m3 := mean_gen Q P scs (test_sq V0 tG) γ
  have i1 := P.int _ (test_gen Q scs ps (test_sq V0 tp) γ).1
  have i2 := P.int _ (test_gen Q scs ps (test_sq V0 h) γ).1
  have i3 := P.int _ (test_gen Q scs ps (test_sq V0 tG) γ).1
  have pt : ∀ z, gen s γ (fun y => (φ y + G y) ^ 2) z - gen s γ (fun y => φ y ^ 2) z - gen s γ (fun y => G y ^ 2) z =
      2 * (φ z * gen s γ G z + G z * gen s γ φ z + 2 * γ * ∑ i, dir (0, b i) φ z * dir (b i) ψ z.1) := fun z => by
    have d : ∀ i, dir (0, b i) (fun y => φ y + G y) z = dir (0, b i) φ z + dir (0, b i) G z := fun i => by
      rw [dir, fderiv_fun_add (h.1.1.differentiable (by simp)).differentiableAt (tG.1.1.differentiable (by simp)).differentiableAt]; rfl
    rw [gen_sq Q tp.1, gen_sq Q h.1, gen_sq Q tG.1, gen_add Q h.1 tG.1]
    have q : ∑ i, dir (0, b i) (fun y => φ y + G y) z ^ 2 = ∑ i, dir (0, b i) φ z ^ 2 + ∑ i, dir (0, b i) G z ^ 2 +
        2 * ∑ i, dir (0, b i) φ z * dir (b i) ψ z.1 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [d, dG]; ring
    rw [q]; ring
  have j1 : Integrable (fun z => φ z * gen s γ G z) (pr.prod (stdGaussian E)) := P.int _ (SC_mul V0 h.1 sG)
  have j2 : Integrable (fun z => G z * gen s γ φ z) (pr.prod (stdGaussian E)) := P.int _ (SC_mul V0 tG.1 sφ)
  have j3 : Integrable (fun z => ∑ i, dir (0, b i) φ z * dir (b i) ψ z.1) (pr.prod (stdGaussian E)) :=
    P.int _ (SC.sum _ V0 fun i _ => SC_mul V0 (SC_dir V0 _ h.1) (test_d V0 t (b i)).1)
  have j4 : Integrable (fun z => φ z * G z) (pr.prod (stdGaussian E)) := P.int _ (SC_mul V0 h.1 tG.1)
  have tot : ∫ z, φ z * gen s γ G z ∂pr.prod (stdGaussian E) + ∫ z, G z * gen s γ φ z ∂pr.prod (stdGaussian E) +
      2 * γ * ∫ z, ∑ i, dir (0, b i) φ z * dir (b i) ψ z.1 ∂pr.prod (stdGaussian E) = 0 := by
    have k := integral_sub (i1.sub i2) i3
    rw [integral_sub' i1 i2, m1, m2, m3] at k
    simp only [Pi.sub_apply, pt] at k
    have k2 : ∫ z, (φ z * gen s γ G z + G z * gen s γ φ z + 2 * γ * ∑ i, dir (0, b i) φ z * dir (b i) ψ z.1)
        ∂pr.prod (stdGaussian E) = ∫ z, φ z * gen s γ G z ∂pr.prod (stdGaussian E) +
        ∫ z, G z * gen s γ φ z ∂pr.prod (stdGaussian E) +
        2 * γ * ∫ z, ∑ i, dir (0, b i) φ z * dir (b i) ψ z.1 ∂pr.prod (stdGaussian E) := by
      refine (integral_add (j1.add j2) (j3.const_mul (2 * γ))).trans ?_
      rw [integral_add' j1 j2, integral_const_mul]
    rw [integral_const_mul, k2] at k
    linarith
  -- the right side is orthogonal to `G`
  have z2 : ∫ z, G z * gen s γ φ z ∂pr.prod (stdGaussian E) = 0 := by
    rw [integral_prod _ j2]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    simp only [e, hG]
    rw [integral_mul_const, lin_mean, zero_mul]; rfl
  -- integration by parts in the velocity
  have z3 : ∫ z, ∑ i, dir (0, b i) φ z * dir (b i) ψ z.1 ∂pr.prod (stdGaussian E) = ∫ z, φ z * G z ∂pr.prod (stdGaussian E) := by
    rw [integral_prod _ j3, integral_prod _ j4]
    refine integral_congr_ae (.of_forall fun x => ?_)
    obtain ⟨g, hg⟩ := riesz (fderiv ℝ ψ x)
    obtain ⟨-, -, k⟩ := vel_ibp Q h.1 x g
    refine Eq.trans (integral_congr_ae (.of_forall fun v => ?_)) (k.symm.trans (integral_congr_ae (.of_forall fun v => ?_)))
    · change ∑ i, dir (0, b i) φ (x, v) * dir (b i) ψ x = dir (0, g) φ (x, v)
      have := congrArg (fun u => fderiv ℝ φ (x, v) (ContinuousLinearMap.inr ℝ E E u)) (b.sum_repr' g)
      simp only [_root_.map_sum, map_smul, smul_eq_mul] at this
      change _ = fderiv ℝ φ (x, v) (ContinuousLinearMap.inr ℝ E E g)
      rw [← this]
      refine sum_congr rfl fun i _ => ?_
      rw [hg, mul_comm]; rfl
    · simp only [hG, hg]; ring
  rw [z2, z3] at tot
  have g1 : ∀ z, gen s γ G z = fderiv ℝ (fderiv ℝ ψ) z.1 z.2 z.2 + fderiv ℝ ψ z.1 (s z.1) - γ * G z := fun z => by
    rw [hG]; exact gen_G Q t z
  have fin : ∀ z, φ z * (fderiv ℝ (fderiv ℝ ψ) z.1 z.2 z.2 + fderiv ℝ ψ z.1 (s z.1) + γ * fderiv ℝ ψ z.1 z.2) =
      φ z * gen s γ G z + 2 * γ * (φ z * G z) := fun z => by rw [g1, hG]; ring
  simp only [fin]
  rw [integral_add j1 (j4.const_mul _), integral_const_mul]
  linarith

end dual

section field
variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

/-- The part of the dual function with mean zero over the velocity: `v · Hess ψ v - Δψ + γ v · ∇ψ`. -/
noncomputable def Th (γ : ℝ) (ψ : E → ℝ) (z : E × E) : ℝ :=
  fderiv ℝ (fderiv ℝ ψ) z.1 z.2 z.2 - OverStep.lap ψ z.1 + γ * fderiv ℝ ψ z.1 z.2

omit [MeasurableSpace E] [BorelSpace E] in
theorem lap_sc (hV : ∀ z, 0 ≤ V z) {ψ : E → ℝ} (t : Test V Γ fun z : E × E => ψ z.1) : SC V fun z : E × E => OverStep.lap ψ z.1 := by
  simp only [lap_dir (smooth_of t.1)]
  exact SC.sum _ hV fun i _ => (test_d hV (test_d hV t _) _).1

theorem Th_sc (Q : Quad V Cv) {ψ : E → ℝ} (t : Test V Γ fun z : E × E => ψ z.1) (γ : ℝ) : SC V (Th γ ψ) := by
  have V0 := Q.nonneg
  have tG := (test_G Q t).1
  have a : SC V fun z : E × E => fderiv ℝ (fderiv ℝ ψ) z.1 z.2 z.2 := by
    have := tG.along (SC.clm V0 (ContinuousLinearMap.inl ℝ E E) (SC_snd Q))
    refine cast (congrArg (SC V) (funext fun z => ?_)) this
    rw [along, (G_fd (smooth_of t.1) z _).2]; simp
  have := (a.add ((lap_sc V0 t).smul (-1))).add (tG.smul γ)
  refine cast (congrArg (SC V) (funext fun z => ?_)) this
  simp only [Th, smul_eq_mul]; ring

/-- **The first two moments** of the function `Th` over the velocity. The mixed term is odd. -/
theorem Th_moment (Q : Quad V Cv) {ψ : E → ℝ} (c : ContDiff ℝ ∞ ψ) (γ : ℝ) (x : E) :
    ∫ v, Th γ ψ (x, v) ∂stdGaussian E = 0 ∧
      ∫ v, Th γ ψ (x, v) ^ 2 ∂stdGaussian E = 2 * hs2 ψ x + γ ^ 2 * ‖fderiv ℝ ψ x‖ ^ 2 := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨B, hB⟩ : ∃ B, B = fderiv ℝ (fderiv ℝ ψ) x := ⟨_, rfl⟩
  have Bs : ∀ u w, B u w = B w u := fun u w => by rw [hB]; exact (c.contDiffAt.isSymmSndFDerivAt (by simp)).eq u w
  obtain ⟨A, hA⟩ : ∃ A : E →L[ℝ] E, ∀ u w, ⟪A u, w⟫ = B u w := by
    refine ⟨∑ i, ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp B).smulRight (b i), fun u w => ?_⟩
    rw [_root_.sum_apply, sum_inner]
    have := congrArg (B u) (b.sum_repr' w)
    rw [_root_.map_sum] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    simp [inner_smul_left, mul_comm]
  have As : ∀ u w, ⟪A u, w⟫ = ⟪u, A w⟫ := fun u w => by rw [hA, real_inner_comm, hA, Bs]
  have tr : trc A = OverStep.lap ψ x := by
    rw [trc, OverStep.lap]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, hA, hB]
  have q : ∀ v, fderiv ℝ (fderiv ℝ ψ) x v v - OverStep.lap ψ x = qf A v := fun v => by
    rw [qf, tr, real_inner_comm, hA, hB]
  obtain ⟨i1, z1, i2, m2⟩ := qf_moment Q As
  obtain ⟨L, hL⟩ : ∃ L, L = fderiv ℝ ψ x := ⟨_, rfl⟩
  have k1 : Integrable (fun v => L v) (stdGaussian E) :=
    L.integrable_comp ((IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable (by norm_num))
  obtain ⟨k2, k3⟩ := gauss_second (L.smulRight L)
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul, ← pow_two] at k2 k3
  have k4 : ∑ i, L (b i) ^ 2 = ‖L‖ ^ 2 := by rw [hL, ← norm_d]; rfl
  have e : ∀ v, Th γ ψ (x, v) = qf A v + γ * L v := fun v => by rw [Th, q, hL]
  have mq : MemLp (qf A) 2 (stdGaussian E) := (memLp_two_iff_integrable_sq i1.aestronglyMeasurable).mpr i2
  have mL : MemLp (fun v => L v) 2 (stdGaussian E) := (memLp_two_iff_integrable_sq k1.aestronglyMeasurable).mpr k2
  have i3 : Integrable (fun v => qf A v * L v) (stdGaussian E) := mq.integrable_mul mL
  have odd : ∫ v, qf A v * L v ∂stdGaussian E = 0 := by
    have := AvgGauss.integral_neg fun v => qf A v * L v
    simp only [qf, map_neg, inner_neg_left, inner_neg_right, neg_neg, mul_neg, integral_neg] at this
    simp only [qf]; linarith
  constructor
  · simp only [e]
    rw [integral_add i1 (k1.const_mul γ), z1, integral_const_mul, lin_mean]; ring
  · have e2 : ∀ v, Th γ ψ (x, v) ^ 2 = qf A v ^ 2 + (γ ^ 2 * L v ^ 2 + 2 * γ * (qf A v * L v)) := fun v => by rw [e]; ring
    simp only [e2]
    refine (integral_add i2 ((k2.const_mul (γ ^ 2)).add (i3.const_mul (2 * γ)))).trans ?_
    rw [integral_add' (k2.const_mul (γ ^ 2)) (i3.const_mul (2 * γ)), integral_const_mul, integral_const_mul, odd, m2, k3, k4, hL]
    have : ∑ i, ‖A (stdOrthonormalBasis ℝ E i)‖ ^ 2 = hs2 ψ x := by
      rw [hs2]
      refine sum_congr rfl fun i _ => ?_
      have n := (b.sum_sq_norm_inner_left (A (b i))).symm
      refine n.trans (sum_congr rfl fun j _ => ?_)
      rw [second_dir c, ← hB, Bs, ← hA, Real.norm_eq_abs, sq_abs]
    rw [this]; ring

/-- **The norm of the dual function** is bounded by the norm of `Λψ`. -/
theorem Th_le (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (hs : ∀ x, HasFDerivAt s (-(H x)) x) (cs : ContDiff ℝ ∞ s) {η lam : ℝ} (lo : ∀ x w, η * ‖w‖ ^ 2 ≤ ⟪H x w, w⟫) (l0 : 0 < lam)
    (pc : ∀ g : E → ℝ, Test V Γ (fun z : E × E => g z.1) →
      ∫ x, (g x - ∫ y, g y ∂pr) ^ 2 ∂pr ≤ lam⁻¹ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂pr) {ψ : E → ℝ}
    (t : Test V Γ fun z : E × E => ψ z.1) (γ : ℝ) :
    ∫ z, Th γ ψ z ^ 2 ∂pr.prod (stdGaussian E) ≤ (2 + max (γ ^ 2 - 2 * η) 0 / lam) * ∫ x, OverStep.gen s ψ x ^ 2 ∂pr := by
  have := P.prob
  have V0 := Q.nonneg
  have sT := Th_sc Q t γ
  have i : Integrable (fun z => Th γ ψ z ^ 2) (pr.prod (stdGaussian E)) := by
    simp only [pow_two]; exact P.int _ (SC_mul V0 sT sT)
  have i1 := int1 P (hs2_sc V0 t)
  have i2 := int1 P (F := fun x => ‖fderiv ℝ ψ x‖ ^ 2) (d2_sc V0 t)
  rw [integral_prod _ i]
  simp only [(Th_moment Q (smooth_of t.1) γ _).2]
  rw [integral_add (i1.const_mul 2) (i2.const_mul _), integral_const_mul, integral_const_mul]
  have k1 := boch_low Q P scs ps hs cs lo t
  have k2 := grad_le Q P scs ps l0 pc t
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂pr := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ x, OverStep.gen s ψ x ^ 2 ∂pr := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact integral_nonneg fun _ => by positivity
  rw [← hA, ← hB] at k1 k2
  rw [← hA, ← hB]
  have m1 : (γ ^ 2 - 2 * η) * A ≤ max (γ ^ 2 - 2 * η) 0 * (lam⁻¹ * B) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) A0).trans (mul_le_mul_of_nonneg_left k2 (le_max_right _ _))
  calc _ ≤ 2 * B + max (γ ^ 2 - 2 * η) 0 * (lam⁻¹ * B) := by linarith
    _ = _ := by rw [div_eq_mul_inv]; ring

end field

section main
variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

/-- **The velocity gradient and the norm of a solution** at every friction, with `K = 2 + max (γ² - 2 η) 0 / lam`. -/
theorem main (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (hs : ∀ x, HasFDerivAt s (-(H x)) x) (cs : ContDiff ℝ ∞ s) (sol : Solv V Γ s pr) {η lam : ℝ}
    (lo : ∀ x w, η * ‖w‖ ^ 2 ≤ ⟪H x w, w⟫) (l0 : 0 < lam)
    (pc : ∀ g : E → ℝ, Test V Γ (fun z : E × E => g z.1) →
      ∫ x, (g x - ∫ y, g y ∂pr) ^ 2 ∂pr ≤ lam⁻¹ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂pr) {φ : E × E → ℝ} (h : Test V Γ φ)
    {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c) :
    γ ^ 2 * ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) ≤
        (2 + max (γ ^ 2 - 2 * η) 0 / lam) * ∫ x, (f x - ∫ y, f y ∂pr) ^ 2 ∂pr ∧
      (∫ z, φ z ∂pr.prod (stdGaussian E) = 0 → ∫ z, φ z ^ 2 ∂pr.prod (stdGaussian E) ≤
        (1 + (2 + max (γ ^ 2 - 2 * η) 0 / lam)) * ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) := by
  have := P.prob
  have V0 := Q.nonneg
  obtain ⟨K, hK⟩ : ∃ K, K = 2 + max (γ ^ 2 - 2 * η) 0 / lam := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; have := le_max_right (γ ^ 2 - 2 * η) 0; positivity
  -- the mean over the velocity
  obtain ⟨r, hr⟩ : ∃ r : E → ℝ, ∀ x, r x = ∫ v, φ (x, v) ∂stdGaussian E := ⟨_, fun _ => rfl⟩
  have iφ : Integrable φ (pr.prod (stdGaussian E)) := P.int _ h.1
  have iφ2 : Integrable (fun z => φ z ^ 2) (pr.prod (stdGaussian E)) := P.int _ (test_sq V0 h).1
  have mφ : MemLp φ 2 (pr.prod (stdGaussian E)) :=
    (memLp_two_iff_integrable_sq h.1.1.continuous.aestronglyMeasurable).mpr iφ2
  have mx : ∀ x, MemLp (fun v => φ (x, v)) 2 (stdGaussian E) := fun x =>
    mem1 quadN gauss_prd (F := fun v => φ (x, v)) (SC_slice Q h.1 x)
  have cx : ∀ x, ∫ v, (φ (x, v) - r x) ^ 2 ∂stdGaussian E = ∫ v, φ (x, v) ^ 2 ∂stdGaussian E - r x ^ 2 := fun x => by
    have := center (mx x); rwa [← hr] at this
  have mr : StronglyMeasurable r := by
    have := h.1.1.continuous.stronglyMeasurable.integral_prod_right' (ν := stdGaussian E)
    exact cast (congrArg StronglyMeasurable (funext fun x => (hr x).symm)) this
  have i2 : Integrable (fun x => ∫ v, φ (x, v) ^ 2 ∂stdGaussian E) pr := iφ2.integral_prod_left
  have ir2 : Integrable (fun x => r x ^ 2) pr := by
    refine i2.mono' (mr.pow 2).aestronglyMeasurable (.of_forall fun x => ?_)
    have a : 0 ≤ ∫ v, (φ (x, v) - r x) ^ 2 ∂stdGaussian E := integral_nonneg fun v => sq_nonneg _
    rw [cx] at a
    rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith
  have mr2 : MemLp r 2 pr := (memLp_two_iff_integrable_sq mr.aestronglyMeasurable).mpr ir2
  -- the part of `φ` with mean zero over the velocity
  obtain ⟨D, hD⟩ : ∃ D, D = ∫ x, ∫ v, (φ (x, v) - r x) ^ 2 ∂stdGaussian E ∂pr := ⟨_, rfl⟩
  have D0 : 0 ≤ D := by rw [hD]; exact integral_nonneg fun x => integral_nonneg fun v => sq_nonneg _
  have eD : D = ∫ z, φ z ^ 2 ∂pr.prod (stdGaussian E) - ∫ x, r x ^ 2 ∂pr := by
    rw [hD]; simp only [cx]; rw [integral_sub i2 ir2, ← integral_prod _ iφ2]
  have igv : Integrable (fun z => ‖gv φ z‖ ^ 2) (pr.prod (stdGaussian E)) := P.int _ (SC_normsq V0 (SC_gv V0 h.1))
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) := ⟨_, rfl⟩
  have DA : D ≤ A := by
    rw [hD, hA, integral_prod _ igv]
    refine integral_mono ?_ igv.integral_prod_left fun x => ?_
    · simp only [cx]; exact i2.sub ir2
    · have := gauss_poinc Q h.1 x; simp only [← hr] at this; exact this
  have md : MemLp (fun z : E × E => φ z - r z.1) 2 (pr.prod (stdGaussian E)) := mφ.sub (mr2.comp_fst (stdGaussian E))
  have nd : ∫ z, (φ z - r z.1) ^ 2 ∂pr.prod (stdGaussian E) = D := by rw [integral_prod _ md.integrable_sq, hD]
  -- the bound for the mean over the velocity
  have key : √(∫ x, (r x - ∫ y, r y ∂pr) ^ 2 ∂pr) ≤ √D * √K := by
    refine dual_bound P sol mr2 (by positivity) fun ψ t => ?_
    have sT := Th_sc Q t γ
    have mT : MemLp (Th γ ψ) 2 (pr.prod (stdGaussian E)) := by
      refine (memLp_two_iff_integrable_sq sT.1.continuous.aestronglyMeasurable).mpr ?_
      simp only [pow_two]; exact P.int _ (SC_mul V0 sT sT)
    have j1 : Integrable (fun z => φ z * Th γ ψ z) (pr.prod (stdGaussian E)) := P.int _ (SC_mul V0 h.1 sT)
    have j2 : Integrable (fun z : E × E => φ z * OverStep.gen s ψ z.1) (pr.prod (stdGaussian E)) :=
      P.int _ (SC_mul V0 h.1 (test_L Q scs ps t).1)
    have j3 : Integrable (fun z : E × E => r z.1 * Th γ ψ z) (pr.prod (stdGaussian E)) :=
      (mr2.comp_fst (stdGaussian E)).integrable_mul mT
    have z := dual Q P scs ps h e t
    have pt : ∀ z : E × E, φ z * (fderiv ℝ (fderiv ℝ ψ) z.1 z.2 z.2 + fderiv ℝ ψ z.1 (s z.1) + γ * fderiv ℝ ψ z.1 z.2) =
        φ z * Th γ ψ z + φ z * OverStep.gen s ψ z.1 := fun z => by rw [Th, OverStep.gen]; ring
    simp only [pt] at z
    rw [integral_add j1 j2] at z
    have a1 : ∫ z, φ z * OverStep.gen s ψ z.1 ∂pr.prod (stdGaussian E) = ∫ x, r x * OverStep.gen s ψ x ∂pr := by
      rw [integral_prod _ j2]; simp only [integral_mul_const, hr]
    have a2 : ∫ z, r z.1 * Th γ ψ z ∂pr.prod (stdGaussian E) = 0 := by
      rw [integral_prod _ j3]
      simp only [integral_const_mul, (Th_moment Q (smooth_of t.1) γ _).1, mul_zero, integral_zero]
    have a3 : ∫ z, (φ z - r z.1) * Th γ ψ z ∂pr.prod (stdGaussian E) = ∫ z, φ z * Th γ ψ z ∂pr.prod (stdGaussian E) := by
      simp only [sub_mul]; rw [integral_sub j1 j3, a2, sub_zero]
    obtain ⟨-, k⟩ := GapSmall.cs md mT
    rw [a3, nd] at k
    rw [show ∫ x, r x * OverStep.gen s ψ x ∂pr = -∫ z, φ z * Th γ ψ z ∂pr.prod (stdGaussian E) by linarith, abs_neg]
    refine k.trans ?_
    rw [mul_assoc, ← sqrt_mul K0]
    refine mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) (sqrt_nonneg _)
    rw [hK]; exact Th_le Q P scs ps hs cs lo l0 pc t γ
  obtain ⟨R, hR⟩ : ∃ R, R = ∫ x, (r x - ∫ y, r y ∂pr) ^ 2 ∂pr := ⟨_, rfl⟩
  have R0 : 0 ≤ R := by rw [hR]; exact integral_nonneg fun _ => sq_nonneg _
  rw [← hR] at key
  have kR : R ≤ D * K := by
    have := pow_le_pow_left₀ (sqrt_nonneg _) key 2
    rwa [mul_pow, sq_sqrt R0, sq_sqrt D0, sq_sqrt K0] at this
  rw [← hK, ← hA]
  constructor
  · -- the energy identity
    have tf : SC V fun z : E × E => f z.1 := by
      have := (test_gen Q scs ps h γ).1.add (SC.const V0 c)
      refine cast (congrArg (SC V) (funext fun z => ?_)) this
      rw [e]; ring
    have mf := mem1 Q P tf
    have cf : ∫ y, f y ∂pr = c := by
      have m := mean_gen Q P scs h γ
      simp only [e] at m
      rw [mean_fst P fun x => f x - c, integral_sub (int1 P tf) (integrable_const _)] at m
      simp only [integral_const, probReal_univ, one_smul] at m; linarith
    have j1 : Integrable (fun z : E × E => φ z * (f z.1 - c)) (pr.prod (stdGaussian E)) := by
      have := P.int _ (SC_mul V0 h.1 (test_gen Q scs ps h γ).1); simpa only [e] using this
    have en : γ * A = -∫ z, φ z * (f z.1 - c) ∂pr.prod (stdGaussian E) := by
      have m := mean_gen Q P scs (test_sq V0 h) γ
      have pt : ∀ z, gen s γ (fun y => φ y ^ 2) z = 2 * (φ z * (f z.1 - c)) + 2 * γ * ‖gv φ z‖ ^ 2 := fun z => by
        rw [gen_sq Q h.1, e, gv_norm]; simp only [dir]; ring
      simp only [pt] at m
      rw [integral_add (j1.const_mul 2) (igv.const_mul _), integral_const_mul, integral_const_mul, ← hA] at m
      linarith
    have a1 : ∫ z, φ z * (f z.1 - c) ∂pr.prod (stdGaussian E) = ∫ x, (r x - ∫ y, r y ∂pr) * (f x - c) ∂pr := by
      have i5 : Integrable (fun x => r x * (f x - c)) pr := mr2.integrable_mul (mem_center mf c)
      have i6 : Integrable (fun x => (∫ y, r y ∂pr) * (f x - c)) pr :=
        ((mem_center mf c).integrable (by norm_num)).const_mul _
      rw [integral_prod _ j1]
      simp only [integral_mul_const, ← hr, sub_mul]
      rw [integral_sub i5 i6, integral_const_mul, integral_sub (int1 P tf) (integrable_const _), cf]
      simp
    obtain ⟨-, k⟩ := GapSmall.cs (mem_center mr2 (∫ y, r y ∂pr)) (mem_center mf c)
    rw [cf]
    obtain ⟨F, hF⟩ : ∃ F, F = ∫ x, (f x - c) ^ 2 ∂pr := ⟨_, rfl⟩
    have F0 : 0 ≤ F := by rw [hF]; exact integral_nonneg fun _ => sq_nonneg _
    rw [← hR, ← hF, ← a1] at k
    rw [← hF]
    have A0 : 0 ≤ A := D0.trans DA
    have k1 : (γ * A) ^ 2 ≤ R * F := by
      have := pow_le_pow_left₀ (abs_nonneg _) k 2
      rw [sq_abs, mul_pow, sq_sqrt R0, sq_sqrt F0] at this
      rw [en, neg_sq]; exact this
    have k2 : R * F ≤ A * K * F := by gcongr; exact kR.trans (by gcongr)
    rcases A0.eq_or_lt with a | a
    · rw [← a, mul_zero]; positivity
    · have : A * (γ ^ 2 * A) ≤ A * (K * F) := by nlinarith
      exact le_of_mul_le_mul_left this a
  · intro z0
    have rz : ∫ y, r y ∂pr = 0 := by
      rw [integral_prod _ iφ] at z0; simpa only [hr] using z0
    have e1 : R = ∫ x, r x ^ 2 ∂pr := by rw [hR, rz]; simp only [sub_zero]
    calc _ = R + D := by rw [e1]; linarith
      _ ≤ D * K + D := by gcongr
      _ = (1 + K) * D := by ring
      _ ≤ _ := by gcongr

end main

/-! ### The constant -/

/-- The constant `C_γ` of the paper, `C_γ² = (2 + max (γ² - 2 η) 0 / lam) / γ²`. -/
noncomputable def Cg (η lam γ : ℝ) : ℝ := √(2 + max (γ ^ 2 - 2 * η) 0 / lam) / γ

theorem Cg_sq {η lam γ : ℝ} (l0 : 0 < lam) : Cg η lam γ ^ 2 = (2 + max (γ ^ 2 - 2 * η) 0 / lam) / γ ^ 2 := by
  have := le_max_right (γ ^ 2 - 2 * η) 0
  rw [Cg, div_pow, sq_sqrt (by positivity)]

theorem Cg_nonneg {η lam γ : ℝ} (γ0 : 0 < γ) : 0 ≤ Cg η lam γ := div_nonneg (sqrt_nonneg _) γ0.le

/-- For `η = lam = m` the constant is `max (√2 / γ) (1 / √m)`. -/
theorem Cg_low {m γ : ℝ} (m0 : 0 < m) (γ0 : 0 < γ) : Cg m m γ = max (√2 / γ) (1 / √m) := by
  rcases le_total (2 * m) (γ ^ 2) with a | a
  · have e : √(2 + max (γ ^ 2 - 2 * m) 0 / m) = γ / √m := by
      rw [max_eq_left (by linarith), show 2 + (γ ^ 2 - 2 * m) / m = (γ / √m) ^ 2 by rw [div_pow, sq_sqrt m0.le]; field_simp; ring]
      exact sqrt_sq (by positivity)
    have k : √2 / γ ≤ 1 / √m := by
      rw [div_le_div_iff₀ γ0 (sqrt_pos.mpr m0), one_mul, ← sqrt_mul (by norm_num)]
      exact sqrt_le_iff.mpr ⟨γ0.le, a⟩
    rw [Cg, e, max_eq_right k]; field_simp
  · have k : 1 / √m ≤ √2 / γ := by
      rw [div_le_div_iff₀ (sqrt_pos.mpr m0) γ0, one_mul, ← sqrt_mul (by norm_num)]
      exact le_sqrt_of_sq_le a
    rw [Cg, max_eq_right (by linarith : γ ^ 2 - 2 * m ≤ 0), max_eq_left k]; simp

/-! ### The whole space -/

section space
variable [MeasurableSpace E] [BorelSpace E] {U : E → ℝ} {S : ℕ → ℝ} {η lam m α ζ : ℝ}

/-- **The velocity gradient and the norm of a solution on the whole space**, at every friction `γ > 0`. The hypotheses on the
target are `Hess L ≥ η` and the Poincaré inequality with the constant `lam` for functions of the class. -/
theorem space_grad (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (α0 : 0 < α)
    (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) (lo : ∀ x w, η * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (l0 : 0 < lam)
    (pc : ∀ g : E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => g z.1) →
      ∫ x, (g x - ∫ y, g y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ≤
        (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂volume.tilted fun x => -U x) / lam)
    (γ0 : 0 < γ) {φ : E × E → ℝ} (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {f : E → ℝ} {c : ℝ}
    (e : ∀ z, gen s γ φ z = f z.1 - c) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
        Cg η lam γ ^ 2 * ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ∧
      (∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0 →
        ∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤ (1 + γ ^ 2 * Cg η lam γ ^ 2) * Cg η lam γ ^ 2 *
          ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) := by
  have P := GrowTheorem.prd_space one_pos hU gr hs α0 inw
  obtain ⟨a, b⟩ := main (H := fun x => -fderiv ℝ s x) quadN P (scs_space hs)
    (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
    (fun x => by rw [neg_neg]; exact (hs.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt) hs.smooth
    (solv_space hU gr hs α0 inw) (fun x w => by simpa using lo x w) l0
    (fun g hg => (pc g hg).trans_eq (by rw [div_eq_inv_mul])) h e
  have e1 : γ ^ 2 * Cg η lam γ ^ 2 = 2 + max (γ ^ 2 - 2 * η) 0 / lam := by rw [Cg_sq l0]; field_simp
  rw [← e1] at a b
  have a1 : ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
      Cg η lam γ ^ 2 * ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) := by
    rw [mul_assoc] at a; exact le_of_mul_le_mul_left a (by positivity)
  refine ⟨a1, fun z => (b z).trans ?_⟩
  rw [mul_assoc (1 + γ ^ 2 * Cg η lam γ ^ 2)]
  exact mul_le_mul_of_nonneg_left a1 (by positivity)

omit [MeasurableSpace E] [BorelSpace E] in
/-- A lower bound `m > 0` of the Hessian gives the inward drift. -/
theorem low_inward (hs : Force s S) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hU : ContDiff ℝ ∞ U) (m0 : 0 < m)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) : ∃ α ζ : ℝ, 0 < α ∧ ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ := by
  have hi : ∀ x w, -⟪fderiv ℝ s x w, w⟫ ≤ max m (S 1) * ‖w‖ ^ 2 := fun x w => by
    have n : ‖fderiv ℝ s x‖ ≤ S 1 := by have := hs.bound 1 le_rfl x; rwa [norm_iteratedFDeriv_one] at this
    have a := (neg_le_abs _).trans (abs_real_inner_le_norm (fderiv ℝ s x w) w)
    have b := (fderiv ℝ s x).le_of_opNorm_le n w
    calc _ ≤ ‖fderiv ℝ s x w‖ * ‖w‖ := a
      _ ≤ S 1 * ‖w‖ * ‖w‖ := by gcongr
      _ = S 1 * ‖w‖ ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _
  exact ⟨m / 2, _, half_pos m0, ExplSize.inward hs.smooth (ExplBound.hess_sym hU gr hs.smooth) m0 (le_max_left _ _) lo hi⟩

/-- **Claim (0).** For `Hess L ≥ m > 0` the Poincaré inequality holds with the constant `m`. -/
theorem space_poinc (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (m0 : 0 < m)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) {g : E → ℝ}
    (hg : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => g z.1)) :
    ∫ x, (g x - ∫ y, g y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ≤
      (∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂volume.tilted fun x => -U x) / m := by
  obtain ⟨α, ζ, α0, inw⟩ := low_inward hs gr hU m0 lo
  refine (poinc (H := fun x => -fderiv ℝ s x) quadN (GrowTheorem.prd_space one_pos hU gr hs α0 inw) (scs_space hs)
    (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero])
    (fun x => by rw [neg_neg]; exact (hs.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt) hs.smooth
    (solv_space hU gr hs α0 inw) m0 (fun x w => by simpa using lo x w) hg).trans_eq (by rw [div_eq_inv_mul])

/-- **The bounds for `Hess L ≥ m > 0`** at every friction `γ > 0`, with the constant `max (√2 / γ) (1 / √m)`. -/
theorem space_low (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : Force s S) (m0 : 0 < m)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ -⟪fderiv ℝ s x w, w⟫) (γ0 : 0 < γ) {φ : E × E → ℝ}
    (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
        max (√2 / γ) (1 / √m) ^ 2 * ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x) ∧
      (∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0 →
        ∫ z, φ z ^ 2 ∂(volume.tilted fun x => -U x).prod (stdGaussian E) ≤
          (1 + γ ^ 2 * max (√2 / γ) (1 / √m) ^ 2) * max (√2 / γ) (1 / √m) ^ 2 *
            ∫ x, (f x - ∫ y, f y ∂volume.tilted fun x => -U x) ^ 2 ∂(volume.tilted fun x => -U x)) := by
  obtain ⟨α, ζ, α0, inw⟩ := low_inward hs gr hU m0 lo
  rw [← Cg_low m0 γ0]
  exact space_grad hU gr hs α0 inw lo m0 (fun g hg => space_poinc hU gr hs m0 lo hg) γ0 h e

end space

end RTS.HypoGrad
