import RTS.Accuracy.Blocks.BlockBiasField

/-!
# The Poisson equation and the field of Algorithm 2 for one block (paper: `cor:blocks`)

The target is a product over the block `K` and its complement, the score is `s = score K s₁ s₂`, and the errors `ξ i x` of the scores may
couple the blocks and may depend on all of `x`. `P` is the orthogonal projection on the block.
* `coef_in`: both terms of the bias coefficient are means of `⟨∇_v φ, W⟩`, for every solution `φ` of the Poisson equation.
* `lift_sol`: the solution of the Poisson equation of the block gives a solution on the whole space.
* `P_dd`, `cut_Tk`, `sum_X`, `sum_W`: the block of the field of Algorithm 2. `BlkSize` puts the parts together.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.BlkAlgo

open KineticRefresh StepExpansion StepSplitting SplitStep BiasFormula MinibatchBias BatchVar ExplGrad ExplNoise ExplThird ExplAlgo
  ExplFull ExplBound MinibatchTheorem MinibatchInstances NfxBias AlgoTwo TargetLaw HypoGrad HypoSize AnisoCollapse BlkGeom BlkField
open ChainBounds (Force)
open ChainStep (Pk)
open CutSharp (nv Rb pp BatchP noiseP Kx half_batch batch_ok bd_av bd_Rb BD)
open StepLyap (Vq Vq_nonneg)
open ExplSize (quadN)
open ChainGenerator (gauss_second)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : Submodule ℝ E}

section general
variable [MeasurableSpace E] [BorelSpace E] {β : Type*} [Fintype β] [MeasurableSpace β] {N : E × E → ℝ} {Γ : Set E}
  {n : β → E → E} {Sh : β → E → E →L[ℝ] E} {ν : Measure β} [IsProbabilityMeasure ν]
  {Kh : ℝ → β → E → E →L[ℝ] E} {M' : ℕ → ℝ} {h₀ R γ : ℝ} {r : E → E} {μ : Measure E} {U : E → ℝ} {s : E → E}

/-- **Both terms of the bias coefficient** are means of inner products with the velocity gradient, for every batch. -/
theorem coef_in (G : Good N Γ r μ U s γ) (B : BatchP Γ n Sh ν Kh M' h₀ R) (hU : ContDiff ℝ ∞ U)
    (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) (hs : ContDiff ℝ ∞ s) {φ : E × E → ℝ} (h : Test N Γ φ) :
    SC N (X s n Sh ν) ∧ SC N (fun z => W0 s z + X s n Sh ν z) ∧
      ∫ z, noiseTerm s n Sh ν φ z ∂(μ.tilted fun x => -U x).prod (stdGaussian E) =
        ∫ z, ⟪gv φ z, X s n Sh ν z⟫ ∂(μ.tilted fun x => -U x).prod (stdGaussian E) ∧
      ∫ z, T0 s γ φ z ∂(μ.tilted fun x => -U x).prod (stdGaussian E) +
          ∫ z, noiseTerm s n Sh ν φ z ∂(μ.tilted fun x => -U x).prod (stdGaussian E) =
        ∫ z, ⟪gv φ z, W0 s z + X s n Sh ν z⟫ ∂(μ.tilted fun x => -U x).prod (stdGaussian E) := by
  obtain ⟨g', W, S, a, κ, K, L, C, c', T, hc, q1, q2⟩ := G
  obtain ⟨κ', K', θ₀, Cv, n₀, Y⟩ := sys T
  obtain ⟨θ, θ0, iV⟩ := T.iV
  have Q := quad_of_sys Y
  have P : Prd (Vq a W) Γ s (μ.tilted fun x => -U x) := prd Q T.base T.smooth T.grad T.pU T.iU (scs T) θ0 iV
  obtain ⟨R', l, H, Li, hl⟩ := noiseP T B
  have t := test_swap hc q2 h
  have sym := hess_sym hU gr hs
  have sX := SC_X (.of_quad Q) H.alg
  have sW := SC_W0 (.of_quad Q) (scs T) hs
  have sWX := sW.add sX
  refine ⟨⟨sX.1, fun k => slow_swap hc q1 (sX.2 k)⟩, ⟨sWX.1, fun k => slow_swap hc q1 (sWX.2 k)⟩, noise_ibp (.of_quad Q) P H.alg t.1, ?_⟩
  rw [full_ibp (.of_quad Q) P H.alg hs sym t γ, noise_ibp (.of_quad Q) P H.alg t.1,
    ← integral_add (P.int _ (SC_inner Q.nonneg (SC_gv Q.nonneg t.1) sW)) (P.int _ (SC_inner Q.nonneg (SC_gv Q.nonneg t.1) sX))]
  simp only [← inner_add_right]

end general

section solution
variable [MeasurableSpace E] [BorelSpace E] {U₁ : K → ℝ} {s₁ : K → K} {U₂ : Kᗮ → ℝ} {s₂ : Kᗮ → Kᗮ} {γ : ℝ}

/-- The law of the block under the product target. -/
theorem law_join (T₁ : Pot U₁ s₁) (T₂ : Pot U₂ s₂) :
    (volume.tilted fun x : E => -join K U₁ U₂ x).map K.orthogonalProjectionOnto = volume.tilted fun y => -U₁ y :=
  law_block T₁.smooth.continuous.measurable T₂.smooth.continuous.measurable T₂.int

/-- Means of functions of the block. -/
theorem mean_join (T₁ : Pot U₁ s₁) (T₂ : Pot U₂ s₂) {f : K → ℝ} (hf : Continuous f) :
    ∫ x : E, f (K.orthogonalProjectionOnto x) ∂volume.tilted (fun x : E => -join K U₁ U₂ x) =
      ∫ y, f y ∂volume.tilted fun y => -U₁ y := by
  rw [← law_join T₁ T₂, integral_map K.orthogonalProjectionOnto.continuous.aemeasurable hf.aestronglyMeasurable]

theorem cont_pos {f : K → ℝ} (hf : Test (fun z : K × K => ‖z‖ ^ 2) {0} (fun z : K × K => f z.1)) : Continuous f :=
  hf.1.1.continuous.comp (Continuous.prodMk continuous_id continuous_const : Continuous fun y : K => (y, (0 : K)))

/-- **The solution of the Poisson equation of the block** gives a solution on the whole space with the same mean. -/
theorem lift_sol (T₁ : Pot U₁ s₁) (T₂ : Pot U₂ s₂) (γ0 : 0 < γ) {f : K → ℝ}
    (hf : Test (fun z : K × K => ‖z‖ ^ 2) {0} (fun z : K × K => f z.1)) :
    ∃ φ : K × K → ℝ, Test (fun z : K × K => ‖z‖ ^ 2) {0} φ ∧
      (∀ z, ChainGenerator.gen s₁ γ φ z = f z.1 - ∫ y, f y ∂volume.tilted fun y => -U₁ y) ∧
      ∫ z, φ z ∂(volume.tilted fun y => -U₁ y).prod (stdGaussian K) = 0 ∧
      Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z => φ (PP K z)) ∧
      ∀ z, ChainGenerator.gen (score K s₁ s₂) γ (fun z => φ (PP K z)) z =
        f (K.orthogonalProjectionOnto z.1) - ∫ x, f (K.orthogonalProjectionOnto x) ∂volume.tilted fun x : E => -join K U₁ U₂ x := by
  obtain ⟨S, hs⟩ := T₁.force
  obtain ⟨α, ζ, α0, inw⟩ := T₁.inward
  have P := GrowTheorem.prd_space one_pos T₁.smooth T₁.grad hs α0 inw
  have := P.prob
  have V0 : ∀ z : K × K, 0 ≤ ‖z‖ ^ 2 := fun z => sq_nonneg _
  obtain ⟨φ, t, e⟩ := poisson_space γ0 T₁.smooth T₁.grad hs α0 inw _ hf
  have m : ∫ y : K × K, f y.1 ∂(volume.tilted fun y => -U₁ y).prod (stdGaussian K) = ∫ y, f y ∂volume.tilted fun y => -U₁ y := by
    rw [integral_fun_fst (μ := volume.tilted fun y => -U₁ y) (ν := stdGaussian K) f]; simp
  rw [m] at e
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ z, φ z ∂(volume.tilted fun y => -U₁ y).prod (stdGaussian K) := ⟨_, rfl⟩
  have t' : Test (fun z : K × K => ‖z‖ ^ 2) {0} fun z => φ z - c := by
    refine ⟨cast (congrArg (SC _) (funext fun z => (sub_eq_add_neg (φ z) c).symm)) (t.1.add (SC.const V0 (-c))), fun g hg z => ?_⟩
    change φ (z + (g, 0)) - c = φ z - c
    rw [t.2 g hg z]
  have e' : ∀ z, ChainGenerator.gen s₁ γ (fun z => φ z - c) z = f z.1 - ∫ y, f y ∂volume.tilted fun y => -U₁ y := fun z => by
    rw [ChainLimit.gen_sub s₁ γ t.1.1 contDiff_const, ChainLimit.gen_const, sub_zero, e]
  refine ⟨fun z => φ z - c, t', e', ?_, test_lift t', fun z => ?_⟩
  · rw [integral_sub (P.int _ t.1) (integrable_const _), ← hc]; simp
  · rw [gen_lift (fun x => score_proj s₁ s₂ x) γ t'.1.1, e', mean_join T₁ T₂ (cont_pos hf)]; rfl

end solution

section algebra
variable {ι : Type*} [Fintype ι] {w : ι → ℝ} {ξ : ι → E → E} {s : E → E} {s₁ : K → K}

/-- The derivatives of the score in the block. -/
theorem P_first (hs : ContDiff ℝ ∞ s) (h1 : ContDiff ℝ ∞ s₁) (hp : ∀ x, K.orthogonalProjectionOnto (s x) = s₁ (K.orthogonalProjectionOnto x))
    (x a : E) : K.orthogonalProjectionOnto (fderiv ℝ s x a) = fderiv ℝ s₁ (K.orthogonalProjectionOnto x) (K.orthogonalProjectionOnto a) := by
  have d : HasFDerivAt (fun x => K.orthogonalProjectionOnto (s x)) (K.orthogonalProjectionOnto.comp (fderiv ℝ s x)) x :=
    K.orthogonalProjectionOnto.hasFDerivAt.comp x ((hs.differentiable (by simp)) x).hasFDerivAt
  rw [← fd_lift K.orthogonalProjectionOnto h1, ← funext hp, d.fderiv]; rfl

theorem P_second (hs : ContDiff ℝ ∞ s) (h1 : ContDiff ℝ ∞ s₁) (hp : ∀ x, K.orthogonalProjectionOnto (s x) = s₁ (K.orthogonalProjectionOnto x))
    (x a c : E) : K.orthogonalProjectionOnto (fderiv ℝ (fderiv ℝ s) x a c) =
      fderiv ℝ (fderiv ℝ s₁) (K.orthogonalProjectionOnto x) (K.orthogonalProjectionOnto a) (K.orthogonalProjectionOnto c) := by
  have c1 : ContDiff ℝ ∞ fun y => fderiv ℝ s y c := (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have c2 : ContDiff ℝ ∞ fun y => fderiv ℝ s₁ y (K.orthogonalProjectionOnto c) :=
    (h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have d : HasFDerivAt (fun x => K.orthogonalProjectionOnto (fderiv ℝ s x c))
      (K.orthogonalProjectionOnto.comp (fderiv ℝ (fun y => fderiv ℝ s y c) x)) x :=
    K.orthogonalProjectionOnto.hasFDerivAt.comp x ((c1.differentiable (by simp)) x).hasFDerivAt
  rw [app_fd hs, app_fd h1, ← fd_lift K.orthogonalProjectionOnto c2, ← funext fun x => P_first hs h1 hp x c, d.fderiv]; rfl

theorem P_lap [MeasurableSpace E] [BorelSpace E] (hs : ContDiff ℝ ∞ s) (h1 : ContDiff ℝ ∞ s₁)
    (hp : ∀ x, K.orthogonalProjectionOnto (s x) = s₁ (K.orthogonalProjectionOnto x)) (x : E) :
    K.orthogonalProjectionOnto (lapS s x) = lapS s₁ (K.orthogonalProjectionOnto x) := by
  refine ext_inner_right ℝ fun u => ?_
  let D : K →L[ℝ] K →L[ℝ] K := fderiv ℝ (fderiv ℝ s₁) (K.orthogonalProjectionOnto x)
  let B : K →L[ℝ] K →L[ℝ] ℝ := (ContinuousLinearMap.compL ℝ K K ℝ (innerSL ℝ u)).comp D
  have hB : ∀ a c, B a c = ⟪D a c, u⟫ := fun a c => real_inner_comm _ _
  let B' : E →L[ℝ] E →L[ℝ] ℝ := (((B.comp K.orthogonalProjectionOnto).flip).comp K.orthogonalProjectionOnto).flip
  have cB : Continuous fun a : K => B a a := by fun_prop
  have l : ∑ i, B (K.orthogonalProjectionOnto (stdOrthonormalBasis ℝ E i)) (K.orthogonalProjectionOnto (stdOrthonormalBasis ℝ E i)) =
      ∑ k, B (stdOrthonormalBasis ℝ K k) (stdOrthonormalBasis ℝ K k) := by
    refine ((gauss_second B').2.symm.trans ?_).trans (gauss_second B).2
    rw [← gauss_proj (V := K), integral_map K.orthogonalProjectionOnto.continuous.aemeasurable cB.aestronglyMeasurable]
    rfl
  rw [lapS, lapS, _root_.map_sum, sum_inner, sum_inner]
  simp only [P_second hs h1 hp]
  simp only [hB] at l
  exact l

/-- The part in the block of the field that does not depend on the velocity. The last term is the projection of `Σ₁ s / (4 B)` with
the covariance `Σ₁` of the errors on the whole space. -/
noncomputable def dK (s₁ : K → K) (s : E → E) (w : ι → ℝ) (ξ : ι → E → E) (B : ℝ) (x : E) : K :=
  (-(1 / 4) : ℝ) • fderiv ℝ s₁ (K.orthogonalProjectionOnto x) (s₁ (K.orthogonalProjectionOnto x)) -
    (1 / 8 : ℝ) • lapS s₁ (K.orthogonalProjectionOnto x) +
      (4 * B)⁻¹ • K.orthogonalProjectionOnto (Cv w (fun i => ξ i x) (s x))

theorem P_dd [MeasurableSpace E] [BorelSpace E] (hs : ContDiff ℝ ∞ s) (h1 : ContDiff ℝ ∞ s₁)
    (hp : ∀ x, K.orthogonalProjectionOnto (s x) = s₁ (K.orthogonalProjectionOnto x)) (B : ℝ) (x : E) :
    K.orthogonalProjectionOnto (dd s w ξ B x) = dK s₁ s w ξ B x := by
  rw [dd, dK, map_add, map_sub, map_smul, map_smul, map_smul, P_first hs h1 hp, P_lap hs h1 hp, hp]

/-- The third moment of the errors in the block. -/
theorem cut_Tk (ζ : ι → E) (u : K) : cut K (Tk w ζ (u : E)) = Tk w (fun i => K.orthogonalProjectionOnto (ζ i)) u := by
  ext1 a
  refine ext_inner_right ℝ fun c => ?_
  rw [cut_in, Tk_in, Tk_in]
  simp only [K.inner_orthogonalProjectionOnto_eq_of_mem_right]

theorem sum_X (c : ℝ) (ζ : ι → E) :
    ∑ k, ∑ i, ‖cut K (-c • Tk w ζ (stdOrthonormalBasis ℝ K k : E)) (stdOrthonormalBasis ℝ K i)‖ ^ 2 =
      c ^ 2 * T3 w fun i => K.orthogonalProjectionOnto (ζ i) := by
  have e : ∀ k i, cut K (-c • Tk w ζ (stdOrthonormalBasis ℝ K k : E)) (stdOrthonormalBasis ℝ K i) =
      -c • Tk w (fun i => K.orthogonalProjectionOnto (ζ i)) (stdOrthonormalBasis ℝ K k) (stdOrthonormalBasis ℝ K i) := fun k i => by
    rw [← cut_Tk]; simp [cut]
  simp only [e, norm_smul, mul_pow, ← mul_sum, Tk_norm]
  simp

theorem sum_W (hs : ContDiff ℝ ∞ s) (h1 : ContDiff ℝ ∞ s₁) (hp : ∀ x, K.orthogonalProjectionOnto (s x) = s₁ (K.orthogonalProjectionOnto x))
    (B : ℝ) (x : E) :
    ∑ k, ∑ i, ‖cut K ((-(1 / 24) : ℝ) • fderiv ℝ (fderiv ℝ s) x (stdOrthonormalBasis ℝ K k : E) +
        -(3 * B ^ 2)⁻¹ • Tk w (fun i => ξ i x) (stdOrthonormalBasis ℝ K k : E)) (stdOrthonormalBasis ℝ K i)‖ ^ 2 =
      G3 s₁ w (fun i _ => K.orthogonalProjectionOnto (ξ i x)) B (K.orthogonalProjectionOnto x) := by
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  rw [normsq_sum]
  refine sum_congr rfl fun c _ => ?_
  have p2 := P_second hs h1 hp x (stdOrthonormalBasis ℝ K k : E) (stdOrthonormalBasis ℝ K i : E)
  rw [K.orthogonalProjectionOnto_mem_subspace_eq_self, K.orthogonalProjectionOnto_mem_subspace_eq_self] at p2
  rw [cut_in, _root_.add_apply, _root_.smul_apply, _root_.smul_apply, inner_add_left, inner_smul_left, inner_smul_left, Tk_in,
    ← K.inner_orthogonalProjectionOnto_eq_of_mem_right, p2]
  simp only [K.inner_orthogonalProjectionOnto_eq_of_mem_right, conj_trivial]
  congr 1; ring

omit [FiniteDimensional ℝ E] in
/-- Bounded smooth fields are slow. -/
theorem SC_bd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → G} (h : BD f) :
    SC (fun z : E × E => ‖z‖ ^ 2) fun z => f z.1 := by
  choose S hS using h.2
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun z => sq_nonneg _
  refine MinibatchTheorem.SC_pos V0 h.1 ?_ fun i _ x => hS i x
  refine (Slow.const V0 (S 0)).mono fun z => ?_
  have := hS 0 z.1
  rw [norm_iteratedFDeriv_zero] at this
  rw [abs_of_nonneg (norm_nonneg _)]
  exact this.trans (le_abs_self _)

theorem op_Tk (hξ : ∀ i, BD (ξ i)) (u : E) : OpSC fun x => Tk w (fun i => ξ i x) u := fun Y hY => by
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun z => sq_nonneg _
  have t := SC.sum univ V0 fun i _ => SC_smul V0 ((SC_mul V0 (SC_inner V0 (SC_bd (hξ i)) (SC.const V0 u))
    (SC_inner V0 (SC_bd (hξ i)) hY)).smul (w i)) (SC_bd (hξ i))
  refine cast (congrArg (SC _) (funext fun z => ?_)) t
  change _ = (Tk w (fun i => ξ i z.1) u) (Y z)
  rw [Tk, _root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [_root_.smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_smul, smul_eq_mul, mul_assoc]

theorem op_second (scs : SC (fun z : E × E => ‖z‖ ^ 2) fun z => s z.1) (hs : ContDiff ℝ ∞ s) (u : E) :
    OpSC fun x => fderiv ℝ (fderiv ℝ s) x u := fun Y hY =>
  StepSplitting.SC.app (StepSplitting.SC.app (sDD (.of_quad quadN) scs hs) (SC.const quadN.nonneg _)) hY

theorem SC_Cv (scs : SC (fun z : E × E => ‖z‖ ^ 2) fun z => s z.1) (hξ : ∀ i, BD (ξ i)) :
    SC (fun z : E × E => ‖z‖ ^ 2) fun z => Cv w (fun i => ξ i z.1) (s z.1) := by
  have V0 : ∀ z : E × E, 0 ≤ ‖z‖ ^ 2 := fun z => sq_nonneg _
  have t := SC.sum univ V0 fun i _ => (SC_smul V0 (SC_inner V0 (SC_bd (hξ i)) scs) (SC_bd (hξ i))).smul (w i)
  exact cast (congrArg (SC _) (funext fun z => (Cv_apply _).symm)) t

theorem SC_dd [MeasurableSpace E] [BorelSpace E] (scs : SC (fun z : E × E => ‖z‖ ^ 2) fun z => s z.1) (hs : ContDiff ℝ ∞ s) (hξ : ∀ i, BD (ξ i)) (B : ℝ) :
    SC (fun z : E × E => ‖z‖ ^ 2) fun z => dd s w ξ B z.1 := by
  have t := (((StepSplitting.SC.app (sD (.of_quad quadN) scs hs) scs).smul (-(1 / 4) : ℝ)).add ((SC_lapS (.of_quad quadN) scs hs).smul (-(1 / 8) : ℝ))).add
    ((SC_Cv (w := w) scs hξ).smul (4 * B)⁻¹)
  refine cast (congrArg (SC _) (funext fun z => ?_)) t
  rw [dd]; module

end algebra

end RTS.BlkAlgo
