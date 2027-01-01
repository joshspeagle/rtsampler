import RTS.Accuracy.BiasSize.PoissonGradientEveryFriction

/-!
# The Poisson equation of kinetic Langevin dynamics against three test functions (paper: `prop:two-sided`)

Let `gen φ = f - c` with `f` a function of the position and `Λ = Δ + s · ∇`. Under the reference law the transport is antisymmetric and
the refreshment is symmetric (`form`). The Poisson equation is tested with three functions:
* `low_id` (test function `u(x)`): `E_π [(f - c) u] = - E [∇_v φ · ∇u]`.
* `high_id` (test function `v · ∇u(x)`): `E [φ Λu] = - E [∇_v φ · (γ ∇u + ∇²u v)]`.
* `energy` (test function `φ`): `E [φ (f - c)] = - γ E |∇_v φ|²`.
The field `γ ∇u + ∇²u v` is `Kf γ u`, and `Kf_moment` is its second moment `γ² |∇u|² + |∇²u|²` over the velocity. The field `∇u(x)` is
written as the velocity gradient of the function `v · ∇u(x)`. The bounds that follow are in the module `DuoBound`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.DuoForm

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad GrowExpand
  HypoBoch HypoGrad ExplThird ExplNoise
open ChainGenerator (gauss_second gen)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {Cv γ : ℝ} {s : E → E}

section field

/-- The field `γ ∇u(x) + ∇²u(x) v`. -/
noncomputable def Kf (γ : ℝ) (u : E → ℝ) (z : E × E) : E :=
  γ • gv (fun z : E × E => fderiv ℝ u z.1 z.2) z + gx (fun z : E × E => fderiv ℝ u z.1 z.2) z

/-- The velocity gradient of `v · ∇u(x)` is `∇u(x)`. -/
theorem gvG_inner {u : E → ℝ} (cu : ContDiff ℝ ∞ u) (z : E × E) (w : E) :
    ⟪gv (fun z : E × E => fderiv ℝ u z.1 z.2) z, w⟫ = fderiv ℝ u z.1 w := by
  rw [gv_inner, (G_fd cu z (0, w)).2, map_zero]; simp

theorem gvG_norm {u : E → ℝ} (cu : ContDiff ℝ ∞ u) (z : E × E) :
    ‖gv (fun z : E × E => fderiv ℝ u z.1 z.2) z‖ ^ 2 = ‖fderiv ℝ u z.1‖ ^ 2 := by
  rw [gv_norm, ← norm_d]
  refine sum_congr rfl fun i _ => ?_
  rw [(G_fd cu z _).2, map_zero]; simp [dir]

theorem Kf_inner {u : E → ℝ} (cu : ContDiff ℝ ∞ u) (γ : ℝ) (z : E × E) (w : E) :
    ⟪Kf γ u z, w⟫ = γ * fderiv ℝ u z.1 w + fderiv ℝ (fderiv ℝ u) z.1 z.2 w := by
  rw [Kf, inner_add_left, real_inner_smul_left, gvG_inner cu, gx_inner, (G_fd cu z (w, 0)).2, map_zero, add_zero]
  congr 1
  exact (cu.contDiffAt.isSymmSndFDerivAt (by simp)).eq w z.2

theorem gvG_sc (Q : Quad V Cv) {u : E → ℝ} (t : Test V Γ fun z : E × E => u z.1) :
    SC V (gv fun z : E × E => fderiv ℝ u z.1 z.2) := SC_gv Q.nonneg (test_G Q t).1

theorem Kf_sc (Q : Quad V Cv) {u : E → ℝ} (t : Test V Γ fun z : E × E => u z.1) (γ : ℝ) : SC V (Kf γ u) :=
  ((gvG_sc Q t).smul γ).add (SC_gx Q.nonneg (test_G Q t).1)

/-- The Hessian as an operator. -/
theorem hess_op {u : E → ℝ} (cu : ContDiff ℝ ∞ u) (x : E) : ∃ A : E →L[ℝ] E,
    (∀ a w, ⟪A a, w⟫ = fderiv ℝ (fderiv ℝ u) x a w) ∧ (∀ a w, ⟪A a, w⟫ = ⟪a, A w⟫) ∧ trc A = OverStep.lap u x := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨B, hB⟩ : ∃ B, B = fderiv ℝ (fderiv ℝ u) x := ⟨_, rfl⟩
  have Bs : ∀ a w, B a w = B w a := fun a w => by rw [hB]; exact (cu.contDiffAt.isSymmSndFDerivAt (by simp)).eq a w
  obtain ⟨A, hA⟩ : ∃ A : E →L[ℝ] E, ∀ a w, ⟪A a, w⟫ = B a w := by
    refine ⟨∑ i, ((ContinuousLinearMap.apply ℝ ℝ (b i)).comp B).smulRight (b i), fun a w => ?_⟩
    rw [_root_.sum_apply, sum_inner]
    have := congrArg (B a) (b.sum_repr' w)
    rw [_root_.map_sum] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    simp [inner_smul_left, mul_comm]
  refine ⟨A, fun a w => by rw [hA, hB], fun a w => by rw [hA, real_inner_comm, hA, Bs], ?_⟩
  rw [trc, OverStep.lap]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm, hA, hB]

variable [MeasurableSpace E] [BorelSpace E]

/-- **The second moment of the field over the velocity.** The mixed term is odd. -/
theorem Kf_moment {u : E → ℝ} (cu : ContDiff ℝ ∞ u) (γ : ℝ) (x : E) :
    Integrable (fun v => ‖Kf γ u (x, v)‖ ^ 2) (stdGaussian E) ∧
      ∫ v, ‖Kf γ u (x, v)‖ ^ 2 ∂stdGaussian E = γ ^ 2 * ‖fderiv ℝ u x‖ ^ 2 + hs2 u x := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨L, hL⟩ : ∃ L : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ, ∀ i v, L i v = fderiv ℝ (fderiv ℝ u) x v (b i) :=
    ⟨fun i => (ContinuousLinearMap.apply ℝ ℝ (b i)).comp (fderiv ℝ (fderiv ℝ u) x), fun i v => rfl⟩
  have k1 : ∀ i, Integrable (fun v => L i v) (stdGaussian E) := fun i =>
    (L i).integrable_comp ((IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable (by norm_num))
  have k2 : ∀ i, Integrable (fun v => L i v ^ 2) (stdGaussian E) ∧
      ∫ v, L i v ^ 2 ∂stdGaussian E = ∑ j, dir (b j) (dir (b i) u) x ^ 2 := fun i => by
    obtain ⟨a, c⟩ := gauss_second ((L i).smulRight (L i))
    simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul, ← pow_two] at a c
    refine ⟨a, c.trans (sum_congr rfl fun j _ => ?_)⟩
    rw [hL, second_dir cu]
  have e : ∀ v, ‖Kf γ u (x, v)‖ ^ 2 =
      ∑ i, (γ ^ 2 * dir (b i) u x ^ 2 + (2 * γ * dir (b i) u x * L i v + L i v ^ 2)) := fun v => by
    rw [← b.sum_sq_norm_inner_right]
    refine sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, real_inner_comm, Kf_inner cu, hL, dir]; ring
  have j : ∀ i, Integrable (fun v => γ ^ 2 * dir (b i) u x ^ 2 + (2 * γ * dir (b i) u x * L i v + L i v ^ 2)) (stdGaussian E) :=
    fun i => (integrable_const _).add (((k1 i).const_mul _).add (k2 i).1)
  simp only [e]
  refine ⟨integrable_finsetSum _ fun i _ => j i, ?_⟩
  rw [integral_finsetSum _ fun i _ => j i, ← norm_d, hs2, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  refine (integral_add (integrable_const _) (((k1 i).const_mul _).add (k2 i).1)).trans ?_
  rw [integral_add' ((k1 i).const_mul _) (k2 i).1]
  simp only [integral_const_mul, lin_mean, (k2 i).2]
  simp [b]

end field

section tests
variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

omit [MeasurableSpace E] [BorelSpace E] in
theorem gv_add {φ G : E × E → ℝ} (h : Differentiable ℝ φ) (hG : Differentiable ℝ G) (z : E × E) :
    gv (fun y => φ y + G y) z = gv φ z + gv G z := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_add_left, gv_inner, gv_inner, gv_inner, fderiv_fun_add h.differentiableAt hG.differentiableAt]; rfl

/-- **The form of the generator.** The transport is antisymmetric under the reference law and the refreshment is symmetric. -/
theorem form (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    {φ G : E × E → ℝ} (h : Test V Γ φ) (tG : Test V Γ G) (γ : ℝ) :
    ∫ z, φ z * gen s γ G z ∂pr.prod (stdGaussian E) + ∫ z, G z * gen s γ φ z ∂pr.prod (stdGaussian E) +
      2 * γ * ∫ z, ⟪gv φ z, gv G z⟫ ∂pr.prod (stdGaussian E) = 0 := by
  have V0 := Q.nonneg
  have sφ := (test_gen Q scs ps h γ).1
  have sG := (test_gen Q scs ps tG γ).1
  have tp : Test V Γ fun z => φ z + G z := (TS V0 Γ).add_mem h tG
  have m1 := mean_gen Q P scs (test_sq V0 tp) γ
  have m2 := mean_gen Q P scs (test_sq V0 h) γ
  have m3 := mean_gen Q P scs (test_sq V0 tG) γ
  have i1 := P.int _ (test_gen Q scs ps (test_sq V0 tp) γ).1
  have i2 := P.int _ (test_gen Q scs ps (test_sq V0 h) γ).1
  have i3 := P.int _ (test_gen Q scs ps (test_sq V0 tG) γ).1
  have pt : ∀ z, gen s γ (fun y => (φ y + G y) ^ 2) z - gen s γ (fun y => φ y ^ 2) z - gen s γ (fun y => G y ^ 2) z =
      2 * (φ z * gen s γ G z + G z * gen s γ φ z + 2 * γ * ⟪gv φ z, gv G z⟫) := fun z => by
    have q : ∀ w : E × E → ℝ, ∑ i, dir (0, stdOrthonormalBasis ℝ E i) w z ^ 2 = ‖gv w z‖ ^ 2 := fun w => (gv_norm w z).symm
    rw [gen_sq Q tp.1, gen_sq Q h.1, gen_sq Q tG.1, gen_add Q h.1 tG.1, q, q, q,
      gv_add (h.1.1.differentiable (by simp)) (tG.1.1.differentiable (by simp)), norm_add_sq_real]
    ring
  have j1 : Integrable (fun z => φ z * gen s γ G z) (pr.prod (stdGaussian E)) := P.int _ (SC_mul V0 h.1 sG)
  have j2 : Integrable (fun z => G z * gen s γ φ z) (pr.prod (stdGaussian E)) := P.int _ (SC_mul V0 tG.1 sφ)
  have j3 : Integrable (fun z => ⟪gv φ z, gv G z⟫) (pr.prod (stdGaussian E)) :=
    P.int _ (SC_inner V0 (SC_gv V0 h.1) (SC_gv V0 tG.1))
  have k := integral_sub (i1.sub i2) i3
  rw [integral_sub' i1 i2, m1, m2, m3] at k
  simp only [Pi.sub_apply, pt] at k
  have k2 : ∫ z, (φ z * gen s γ G z + G z * gen s γ φ z + 2 * γ * ⟪gv φ z, gv G z⟫) ∂pr.prod (stdGaussian E) =
      ∫ z, φ z * gen s γ G z ∂pr.prod (stdGaussian E) + ∫ z, G z * gen s γ φ z ∂pr.prod (stdGaussian E) +
      2 * γ * ∫ z, ⟪gv φ z, gv G z⟫ ∂pr.prod (stdGaussian E) := by
    refine (integral_add (j1.add j2) (j3.const_mul (2 * γ))).trans ?_
    rw [integral_add' j1 j2, integral_const_mul]
  rw [integral_const_mul, k2] at k
  linarith

/-- Integration by parts in the velocity along `∇u(x)`. -/
theorem vel_grad (Q : Quad V Cv) (P : Prd V Γ s pr) {φ : E × E → ℝ} (h : Test V Γ φ) {u : E → ℝ}
    (t : Test V Γ fun z : E × E => u z.1) :
    ∫ z, φ z * fderiv ℝ u z.1 z.2 ∂pr.prod (stdGaussian E) =
      ∫ z, ⟪gv φ z, gv (fun z : E × E => fderiv ℝ u z.1 z.2) z⟫ ∂pr.prod (stdGaussian E) := by
  have := P.prob
  have V0 := Q.nonneg
  have cu := smooth_of t.1
  have j3 := P.int _ (SC_inner V0 (SC_gv V0 h.1) (gvG_sc Q t))
  have j4 : Integrable (fun z => φ z * fderiv ℝ u z.1 z.2) (pr.prod (stdGaussian E)) := P.int _ (SC_mul V0 h.1 (test_G Q t).1)
  rw [integral_prod _ j3, integral_prod _ j4]
  refine integral_congr_ae (.of_forall fun x => ?_)
  obtain ⟨g, hg⟩ := riesz (fderiv ℝ u x)
  obtain ⟨-, -, k⟩ := vel_ibp Q h.1 x g
  refine Eq.trans (integral_congr_ae (.of_forall fun v => ?_)) (k.trans (integral_congr_ae (.of_forall fun v => ?_)))
  · simp only [hg]; ring
  · change dir (0, g) φ (x, v) = ⟪gv φ (x, v), _⟫
    rw [real_inner_comm, gvG_inner cu, dir, ← gv_inner, ← hg]

/-- Integration by parts in the velocity along `∇²u(x) v`. -/
theorem vel_hess (Q : Quad V Cv) (P : Prd V Γ s pr) {φ : E × E → ℝ} (h : Test V Γ φ) {u : E → ℝ}
    (t : Test V Γ fun z : E × E => u z.1) :
    ∫ z, φ z * (fderiv ℝ (fderiv ℝ u) z.1 z.2 z.2 - OverStep.lap u z.1) ∂pr.prod (stdGaussian E) =
      ∫ z, ⟪gv φ z, Kf 0 u z⟫ ∂pr.prod (stdGaussian E) := by
  have := P.prob
  have V0 := Q.nonneg
  have cu := smooth_of t.1
  have j3 := P.int _ (SC_inner V0 (SC_gv V0 h.1) (Kf_sc Q t 0))
  have sT := Th_sc Q t 0
  have j4 : Integrable (fun z => φ z * (fderiv ℝ (fderiv ℝ u) z.1 z.2 z.2 - OverStep.lap u z.1)) (pr.prod (stdGaussian E)) := by
    refine (P.int _ (SC_mul V0 h.1 sT)).congr (.of_forall fun z => ?_)
    simp [Th]
  rw [integral_prod _ j3, integral_prod _ j4]
  refine integral_congr_ae (.of_forall fun x => ?_)
  obtain ⟨A, a1, -, a3⟩ := hess_op cu x
  obtain ⟨-, -, k⟩ := lin_ibp (.of_quad Q) h.1 x A
  refine Eq.trans (integral_congr_ae (.of_forall fun v => ?_)) (k.symm.trans (integral_congr_ae (.of_forall fun v => ?_)))
  · have a4 : ⟪v, A v⟫ = fderiv ℝ (fderiv ℝ u) x v v := by rw [real_inner_comm, a1]
    simp only [a3, a4]; ring
  · change fderiv ℝ φ (x, v) (0, A v) = ⟪gv φ (x, v), Kf 0 u (x, v)⟫
    rw [← gv_inner, real_inner_comm, a1, real_inner_comm, Kf_inner cu]; ring

variable {φ : E × E → ℝ} {f u : E → ℝ} {c : ℝ}

/-- The generator against a function `u(x)`, for every `φ` in the class. The refreshment does not contribute. -/
theorem low_form (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (h : Test V Γ φ) (t : Test V Γ fun z : E × E => u z.1) (γ : ℝ) :
    ∫ z, u z.1 * gen s γ φ z ∂pr.prod (stdGaussian E) =
      -∫ z, ⟪gv φ z, gv (fun z : E × E => fderiv ℝ u z.1 z.2) z⟫ ∂pr.prod (stdGaussian E) := by
  have V0 := Q.nonneg
  have cu := smooth_of t.1
  have g0 : ∀ z, gv (fun z : E × E => u z.1) z = 0 := fun z => by
    refine ext_inner_right ℝ fun w => ?_
    rw [gv_inner, (pos_fd (diff_of t.1) z).fderiv]; simp
  have l0 : ∀ z, lap (fun z : E × E => u z.1) z = 0 := fun z => sum_eq_zero fun i _ => by
    have : dir (0, stdOrthonormalBasis ℝ E i) (fun z : E × E => u z.1) = fun _ => 0 := funext fun y => by
      rw [dir, (pos_fd (diff_of t.1) y).fderiv]; simp
    rw [this]; simp [dir]
  have gu : ∀ z, gen s γ (fun z : E × E => u z.1) z = fderiv ℝ u z.1 z.2 := fun z => by
    rw [gen_eq V0 t.1, l0, along, (pos_fd (diff_of t.1) z).fderiv, Yg]; simp
  have k := form Q P scs ps h t γ
  simp only [gu, g0, inner_zero_right, integral_zero, mul_zero, add_zero] at k
  rw [vel_grad Q P h t] at k
  linarith

/-- **Test function `u(x)`.** `E_π [(f - c) u] = - E [∇_v φ · ∇u]`. -/
theorem low_id (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (h : Test V Γ φ) (e : ∀ z, gen s γ φ z = f z.1 - c) (t : Test V Γ fun z : E × E => u z.1) :
    ∫ x, (f x - c) * u x ∂pr = -∫ z, ⟪gv φ z, gv (fun z : E × E => fderiv ℝ u z.1 z.2) z⟫ ∂pr.prod (stdGaussian E) := by
  have k := low_form Q P scs ps h t γ
  simp only [e] at k
  rw [mean_fst P fun x => u x * (f x - c)] at k
  simp only [mul_comm (f _ - c)]
  exact k

/-- **Test function `v · ∇u(x)`.** `E [φ Λu] = - E [∇_v φ · (γ ∇u + ∇²u v)]`. -/
theorem high_id (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (h : Test V Γ φ) (e : ∀ z, gen s γ φ z = f z.1 - c) (t : Test V Γ fun z : E × E => u z.1) :
    ∫ z, φ z * OverStep.gen s u z.1 ∂pr.prod (stdGaussian E) = -∫ z, ⟪gv φ z, Kf γ u z⟫ ∂pr.prod (stdGaussian E) := by
  have := P.prob
  have V0 := Q.nonneg
  have k := form Q P scs ps h (test_G Q t) γ
  have z2 : ∫ z, fderiv ℝ u z.1 z.2 * gen s γ φ z ∂pr.prod (stdGaussian E) = 0 := by
    rw [integral_prod _ (P.int _ (SC_mul V0 (test_G Q t).1 (test_gen Q scs ps h γ).1))]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    simp only [e]
    rw [integral_mul_const, lin_mean, zero_mul]; rfl
  have sT := Th_sc Q t 0
  have i1 : Integrable (fun z => φ z * (fderiv ℝ (fderiv ℝ u) z.1 z.2 z.2 - OverStep.lap u z.1)) (pr.prod (stdGaussian E)) := by
    refine (P.int _ (SC_mul V0 h.1 sT)).congr (.of_forall fun z => ?_)
    simp [Th]
  have i2 : Integrable (fun z : E × E => φ z * OverStep.gen s u z.1) (pr.prod (stdGaussian E)) :=
    P.int _ (SC_mul V0 h.1 (test_L Q scs ps t).1)
  have i3 : Integrable (fun z => φ z * fderiv ℝ u z.1 z.2) (pr.prod (stdGaussian E)) := P.int _ (SC_mul V0 h.1 (test_G Q t).1)
  have pt : ∀ z, φ z * gen s γ (fun z : E × E => fderiv ℝ u z.1 z.2) z =
      φ z * (fderiv ℝ (fderiv ℝ u) z.1 z.2 z.2 - OverStep.lap u z.1) + φ z * OverStep.gen s u z.1 -
        γ * (φ z * fderiv ℝ u z.1 z.2) := fun z => by rw [gen_G Q t, OverStep.gen]; ring
  have i4 := P.int _ (SC_inner V0 (SC_gv V0 h.1) (Kf_sc Q t 0))
  have i5 := P.int _ (SC_inner V0 (SC_gv V0 h.1) (gvG_sc Q t))
  have sp : ∀ z, ⟪gv φ z, Kf γ u z⟫ = ⟪gv φ z, Kf 0 u z⟫ + γ * ⟪gv φ z, gv (fun z : E × E => fderiv ℝ u z.1 z.2) z⟫ := fun z => by
    simp only [Kf, zero_smul, zero_add, inner_add_right, real_inner_smul_right]; ring
  have i12 : Integrable (fun z => φ z * (fderiv ℝ (fderiv ℝ u) z.1 z.2 z.2 - OverStep.lap u z.1) + φ z * OverStep.gen s u z.1)
    (pr.prod (stdGaussian E)) := i1.add i2
  simp only [pt] at k
  rw [integral_sub i12 (i3.const_mul γ), integral_add i1 i2, integral_const_mul, z2, vel_hess Q P h t, vel_grad Q P h t] at k
  simp only [sp]
  rw [integral_add i4 (i5.const_mul γ), integral_const_mul]
  linarith

/-- **Test function `φ`.** `E [φ (f - c)] = - γ E |∇_v φ|²`. -/
theorem energy (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (h : Test V Γ φ) (e : ∀ z, gen s γ φ z = f z.1 - c) :
    ∫ z, φ z * (f z.1 - c) ∂pr.prod (stdGaussian E) = -(γ * ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) := by
  have k := form Q P scs ps h h γ
  simp only [e, real_inner_self_eq_norm_sq] at k
  linarith

end tests

end RTS.DuoForm
