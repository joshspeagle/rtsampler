import RTS.Accuracy.TwoSided.FrictionMatrixDynamics
import RTS.Accuracy.TwoSided.TwoSidedGaussian

/-!
# The two-sided bound for a friction matrix that depends on the position (paper: `prop:two-sided`)

The friction `G(x)` is a symmetric nonnegative matrix, `Gi(x)` is its inverse, and `φ` solves `genM s G φ = f - c`. With this friction
the leading term of the squared error of an average over the time `T` is `2 E [∇_v φ · G ∇_v φ] / T`.
Let `w` solve the elliptic equation `∇ · X + s · X = f - c` for the field `X = G⁻¹ ∇w`.
* `matrix_split`: `E [∇_v φ · G ∇_v φ] = E_π [X · G X] + E [(∇_v φ - X) · G (∇_v φ - X)]`.
* `matrix_low`: `E_π [X · G X] ≤ E [∇_v φ · G ∇_v φ]`, and the left side is `E_π [∇w · G⁻¹ ∇w]`.
* `matrix_high`: `E [∇_v φ · G ∇_v φ] ≤ E_π [X · G X] + E_π [tr (DXᵀ G⁻¹ DX)]`.
* `matrix_gauss`: on `N(0, I / m)` with a linear `f` and a constant matrix all hypotheses hold, and both bounds are equalities.
For `G = γ I` and `w = γ ψ` one has `X = ∇ψ`, and the bounds are `γ` times those of `DuoBound.two_sided`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.DuoFric

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad GrowExpand
  HypoBoch HypoGrad ExplThird ExplNoise DuoForm DuoMatrix
open ChainGenerator (gauss_second gen)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {V : E × E → ℝ} {Γ : Set E} {Cv : ℝ} {s : E → E} {G Gi : E → E →L[ℝ] E} {pr : Measure E} {φ : E × E → ℝ} {f w : E → ℝ} {c : ℝ}
  {X : E → E}

/-- The cross term. `E [∇_v φ · G X] = E_π [X · G X]` when `G X = ∇w` and `∇ · X + s · X = f - c`. -/
theorem cross (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (sG : SC V fun z : E × E => G z.1) (h : Test V Γ φ) (e : ∀ z, genM s G φ z = f z.1 - c) (tf : SC V fun z : E × E => f z.1)
    (sX : SC V fun z : E × E => X z.1) (pX : ∀ g ∈ Γ, ∀ x, X (x + g) = X x) (t : Test V Γ fun z : E × E => w z.1)
    (hX : ∀ x a, ⟪a, G x (X x)⟫ = fderiv ℝ w x a) (l : ∀ x, pdiv s X x = f x - c) :
    ∫ z, ⟪gv φ z, G z.1 (X z.1)⟫ ∂pr.prod (stdGaussian E) = ∫ x, ⟪X x, G x (X x)⟫ ∂pr := by
  have a := genM_test Q P scs ps sG h e tf t
  have b := div_ibp Q P scs ps sX pX t
  simp only [l, ← hX, mul_comm (w _)] at a b
  linarith

/-- **The excess over the lower bound** is `E [(∇_v φ - X) · G (∇_v φ - X)]`. -/
theorem matrix_split (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (sG : SC V fun z : E × E => G z.1) (sym : ∀ x a b, ⟪a, G x b⟫ = ⟪b, G x a⟫) (h : Test V Γ φ)
    (e : ∀ z, genM s G φ z = f z.1 - c) (tf : SC V fun z : E × E => f z.1) (sX : SC V fun z : E × E => X z.1)
    (pX : ∀ g ∈ Γ, ∀ x, X (x + g) = X x) (t : Test V Γ fun z : E × E => w z.1) (hX : ∀ x a, ⟪a, G x (X x)⟫ = fderiv ℝ w x a)
    (l : ∀ x, pdiv s X x = f x - c) :
    ∫ z, ⟪gv φ z, G z.1 (gv φ z)⟫ ∂pr.prod (stdGaussian E) = ∫ x, ⟪X x, G x (X x)⟫ ∂pr +
      ∫ z, ⟪gv φ z - X z.1, G z.1 (gv φ z - X z.1)⟫ ∂pr.prod (stdGaussian E) := by
  have V0 := Q.nonneg
  have sv := SC_gv V0 h.1
  have i1 : Integrable (fun z => ⟪gv φ z, G z.1 (gv φ z)⟫) (pr.prod (stdGaussian E)) := P.int _ (SC_inner V0 sv (SC.app sG sv))
  have i2 : Integrable (fun z => ⟪gv φ z, G z.1 (X z.1)⟫) (pr.prod (stdGaussian E)) := P.int _ (SC_inner V0 sv (SC.app sG sX))
  have i3 : Integrable (fun z : E × E => ⟪X z.1, G z.1 (X z.1)⟫) (pr.prod (stdGaussian E)) := P.int _ (SC_inner V0 sX (SC.app sG sX))
  have r : ∀ z, ⟪gv φ z - X z.1, G z.1 (gv φ z - X z.1)⟫ =
      ⟪gv φ z, G z.1 (gv φ z)⟫ - 2 * ⟪gv φ z, G z.1 (X z.1)⟫ + ⟪X z.1, G z.1 (X z.1)⟫ := fun z => by
    simp only [map_sub, inner_sub_left, inner_sub_right]
    rw [sym z.1 (X z.1) (gv φ z)]; ring
  have i4 : Integrable (fun z => ⟪gv φ z, G z.1 (gv φ z)⟫ - 2 * ⟪gv φ z, G z.1 (X z.1)⟫) (pr.prod (stdGaussian E)) :=
    i1.sub (i2.const_mul 2)
  simp only [r]
  rw [integral_add i4 i3, integral_sub i1 (i2.const_mul 2), integral_const_mul, cross Q P scs ps sG h e tf sX pX t hX l,
    mean_fst P fun x => ⟪X x, G x (X x)⟫]
  ring

/-- **The lower bound for a friction matrix.** With the inverse `Gi` of `G` and the field `X = Gi ∇w` the left side is
`E_π [∇w · Gi ∇w]`. -/
theorem matrix_low (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (sG : SC V fun z : E × E => G z.1) (sym : ∀ x a b, ⟪a, G x b⟫ = ⟪b, G x a⟫) (pos : ∀ x a, 0 ≤ ⟪a, G x a⟫) (h : Test V Γ φ)
    (e : ∀ z, genM s G φ z = f z.1 - c) (tf : SC V fun z : E × E => f z.1) (sX : SC V fun z : E × E => X z.1)
    (pX : ∀ g ∈ Γ, ∀ x, X (x + g) = X x) (t : Test V Γ fun z : E × E => w z.1) (hX : ∀ x a, ⟪a, G x (X x)⟫ = fderiv ℝ w x a)
    (l : ∀ x, pdiv s X x = f x - c) :
    ∫ x, ⟪X x, G x (X x)⟫ ∂pr = ∫ x, fderiv ℝ w x (X x) ∂pr ∧
      ∫ x, ⟪X x, G x (X x)⟫ ∂pr ≤ ∫ z, ⟪gv φ z, G z.1 (gv φ z)⟫ ∂pr.prod (stdGaussian E) := by
  refine ⟨by simp only [hX], ?_⟩
  rw [matrix_split Q P scs ps sG sym h e tf sX pX t hX l]
  have : 0 ≤ ∫ z, ⟪gv φ z - X z.1, G z.1 (gv φ z - X z.1)⟫ ∂pr.prod (stdGaussian E) := integral_nonneg fun z => pos _ _
  linarith

/-- **The upper bound for a friction matrix.** It holds for every field `X(x)` with `∇ · X + s · X = f - c`. -/
theorem matrix_high (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (sG : SC V fun z : E × E => G z.1) (sGi : SC V fun z : E × E => Gi z.1) (sym : ∀ x a b, ⟪a, G x b⟫ = ⟪b, G x a⟫)
    (pos : ∀ x a, 0 ≤ ⟪a, G x a⟫) (inv : ∀ x a, G x (Gi x a) = a) (h : Test V Γ φ)
    (e : ∀ z, genM s G φ z = f z.1 - c) (tf : SC V fun z : E × E => f z.1) (sX : SC V fun z : E × E => X z.1)
    (pX : ∀ g ∈ Γ, ∀ x, X (x + g) = X x) (l : ∀ x, pdiv s X x = f x - c) :
    ∫ z, ⟪gv φ z, G z.1 (gv φ z)⟫ ∂pr.prod (stdGaussian E) ≤ ∫ x, ⟪X x, G x (X x)⟫ ∂pr +
      ∫ x, ∑ i, ⟪fderiv ℝ X x (stdOrthonormalBasis ℝ E i), Gi x (fderiv ℝ X x (stdOrthonormalBasis ℝ E i))⟫ ∂pr := by
  have := P.prob
  have V0 := Q.nonneg
  have sv := SC_gv V0 h.1
  have cX := field_smooth sX
  have sD : SC V fun z : E × E => fderiv ℝ X z.1 := ExplFull.SC_pos V0 sX (cX.differentiable (by simp))
  have sDv : SC V fun z : E × E => fderiv ℝ X z.1 z.2 := SC.app sD (SC_snd Q)
  -- the energy is the pairing with the field `G X + DX v`
  have a := genM_energy Q P scs ps sG h e tf
  have b := genM_field Q P scs ps sG h e tf sX pX
  simp only [l] at b
  have i1 : Integrable (fun z => ⟪gv φ z, G z.1 (gv φ z)⟫) (pr.prod (stdGaussian E)) := P.int _ (SC_inner V0 sv (SC.app sG sv))
  have i2 : Integrable (fun z => ⟪gv φ z, G z.1 (X z.1) + fderiv ℝ X z.1 z.2⟫) (pr.prod (stdGaussian E)) :=
    P.int _ (SC_inner V0 sv ((SC.app sG sX).add sDv))
  have i3 : Integrable (fun z : E × E => ⟪X z.1, G z.1 (X z.1)⟫) (pr.prod (stdGaussian E)) := P.int _ (SC_inner V0 sX (SC.app sG sX))
  have i4 : Integrable (fun z : E × E => ⟪X z.1, fderiv ℝ X z.1 z.2⟫) (pr.prod (stdGaussian E)) := P.int _ (SC_inner V0 sX sDv)
  have i5 : Integrable (fun z : E × E => ⟪fderiv ℝ X z.1 z.2, Gi z.1 (fderiv ℝ X z.1 z.2)⟫) (pr.prod (stdGaussian E)) :=
    P.int _ (SC_inner V0 sDv (SC.app sGi sDv))
  -- the square is nonnegative
  have r : ∀ z : E × E, 0 ≤ ⟪gv φ z, G z.1 (gv φ z)⟫ - 2 * ⟪gv φ z, G z.1 (X z.1) + fderiv ℝ X z.1 z.2⟫ +
      (⟪X z.1, G z.1 (X z.1)⟫ + 2 * ⟪X z.1, fderiv ℝ X z.1 z.2⟫ + ⟪fderiv ℝ X z.1 z.2, Gi z.1 (fderiv ℝ X z.1 z.2)⟫) := fun z => by
    have k := pos z.1 (gv φ z - (X z.1 + Gi z.1 (fderiv ℝ X z.1 z.2)))
    simp only [map_sub, map_add, inv, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right] at k ⊢
    rw [sym z.1 (X z.1) (gv φ z), sym z.1 (Gi z.1 _) (gv φ z), sym z.1 (Gi z.1 _) (X z.1), inv,
      real_inner_comm (fderiv ℝ X z.1 z.2) (Gi z.1 _)] at k
    linarith
  -- the averages over the velocity
  have m1 : ∫ z : E × E, ⟪X z.1, fderiv ℝ X z.1 z.2⟫ ∂pr.prod (stdGaussian E) = 0 := by
    rw [integral_prod _ i4]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    have := lin_mean ((innerSL ℝ (X x)).comp (fderiv ℝ X x))
    simpa using this
  have m2 : ∫ z : E × E, ⟪fderiv ℝ X z.1 z.2, Gi z.1 (fderiv ℝ X z.1 z.2)⟫ ∂pr.prod (stdGaussian E) =
      ∫ x, ∑ i, ⟪fderiv ℝ X x (stdOrthonormalBasis ℝ E i), Gi x (fderiv ℝ X x (stdOrthonormalBasis ℝ E i))⟫ ∂pr := by
    rw [integral_prod _ i5]
    refine integral_congr_ae (.of_forall fun x => ?_)
    obtain ⟨-, k⟩ := gauss_second (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)).bilinearComp (fderiv ℝ X x) ((Gi x).comp (fderiv ℝ X x)))
    simpa only [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, ContinuousLinearMap.comp_apply] using k
  have i34 : Integrable (fun z : E × E => ⟪X z.1, G z.1 (X z.1)⟫ + 2 * ⟪X z.1, fderiv ℝ X z.1 z.2⟫) (pr.prod (stdGaussian E)) :=
    i3.add (i4.const_mul 2)
  have i345 : Integrable (fun z : E × E => ⟪X z.1, G z.1 (X z.1)⟫ + 2 * ⟪X z.1, fderiv ℝ X z.1 z.2⟫ +
      ⟪fderiv ℝ X z.1 z.2, Gi z.1 (fderiv ℝ X z.1 z.2)⟫) (pr.prod (stdGaussian E)) := i34.add i5
  have i12 : Integrable (fun z => ⟪gv φ z, G z.1 (gv φ z)⟫ - 2 * ⟪gv φ z, G z.1 (X z.1) + fderiv ℝ X z.1 z.2⟫)
      (pr.prod (stdGaussian E)) := i1.sub (i2.const_mul 2)
  have k := integral_nonneg (μ := pr.prod (stdGaussian E)) r
  rw [integral_add i12 i345, integral_sub i1 (i2.const_mul 2), integral_const_mul, integral_add i34 i5, integral_add i3 (i4.const_mul 2),
    integral_const_mul, m1, m2, mean_fst P fun x => ⟪X x, G x (X x)⟫] at k
  linarith

/-- **An example in which all hypotheses hold and both bounds are equalities.** The target is `N(0, I / m)`, `f(x) = ⟨e, x⟩`, and the
friction is any constant symmetric matrix `G`. The functions `φ(x, v) = - (⟨G e, x⟩ + ⟨e, v⟩) / m` and `w(x) = - ⟨G e, x⟩ / m` solve
the two equations, the field `X = - e / m` is constant, and all three quantities are `⟨e, G e⟩ / m²`. -/
theorem matrix_gauss {m : ℝ} (m0 : 0 < m) (G : E →L[ℝ] E) (sym : ∀ a b, ⟪a, G b⟫ = ⟪b, G a⟫) (e : E) :
    ∃ (φ : E × E → ℝ) (w : E → ℝ) (X : E → E), Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧
      (∀ z, genM (fun x : E => -(m • x)) (fun _ => G) φ z = ⟪e, z.1⟫) ∧ Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => w z.1) ∧
      (∀ x a, ⟪a, G (X x)⟫ = fderiv ℝ w x a) ∧ (∀ x, pdiv (fun x : E => -(m • x)) X x = ⟪e, x⟫) ∧ (∀ x, fderiv ℝ X x = 0) ∧
      ∫ x, ⟪X x, G (X x)⟫ ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) = ⟪e, G e⟫ / m ^ 2 ∧
      ∫ z, ⟪gv φ z, G (gv φ z)⟫ ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) = ⟪e, G e⟫ / m ^ 2 := by
  have := (DuoSpace.setting (HypoEq.gauss_target (E := E) m0)).1.prob
  have V0 := (ExplSize.quadN (E := E)).nonneg
  have sx : ∀ a : E, SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ⟪a, z.1⟫ := fun a => (ExplSize.mean_fn a).1.1
  have sv : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ⟪e, z.2⟫ := SC_inner V0 (SC.const V0 e) (SC_snd ExplSize.quadN)
  have d : ∀ c z : E × E, dir c (fun z : E × E => -(1 / m) * ⟪G e, z.1⟫ + -(1 / m) * ⟪e, z.2⟫) z =
      -(1 / m) * ⟪G e, c.1⟫ + -(1 / m) * ⟪e, c.2⟫ := fun c z => by
    have T : HasFDerivAt (fun z : E × E => ⟪G e, z.1⟫) ((innerSL ℝ (G e)).comp (ContinuousLinearMap.fst ℝ E E)) z :=
      ((innerSL ℝ (G e)).comp (ContinuousLinearMap.fst ℝ E E)).hasFDerivAt
    have W : HasFDerivAt (fun z : E × E => ⟪e, z.2⟫) ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)) z :=
      ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt
    have k : HasFDerivAt (fun z : E × E => -(1 / m) * ⟪G e, z.1⟫ + -(1 / m) * ⟪e, z.2⟫) _ z :=
      (T.const_mul (-(1 / m))).add (W.const_mul (-(1 / m)))
    rw [dir, k.fderiv]; simp
  have g : ∀ z, gv (fun z : E × E => -(1 / m) * ⟪G e, z.1⟫ + -(1 / m) * ⟪e, z.2⟫) z = -(1 / m) • e := fun z => by
    refine ext_inner_right ℝ fun a => ?_
    have := d (0, a) z
    rw [dir] at this
    rw [gv_inner, this, real_inner_smul_left]; simp
  have q : ⟪-(1 / m) • e, G (-(1 / m) • e)⟫ = ⟪e, G e⟫ / m ^ 2 := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]; field_simp
  have dw : ∀ x a, fderiv ℝ (fun x : E => -(1 / m) * ⟪G e, x⟫) x a = -(1 / m) * ⟪G e, a⟫ := fun x a => DuoGauss.one_dir _ _ a x
  refine ⟨fun z => -(1 / m) * ⟪G e, z.1⟫ + -(1 / m) * ⟪e, z.2⟫, fun x => -(1 / m) * ⟪G e, x⟫, fun _ => -(1 / m) • e,
    ⟨((sx (G e)).smul (-(1 / m))).add (sv.smul (-(1 / m))), fun g hg z => by rw [Set.mem_singleton_iff.mp hg]; simp⟩, fun z => ?_,
    ⟨(sx (G e)).smul (-(1 / m)), fun g hg z => by rw [Set.mem_singleton_iff.mp hg]; simp⟩, fun x a => ?_, fun x => ?_,
    fun x => by simp, ?_, ?_⟩
  · have a1 : ∀ c, dir c (fun z : E × E => -(1 / m) * ⟪G e, z.1⟫ + -(1 / m) * ⟪e, z.2⟫) = fun _ =>
        -(1 / m) * ⟪G e, c.1⟫ + -(1 / m) * ⟪e, c.2⟫ := fun c => funext fun z => d c z
    have a2 := d (z.2, -(m • z.1)) z
    have a3 := d (0, G z.2) z
    rw [dir] at a2 a3
    rw [genM, refM, a2, a3]
    simp only [a1]
    have a4 : ⟪G e, z.2⟫ = ⟪e, G z.2⟫ := by rw [real_inner_comm, sym]
    simp only [dir, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, sum_const_zero, inner_zero_right, mul_zero,
      zero_add, inner_neg_right, real_inner_smul_right, a4]
    field_simp; ring
  · rw [dw, map_smul, real_inner_smul_right, real_inner_comm]
  · simp only [pdiv, trc, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, inner_zero_right, sum_const_zero, zero_add, inner_neg_left,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm]; field_simp
  · simp only [q]; simp
  · simp only [g, q]; simp

end RTS.DuoFric
