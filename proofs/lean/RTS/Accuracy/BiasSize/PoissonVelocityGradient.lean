import RTS.Directional.MiniBatchBias.MiniBatchOnePoisson

/-!
# The gradients of a function and the mean of the generator (paper: `prop:bias-size`)

`gv φ` is the gradient `∇_v φ` in the velocity and `gx φ` the gradient `∇_x φ` in the position. If `φ` is in the class `Test`, then `gen φ`
is in the class (`test_gen`), and the mean of `gen φ` under the reference law is zero (`mean_gen`).
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.ExplGrad

open DerivNorm ChainPoisson ChainGenerator StepExpansion CurveTaylor RandomStep GaussIBP StepBias KineticRefresh
  RefreshExpansion StepSplitting SplitStep BiasTerm BiasFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {Cv γ : ℝ}

section calculus

theorem SC_mul (hV : ∀ z, 0 ≤ V z) {f g : E × E → ℝ} (hf : SC V f) (hg : SC V g) : SC V fun z => f z * g z := by
  have a : SC V fun z => ContinuousLinearMap.mul ℝ ℝ (f z) := SC.clm hV _ hf
  exact StepSplitting.SC.app a hg

theorem test_dir (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : Test V Γ φ) (c : E × E) : Test V Γ (dir c φ) :=
  ⟨SC_dir hV c h.1, along_inv h.2 (X := fun _ => c) fun _ _ _ => rfl⟩

theorem test_sq (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : Test V Γ φ) : Test V Γ fun z => φ z ^ 2 := by
  refine ⟨?_, fun g hg z => by simp only [h.2 g hg z]⟩
  simp only [pow_two]; exact SC_mul hV h.1 h.1

/-- The commutator of a constant direction and a field. -/
theorem dir_along {φ : E × E → ℝ} {Y : E × E → E × E} (hφ : SC V φ) (hY : SC V Y) (c z : E × E) :
    dir c (along Y φ) z = along Y (dir c φ) z + fderiv ℝ φ z (fderiv ℝ Y z c) := by
  have h1 := fderiv_along hφ.1 hY.1 z c
  have h2 := fderiv_along (Y := fun _ : E × E => c) hφ.1 contDiff_const z (Y z)
  have sy := (hφ.1.contDiffAt (x := z)).isSymmSndFDerivAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ φ y (Y y)) z c = fderiv ℝ (fun y => fderiv ℝ φ y c) z (Y z) + _
  rw [h1, h2, sy.eq c (Y z)]
  simp

variable {s : E → E}

/-- The field of the generator. -/
noncomputable def Yg (s : E → E) (γ : ℝ) (z : E × E) : E × E := (z.2, s z.1 - γ • z.2)

theorem gen_eq (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) (s : E → E) (γ : ℝ) (z : E × E) :
    gen s γ φ z = along (Yg s γ) φ z + γ * lap φ z := by
  have l : lap φ z = lapV φ z := by
    refine sum_congr rfl fun i _ => ?_
    change along (fun _ => _) (along (fun _ => _) φ) z = _
    rw [along_two h (SC.const hV _)]
    simp
  rw [gen, ← l]; rfl

theorem Yg_sc (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) (γ : ℝ) : SC V (Yg s γ) := by
  have a : SC V fun z : E × E => ((z.2, 0) : E × E) := SC.clm Q.nonneg (ContinuousLinearMap.inl ℝ E E) (SC_snd Q)
  have b : SC V fun z : E × E => ((0, s z.1 + (-γ) • z.2) : E × E) := SC.up Q.nonneg (scs.add ((SC_snd Q).smul (-γ)))
  have := a.add b
  convert this using 2 with z
  simp [Yg, sub_eq_add_neg]

theorem SC_lap (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) : SC V (lap φ) :=
  SC.sum _ hV fun i _ => SC_dir hV _ (SC_dir hV _ h)

theorem test_gen (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    {φ : E × E → ℝ} (h : Test V Γ φ) (γ : ℝ) : Test V Γ (gen s γ φ) := by
  have e : gen s γ φ = fun z => along (Yg s γ) φ z + γ • lap φ z := funext fun z => gen_eq Q.nonneg h.1 s γ z
  rw [e]
  refine ⟨(h.1.along (Yg_sc Q scs γ)).add ((SC_lap Q.nonneg h.1).smul γ), fun g hg z => ?_⟩
  have a := along_inv h.2 (X := Yg s γ) (fun g hg z => by simp [Yg, ps g hg]) g hg z
  have b : lap φ (z + (g, 0)) = lap φ z :=
    sum_congr rfl fun i _ => (test_dir Q.nonneg (test_dir Q.nonneg h _) _).2 g hg z
  simp only [a, b]

theorem dir_sq {ψ : E × E → ℝ} (h : ContDiff ℝ ∞ ψ) (c z : E × E) :
    dir c (fun y => ψ y ^ 2) z = 2 * (ψ z * dir c ψ z) := by
  have d : HasFDerivAt ψ (fderiv ℝ ψ z) z := (h.differentiable (by simp)).differentiableAt.hasFDerivAt
  rw [dir, (d.pow 2).fderiv]
  simp [dir]; ring

/-- The generator of a square. -/
theorem gen_sq (Q : Quad V Cv) {ψ : E × E → ℝ} (h : SC V ψ) (s : E → E) (γ : ℝ) (z : E × E) :
    gen s γ (fun y => ψ y ^ 2) z =
      2 * ψ z * gen s γ ψ z + 2 * γ * ∑ i, dir (0, stdOrthonormalBasis ℝ E i) ψ z ^ 2 := by
  have sq : SC V fun y => ψ y ^ 2 := (test_sq (Γ := ∅) Q.nonneg ⟨h, fun g hg => hg.elim⟩).1
  have a : along (Yg s γ) (fun y => ψ y ^ 2) z = 2 * (ψ z * along (Yg s γ) ψ z) := dir_sq h.1 (Yg s γ z) z
  have l : lap (fun y => ψ y ^ 2) z =
      2 * ψ z * lap ψ z + 2 * ∑ i, dir (0, stdOrthonormalBasis ℝ E i) ψ z ^ 2 := by
    rw [lap, lap, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    let c : E × E := (0, stdOrthonormalBasis ℝ E i)
    change dir c (dir c fun y => ψ y ^ 2) z = 2 * ψ z * dir c (dir c ψ) z + 2 * dir c ψ z ^ 2
    have e : dir c (fun y => ψ y ^ 2) = fun y => 2 * (ψ y * dir c ψ y) := funext fun y => dir_sq h.1 c y
    have d : HasFDerivAt ψ (fderiv ℝ ψ z) z := (h.1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have d' : HasFDerivAt (dir c ψ) (fderiv ℝ (dir c ψ) z) z :=
      ((contDiff_dir c h.1).differentiable (by simp)).differentiableAt.hasFDerivAt
    have dd : HasFDerivAt (fun y => 2 * (ψ y * dir c ψ y)) _ z := (d.mul d').const_mul 2
    rw [e, dir, dd.fderiv]
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, dir]; ring
  rw [gen_eq Q.nonneg sq, gen_eq Q.nonneg h, a, l]; ring

end calculus

section vectors

/-- The gradient in the velocity. -/
noncomputable def gv (φ : E × E → ℝ) (z : E × E) : E :=
  ∑ i, dir (0, stdOrthonormalBasis ℝ E i) φ z • stdOrthonormalBasis ℝ E i

/-- The gradient in the position. -/
noncomputable def gx (φ : E × E → ℝ) (z : E × E) : E :=
  ∑ i, dir (stdOrthonormalBasis ℝ E i, 0) φ z • stdOrthonormalBasis ℝ E i

theorem gv_inner (φ : E × E → ℝ) (z : E × E) (u : E) : ⟪gv φ z, u⟫ = fderiv ℝ φ z (0, u) := by
  let b := stdOrthonormalBasis ℝ E
  have e := congrArg (ContinuousLinearMap.inr ℝ E E) (b.sum_repr' u)
  rw [_root_.map_sum] at e
  simp only [map_smul] at e
  have e' : ((0 : E), u) = ∑ i, ⟪b i, u⟫ • ((0 : E), b i) := e.symm
  rw [e', _root_.map_sum, gv, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, inner_smul_left, conj_trivial, smul_eq_mul, mul_comm]; rfl

theorem gx_inner (φ : E × E → ℝ) (z : E × E) (u : E) : ⟪gx φ z, u⟫ = fderiv ℝ φ z (u, 0) := by
  let b := stdOrthonormalBasis ℝ E
  have e := congrArg (ContinuousLinearMap.inl ℝ E E) (b.sum_repr' u)
  rw [_root_.map_sum] at e
  simp only [map_smul] at e
  have e' : (u, (0 : E)) = ∑ i, ⟪b i, u⟫ • (b i, (0 : E)) := e.symm
  rw [e', _root_.map_sum, gx, sum_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, inner_smul_left, conj_trivial, smul_eq_mul, mul_comm]; rfl

/-- `|∇_v φ|²` is the sum of the squares of the derivatives in the velocity. -/
theorem gv_norm (φ : E × E → ℝ) (z : E × E) :
    ‖gv φ z‖ ^ 2 = ∑ i, fderiv ℝ φ z (0, stdOrthonormalBasis ℝ E i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, gv_inner, ← gv_inner]
  conv_lhs => rw [← OrthonormalBasis.sum_inner_mul_inner (stdOrthonormalBasis ℝ E)]
  refine sum_congr rfl fun i _ => ?_
  rw [real_inner_comm (gv φ z) (stdOrthonormalBasis ℝ E i), gv_inner, pow_two]

theorem SC_gv (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) : SC V (gv φ) :=
  SC.sum _ hV fun i _ =>
    SC.clm hV (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i)) (SC_dir hV _ h)

theorem SC_gx (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) : SC V (gx φ) :=
  SC.sum _ hV fun i _ =>
    SC.clm hV (ContinuousLinearMap.toSpanSingleton ℝ (stdOrthonormalBasis ℝ E i)) (SC_dir hV _ h)

theorem SC_inner (hV : ∀ z, 0 ≤ V z) {X Y : E × E → E} (hX : SC V X) (hY : SC V Y) : SC V fun z => ⟪X z, Y z⟫ := by
  have a : SC V fun z => innerSL ℝ (X z) := SC.clm hV (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) hX
  exact StepSplitting.SC.app a hY

theorem SC_normsq (hV : ∀ z, 0 ≤ V z) {X : E × E → E} (hX : SC V X) : SC V fun z => ‖X z‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq]; exact SC_inner hV hX hX

end vectors

section bound
variable {s : E → E} {H : E → E →L[ℝ] E}

variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

/-- The generator has mean zero. -/
theorem mean_gen (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) {φ : E × E → ℝ}
    (h : Test V Γ φ) (γ : ℝ) : ∫ z, gen s γ φ z ∂pr.prod (stdGaussian E) = 0 := by
  have e : ∀ z, gen s γ φ z = fderiv ℝ φ z (z.2, s z.1) + gO γ φ z := fun z => by
    rw [gen_eq Q.nonneg h.1, gO]
    have : Yg s γ z = (z.2, s z.1) + (-γ) • velF z := by simp [Yg, velF, sub_eq_add_neg]
    rw [along, this, map_add, map_smul]; simp only [along, smul_eq_mul]; ring
  have f : SC V fun z => fderiv ℝ φ z (z.2, s z.1) := by
    have := h.1.along (Yg_sc Q scs 0)
    refine cast (congrArg (SC V) (funext fun z => ?_)) this
    simp [along, Yg]
  simp only [e]
  rw [integral_add (P.int _ f) (P.int _ (test_gO Q γ h).1), P.score φ h, int_gO Q P h.1, add_zero]

/-- The mean of a function of the position. -/
theorem mean_fst (P : Prd V Γ s pr) (g : E → ℝ) : ∫ z : E × E, g z.1 ∂pr.prod (stdGaussian E) = ∫ x, g x ∂pr := by
  have := P.prob
  rw [integral_fun_fst (μ := pr) (ν := stdGaussian E) g]; simp

end bound

end RTS.ExplGrad
