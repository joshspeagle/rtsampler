import RTS.Directional.MiniBatchBias.MiniBatchOnePoisson

/-!
# The velocity gradient of the solution of the Poisson equation (paper: `prop:bias-size`)

Let `gen φ = f - c` with `f` a function of the position, let `s = -∇U` and let `H = Hess U` satisfy `m ≤ H ≤ M`. With
`a = ∇_v φ`, `w = ∇_x φ - β a` and `Φ = |w|² + p |a|²`, the mean of `gen Φ` under the reference law is zero. This gives
`E|∇_v φ|² ≤ m⁻² E|∇f|²` for `γ² ≥ m + M`, and a bound with a constant that depends on `γ` for every `γ > √M - √m`.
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

theorem Yg_fderiv {D : E →L[ℝ] E} {z : E × E} (hs : HasFDerivAt s D z.1) (c : E × E) :
    fderiv ℝ (Yg s γ) z c = (c.2, D c.1 - γ • c.2) := by
  have h : HasFDerivAt (Yg s γ) ((ContinuousLinearMap.snd ℝ E E).prod
      (D.comp (ContinuousLinearMap.fst ℝ E E) - γ • ContinuousLinearMap.snd ℝ E E)) z :=
    hasFDerivAt_snd.prodMk ((hs.comp z hasFDerivAt_fst).sub (hasFDerivAt_snd.const_smul γ))
  rw [h.fderiv]; rfl

theorem SC_lap (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) : SC V (lap φ) :=
  SC.sum _ hV fun i _ => SC_dir hV _ (SC_dir hV _ h)

theorem dir_lap {φ : E × E → ℝ} (h : ContDiff ℝ ∞ φ) (c z : E × E) : dir c (lap φ) z = lap (dir c φ) z := by
  let b := stdOrthonormalBasis ℝ E
  have e : lap φ = fun z => ∑ i, dir (0, b i) (dir (0, b i) φ) z := rfl
  have d : ∀ i, DifferentiableAt ℝ (dir (0, b i) (dir (0, b i) φ)) z := fun i =>
    ((contDiff_dir _ (contDiff_dir _ h)).differentiable (by simp)).differentiableAt
  rw [dir, e, fderiv_fun_sum fun i _ => d i, _root_.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  change dir c (dir (0, b i) (dir (0, b i) φ)) z = dir (0, b i) (dir (0, b i) (dir c φ)) z
  rw [dir_symm (contDiff_dir _ h)]
  have : dir c (dir (0, b i) φ) = dir (0, b i) (dir c φ) := funext fun y => dir_symm h _ _ y
  rw [this]

theorem test_gen (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    {φ : E × E → ℝ} (h : Test V Γ φ) (γ : ℝ) : Test V Γ (gen s γ φ) := by
  have e : gen s γ φ = fun z => along (Yg s γ) φ z + γ • lap φ z := funext fun z => gen_eq Q.nonneg h.1 s γ z
  rw [e]
  refine ⟨(h.1.along (Yg_sc Q scs γ)).add ((SC_lap Q.nonneg h.1).smul γ), fun g hg z => ?_⟩
  have a := along_inv h.2 (X := Yg s γ) (fun g hg z => by simp [Yg, ps g hg]) g hg z
  have b : lap φ (z + (g, 0)) = lap φ z :=
    sum_congr rfl fun i _ => (test_dir Q.nonneg (test_dir Q.nonneg h _) _).2 g hg z
  simp only [a, b]

/-- The commutator of a constant direction and the generator. -/
theorem gen_dir (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) {φ : E × E → ℝ} (h : SC V φ) {D : E →L[ℝ] E}
    {z : E × E} (hs : HasFDerivAt s D z.1) (c : E × E) :
    gen s γ (dir c φ) z = dir c (gen s γ φ) z - fderiv ℝ φ z (c.2, D c.1 - γ • c.2) := by
  have Y := Yg_sc Q scs γ
  have e : gen s γ φ = fun z => along (Yg s γ) φ z + γ * lap φ z := funext fun z => gen_eq Q.nonneg h s γ z
  have d1 : DifferentiableAt ℝ (along (Yg s γ) φ) z := ((h.along Y).1.differentiable (by simp)).differentiableAt
  have d2 : DifferentiableAt ℝ (lap φ) z := ((SC_lap Q.nonneg h).1.differentiable (by simp)).differentiableAt
  have : dir c (gen s γ φ) z = dir c (along (Yg s γ) φ) z + γ * dir c (lap φ) z := by
    rw [dir, e, fderiv_fun_add d1 (d2.const_mul γ), fderiv_const_mul d2]; rfl
  rw [this, dir_along h Y, dir_lap h.1, Yg_fderiv hs, gen_eq Q.nonneg (SC_dir Q.nonneg c h)]; ring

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

/-- The gradient of a function of the position. -/
theorem gx_fst {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    ‖gx (fun z : E × E => f z.1) (x, v)‖ = ‖fderiv ℝ f x‖ := by
  have d : ∀ u, ⟪gx (fun z : E × E => f z.1) (x, v), u⟫ = fderiv ℝ f x u := fun u => by
    have : HasFDerivAt (fun z : E × E => f z.1) ((fderiv ℝ f x).comp (ContinuousLinearMap.fst ℝ E E)) (x, v) :=
      hf.hasFDerivAt.comp (x, v) hasFDerivAt_fst
    rw [gx_inner, this.fderiv]; rfl
  have : fderiv ℝ f x = innerSL ℝ (gx (fun z : E × E => f z.1) (x, v)) := by ext u; exact (d u).symm
  rw [this, innerSL_apply_norm]

omit [FiniteDimensional ℝ E] in
/-- The quadratic form of the proof: a lower bound for `⟨H a, w⟩` with a free parameter `t`. -/
theorem quad_low {H : E →L[ℝ] E} (sym : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫) {k R t : ℝ} (t0 : 0 < t)
    (lo : ∀ w, (k - R) * ‖w‖ ^ 2 ≤ ⟪H w, w⟫) (hi : ∀ w, ⟪H w, w⟫ ≤ (k + R) * ‖w‖ ^ 2) (a w : E) :
    k * ⟪a, w⟫ - R / 2 * (t * ‖a‖ ^ 2 + ‖w‖ ^ 2 / t) ≤ ⟪H a, w⟫ := by
  have h1 := lo (t • a + w)
  have h2 := hi (t • a - w)
  have c1 : ⟪H w, a⟫ = ⟪H a, w⟫ := by rw [sym, real_inner_comm]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    inner_smul_left, inner_smul_right, norm_add_sq_real, norm_sub_sq_real, norm_smul, conj_trivial, c1, mul_pow,
    Real.norm_eq_abs, sq_abs] at h1 h2
  have key : t * (k * ⟪a, w⟫ - R / 2 * (t * ‖a‖ ^ 2 + ‖w‖ ^ 2 / t)) ≤ t * ⟪H a, w⟫ := by
    have : t * (k * ⟪a, w⟫ - R / 2 * (t * ‖a‖ ^ 2 + ‖w‖ ^ 2 / t)) =
        k * (t * ⟪a, w⟫) - R / 2 * (t ^ 2 * ‖a‖ ^ 2 + ‖w‖ ^ 2) := by field_simp
    rw [this]; nlinarith
  exact le_of_mul_le_mul_left key t0

end vectors

section bound
variable {s : E → E} {H : E → E →L[ℝ] E}

/-- The derivatives of the two gradients along the generator, tested with a vector `u`. -/
theorem gen_a (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) (hs : ∀ x, HasFDerivAt s (-(H x)) x)
    {φ : E × E → ℝ} (h : SC V φ) {β q : ℝ} (hγ : β + q = γ) (h0 : ∀ z u, fderiv ℝ (gen s γ φ) z (0, u) = 0) (z : E × E)
    (u : E) : gen s γ (dir (0, u) φ) z = ⟪q • gv φ z - (gx φ z - β • gv φ z), u⟫ := by
  rw [gen_dir Q scs h (hs z.1)]
  have : ((u, (-(H z.1)) 0 - γ • u) : E × E) = (u, 0) - γ • (0, u) := by simp
  change fderiv ℝ (gen s γ φ) z (0, u) - fderiv ℝ φ z (u, (-(H z.1)) 0 - γ • u) = _
  rw [h0, this, map_sub, map_smul, ← gx_inner, ← gv_inner]
  simp only [inner_sub_left, inner_smul_left, conj_trivial, smul_eq_mul]
  rw [← hγ]; ring

theorem gen_w (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) (hs : ∀ x, HasFDerivAt s (-(H x)) x)
    (sym : ∀ x u v, ⟪H x u, v⟫ = ⟪u, H x v⟫) {φ : E × E → ℝ} (h : SC V φ) {β q : ℝ} (hγ : β + q = γ)
    (h0 : ∀ z u, fderiv ℝ (gen s γ φ) z (0, u) = 0) (z : E × E) (u : E) :
    gen s γ (dir (u, -β • u) φ) z =
      ⟪gx (gen s γ φ) z + β • (gx φ z - β • gv φ z) + H z.1 (gv φ z) - (β * q) • gv φ z, u⟫ := by
  rw [gen_dir Q scs h (hs z.1)]
  have e1 : ((-β • u, (-(H z.1)) u - γ • (-β • u)) : E × E) =
      (-β) • (u, 0) - (0, H z.1 u) + (γ * β) • (0, u) := by
    refine Prod.ext ?_ ?_
    · simp
    · simp only [_root_.neg_apply, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_zero]; module
  have e2 : ((u, -β • u) : E × E) = (u, 0) + (-β) • (0, u) := by simp
  change fderiv ℝ (gen s γ φ) z (u, -β • u) - fderiv ℝ φ z (-β • u, (-(H z.1)) u - γ • (-β • u)) = _
  rw [e1, e2, map_add, map_smul, h0, map_add, map_sub, map_smul, map_smul, ← gx_inner, ← gx_inner, ← gv_inner,
    ← gv_inner, ← sym]
  simp only [inner_add_left, inner_sub_left, inner_smul_left, conj_trivial, smul_eq_mul]
  rw [← hγ]; ring

/-- The pointwise inequality. -/
theorem point (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) (hs : ∀ x, HasFDerivAt s (-(H x)) x)
    (sym : ∀ x u v, ⟪H x u, v⟫ = ⟪u, H x v⟫) {k R t : ℝ} (t0 : 0 < t)
    (lo : ∀ x w, (k - R) * ‖w‖ ^ 2 ≤ ⟪H x w, w⟫) (hi : ∀ x w, ⟪H x w, w⟫ ≤ (k + R) * ‖w‖ ^ 2)
    {φ : E × E → ℝ} (h : SC V φ) {β q p : ℝ} (γ0 : 0 ≤ γ) (p0 : 0 ≤ p) (hγ : β + q = γ) (hk : p + β * q = k)
    (h0 : ∀ z u, fderiv ℝ (gen s γ φ) z (0, u) = 0) (z : E × E) :
    2 * (⟪gx φ z - β • gv φ z, gx (gen s γ φ) z⟫ + (β - R / (2 * t)) * ‖gx φ z - β • gv φ z‖ ^ 2 +
        (p * q - R * t / 2) * ‖gv φ z‖ ^ 2) ≤
      ∑ i, (gen s γ (fun y => dir (stdOrthonormalBasis ℝ E i, -β • stdOrthonormalBasis ℝ E i) φ y ^ 2) z +
        p * gen s γ (fun y => dir (0, stdOrthonormalBasis ℝ E i) φ y ^ 2) z) := by
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨a, ha⟩ : ∃ a, a = gv φ z := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = gx φ z - β • gv φ z := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = gx (gen s γ φ) z := ⟨_, rfl⟩
  have wi : ∀ u, dir (u, -β • u) φ z = ⟪w, u⟫ := fun u => by
    have e2 : ((u, -β • u) : E × E) = (u, 0) + (-β) • (0, u) := by simp
    change fderiv ℝ φ z (u, -β • u) = _
    rw [e2, map_add, map_smul, ← gx_inner, ← gv_inner, hw, inner_sub_left, inner_smul_left, conj_trivial, smul_eq_mul]
    ring
  have ai : ∀ u, dir (0, u) φ z = ⟪a, u⟫ := fun u => by rw [ha, gv_inner]; rfl
  have step : ∀ i, 2 * (⟪w, b i⟫ * ⟪b i, F + β • w + H z.1 a - (β * q) • a⟫ + p * (⟪a, b i⟫ * ⟪b i, q • a - w⟫)) ≤
      gen s γ (fun y => dir (b i, -β • b i) φ y ^ 2) z + p * gen s γ (fun y => dir (0, b i) φ y ^ 2) z := fun i => by
    rw [gen_sq Q (SC_dir Q.nonneg _ h), gen_sq Q (SC_dir Q.nonneg _ h), gen_a Q scs hs h hγ h0,
      gen_w Q scs hs sym h hγ h0, wi, ai, ← hw, ← ha, ← hF, real_inner_comm (b i) (F + β • w + H z.1 a - (β * q) • a),
      real_inner_comm (b i) (q • a - w)]
    have n1 : 0 ≤ 2 * γ * ∑ j, dir (0, b j) (dir (b i, -β • b i) φ) z ^ 2 :=
      mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
    have n2 : 0 ≤ p * (2 * γ * ∑ j, dir (0, b j) (dir (0, b i) φ) z ^ 2) :=
      mul_nonneg p0 (mul_nonneg (by linarith) (sum_nonneg fun _ _ => sq_nonneg _))
    nlinarith
  refine le_trans ?_ (sum_le_sum fun i _ => step i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, b.sum_inner_mul_inner, b.sum_inner_mul_inner, ← hw, ← hF, ← ha]
  have ql := quad_low (sym z.1) t0 (lo z.1) (hi z.1) a w
  have c1 : ⟪w, H z.1 a⟫ = ⟪H z.1 a, w⟫ := real_inner_comm _ _
  have c2 : ⟪w, a⟫ = ⟪a, w⟫ := real_inner_comm _ _
  simp only [inner_add_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, c1, c2]
  have e : R / 2 * (t * ‖a‖ ^ 2 + ‖w‖ ^ 2 / t) = R * t / 2 * ‖a‖ ^ 2 + R / (2 * t) * ‖w‖ ^ 2 := by field_simp
  rw [e, ← hk] at ql
  nlinarith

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

/-- **The bound with free parameters.** -/
theorem grad_free (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1)
    (hs : ∀ x, HasFDerivAt s (-(H x)) x)
    (sym : ∀ x u v, ⟪H x u, v⟫ = ⟪u, H x v⟫) {k R t : ℝ} (t0 : 0 < t)
    (lo : ∀ x w, (k - R) * ‖w‖ ^ 2 ≤ ⟪H x w, w⟫) (hi : ∀ x w, ⟪H x w, w⟫ ≤ (k + R) * ‖w‖ ^ 2)
    {φ : E × E → ℝ} (h : Test V Γ φ) {β q p : ℝ} (γ0 : 0 ≤ γ) (p0 : 0 ≤ p) (hγ : β + q = γ) (hk : p + β * q = k)
    (h0 : ∀ z u, fderiv ℝ (gen s γ φ) z (0, u) = 0) (sG : SC V (gen s γ φ))
    (b0 : 0 < β - R / (2 * t)) (a0 : 0 < p * q - R * t / 2) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) ≤
      (4 * (β - R / (2 * t)) * (p * q - R * t / 2))⁻¹ * ∫ z, ‖gx (gen s γ φ) z‖ ^ 2 ∂pr.prod (stdGaussian E) := by
  obtain ⟨b', hb'⟩ : ∃ b', b' = β - R / (2 * t) := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a', a' = p * q - R * t / 2 := ⟨_, rfl⟩
  have V0 := Q.nonneg
  have mean0 : ∀ c, Integrable (gen s γ fun y => dir c φ y ^ 2) (pr.prod (stdGaussian E)) ∧
      ∫ z, gen s γ (fun y => dir c φ y ^ 2) z ∂pr.prod (stdGaussian E) = 0 := fun c => by
    have T := test_sq V0 (test_dir V0 h c)
    refine ⟨P.int _ ?_, mean_gen Q P scs T γ⟩
    have e : gen s γ (fun y => dir c φ y ^ 2) = fun z => along (Yg s γ) (fun y => dir c φ y ^ 2) z +
        γ • lap (fun y => dir c φ y ^ 2) z := funext fun z => gen_eq V0 T.1 s γ z
    rw [e]
    exact (T.1.along (Yg_sc Q scs γ)).add ((SC_lap V0 T.1).smul γ)
  have iA : Integrable (fun z => ‖gv φ z‖ ^ 2) (pr.prod (stdGaussian E)) := P.int _ (SC_normsq V0 (SC_gv V0 h.1))
  have iF : Integrable (fun z => ‖gx (gen s γ φ) z‖ ^ 2) (pr.prod (stdGaussian E)) :=
    P.int _ (SC_normsq V0 (SC_gx V0 sG))
  have pt : ∀ z, 2 * (a' * ‖gv φ z‖ ^ 2 - (4 * b')⁻¹ * ‖gx (gen s γ φ) z‖ ^ 2) ≤
      ∑ i, (gen s γ (fun y => dir (stdOrthonormalBasis ℝ E i, -β • stdOrthonormalBasis ℝ E i) φ y ^ 2) z +
        p * gen s γ (fun y => dir (0, stdOrthonormalBasis ℝ E i) φ y ^ 2) z) := fun z => by
    refine le_trans ?_ (point Q scs hs sym t0 lo hi h.1 γ0 p0 hγ hk h0 z)
    obtain ⟨w, hw⟩ : ∃ w, w = gx φ z - β • gv φ z := ⟨_, rfl⟩
    obtain ⟨F, hF⟩ : ∃ F, F = gx (gen s γ φ) z := ⟨_, rfl⟩
    rw [← hw, ← hF, ← hb', ← ha']
    have b0' : 0 < b' := by rw [hb']; exact b0
    have sq : 0 ≤ b' * ‖w + (2 * b')⁻¹ • F‖ ^ 2 := by positivity
    have : b' * ‖w + (2 * b')⁻¹ • F‖ ^ 2 = b' * ‖w‖ ^ 2 + ⟪w, F⟫ + (4 * b')⁻¹ * ‖F‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      field_simp; ring
    linarith
  have iG : ∀ i, Integrable (fun z => gen s γ (fun y =>
      dir (stdOrthonormalBasis ℝ E i, -β • stdOrthonormalBasis ℝ E i) φ y ^ 2) z +
      p * gen s γ (fun y => dir (0, stdOrthonormalBasis ℝ E i) φ y ^ 2) z) (pr.prod (stdGaussian E)) := fun i =>
    (mean0 _).1.add ((mean0 _).1.const_mul p)
  have iL : Integrable (fun z => 2 * (a' * ‖gv φ z‖ ^ 2 - (4 * b')⁻¹ * ‖gx (gen s γ φ) z‖ ^ 2))
      (pr.prod (stdGaussian E)) := ((iA.const_mul a').sub (iF.const_mul (4 * b')⁻¹)).const_mul 2
  have int := integral_mono iL (integrable_finsetSum _ fun i _ => iG i) pt
  have zero : ∀ i, ∫ z, (gen s γ (fun y => dir (stdOrthonormalBasis ℝ E i, -β • stdOrthonormalBasis ℝ E i) φ y ^ 2) z +
      p * gen s γ (fun y => dir (0, stdOrthonormalBasis ℝ E i) φ y ^ 2) z) ∂pr.prod (stdGaussian E) = 0 := fun i => by
    rw [integral_add (mean0 _).1 ((mean0 _).1.const_mul p), integral_const_mul, (mean0 _).2, (mean0 _).2]; simp
  have zero' : ∫ z, ∑ i, (gen s γ (fun y => dir (stdOrthonormalBasis ℝ E i, -β • stdOrthonormalBasis ℝ E i) φ y ^ 2) z +
      p * gen s γ (fun y => dir (0, stdOrthonormalBasis ℝ E i) φ y ^ 2) z) ∂pr.prod (stdGaussian E) = 0 := by
    rw [integral_finsetSum _ fun i _ => iG i]
    exact sum_eq_zero fun i _ => zero i
  rw [zero'] at int
  rw [integral_const_mul, integral_sub (iA.const_mul a') (iF.const_mul _), integral_const_mul, integral_const_mul] at int
  rw [← hb', ← ha']
  have b0' : 0 < b' := by rw [hb']; exact b0
  have a0' : 0 < a' := by rw [ha']; exact a0
  have : a' * ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) ≤
      (4 * b')⁻¹ * ∫ z, ‖gx (gen s γ φ) z‖ ^ 2 ∂pr.prod (stdGaussian E) := by linarith
  calc _ = a'⁻¹ * (a' * ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E)) := by field_simp
    _ ≤ a'⁻¹ * ((4 * b')⁻¹ * ∫ z, ‖gx (gen s γ φ) z‖ ^ 2 ∂pr.prod (stdGaussian E)) := by gcongr
    _ = _ := by rw [mul_inv (4 * b') a']; ring

/-- The right-hand side of the Poisson equation is a function of the position. -/
theorem pos_deriv {φ : E × E → ℝ} {f : E → ℝ} {c : ℝ} (sG : SC V (gen s γ φ)) (e : ∀ z, gen s γ φ z = f z.1 - c)
    (z : E × E) (u : E) : fderiv ℝ (gen s γ φ) z (0, u) = 0 :=
  fderiv_froz sG.1 fun t => by simp [e]

omit [MeasurableSpace E] [BorelSpace E] in
theorem pos_smooth {φ : E × E → ℝ} {f : E → ℝ} {c : ℝ} (sG : SC V (gen s γ φ)) (e : ∀ z, gen s γ φ z = f z.1 - c) :
    ContDiff ℝ ∞ f := by
  have : f = fun x => gen s γ φ (x, 0) + c := funext fun x => by rw [e]; ring
  rw [this]; exact (sG.1.comp (by fun_prop)).add contDiff_const

omit [MeasurableSpace E] [BorelSpace E] in
theorem pos_grad {φ : E × E → ℝ} {f : E → ℝ} {c : ℝ} (sG : SC V (gen s γ φ)) (e : ∀ z, gen s γ φ z = f z.1 - c)
    (z : E × E) : ‖gx (gen s γ φ) z‖ = ‖fderiv ℝ f z.1‖ := by
  have d := ((pos_smooth sG e).differentiable (by simp)).differentiableAt (x := z.1)
  rw [← gx_fst d z.2]
  have : ∀ i, dir (stdOrthonormalBasis ℝ E i, 0) (gen s γ φ) z =
      dir (stdOrthonormalBasis ℝ E i, 0) (fun z : E × E => f z.1) z := fun i => by
    have h : gen s γ φ = fun z => f z.1 - c := funext e
    rw [dir, h, fderiv_sub_const]; rfl
  simp only [gx, this]

/-- The mean of a function of the position. -/
theorem mean_fst (P : Prd V Γ s pr) (g : E → ℝ) : ∫ z : E × E, g z.1 ∂pr.prod (stdGaussian E) = ∫ x, g x ∂pr := by
  have := P.prob
  rw [integral_fun_fst (μ := pr) (ν := stdGaussian E) g]; simp

/-- **The velocity gradient at `γ² ≥ m + M`.** -/
theorem grad_high (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1)
    (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x) (hs : ∀ x, HasFDerivAt s (-(H x)) x)
    (sym : ∀ x u v, ⟪H x u, v⟫ = ⟪u, H x v⟫) {m M : ℝ} (m0 : 0 < m) (mM : m ≤ M)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ ⟪H x w, w⟫) (hi : ∀ x w, ⟪H x w, w⟫ ≤ M * ‖w‖ ^ 2) (γ0 : 0 < γ) (hg : m + M ≤ γ ^ 2)
    {φ : E × E → ℝ} (h : Test V Γ φ) {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) ≤ (m ^ 2)⁻¹ * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂pr := by
  have sG := (test_gen Q scs ps h γ).1
  obtain ⟨d, hd⟩ : ∃ d, d = √(γ ^ 2 - (m + M)) := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by rw [hd]; exact sqrt_nonneg _
  have d2 : d ^ 2 = γ ^ 2 - (m + M) := by rw [hd]; exact sq_sqrt (by linarith)
  obtain ⟨q, hq⟩ : ∃ q, q = (γ + d) / 2 := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (γ - d) / 2 := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; linarith
  have bq : β * q = (m + M) / 4 := by rw [hβ, hq]; linear_combination (-1 / 4 : ℝ) * d2
  have k1 : β - (M - m) / 2 / (2 * q) = m / (2 * q) := by
    field_simp; linear_combination 4 * bq
  have k2 : (m + M) / 4 * q - (M - m) / 2 * q / 2 = m * q / 2 := by ring
  have main := grad_free (k := (m + M) / 2) (R := (M - m) / 2) (t := q) (β := β) (q := q) (p := (m + M) / 4) Q P scs hs
    sym q0 (fun x w => by have := lo x w; linarith [show ((m + M) / 2 - (M - m) / 2) * ‖w‖ ^ 2 = m * ‖w‖ ^ 2 by ring])
    (fun x w => by have := hi x w; linarith [show ((m + M) / 2 + (M - m) / 2) * ‖w‖ ^ 2 = M * ‖w‖ ^ 2 by ring]) h γ0.le
    (by linarith) (by rw [hβ, hq]; ring) (by rw [bq]; ring) (pos_deriv sG e) sG (by rw [k1]; positivity)
    (by rw [k2]; positivity)
  simp only [pos_grad sG e] at main
  rw [mean_fst P fun x => ‖fderiv ℝ f x‖ ^ 2, k1, k2] at main
  refine main.trans (le_of_eq ?_)
  have : (4 * (m / (2 * q)) * (m * q / 2))⁻¹ = (m ^ 2)⁻¹ := by field_simp; norm_num
  rw [this]

/-- **The velocity gradient at `√M - √m < γ ≤ √M + √m`.** -/
theorem grad_low (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1)
    (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x) (hs : ∀ x, HasFDerivAt s (-(H x)) x)
    (sym : ∀ x u v, ⟪H x u, v⟫ = ⟪u, H x v⟫) {m M : ℝ} (m0 : 0 < m) (mM : m ≤ M)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ ⟪H x w, w⟫) (hi : ∀ x w, ⟪H x w, w⟫ ≤ M * ‖w‖ ^ 2) (g1 : √M - √m < γ)
    (g2 : γ ≤ √M + √m) {φ : E × E → ℝ} (h : Test V Γ φ) {f : E → ℝ} {c : ℝ} (e : ∀ z, gen s γ φ z = f z.1 - c) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂pr.prod (stdGaussian E) ≤
      4 / (m * (γ - √M + √m) ^ 2) * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂pr := by
  have sG := (test_gen Q scs ps h γ).1
  obtain ⟨r, hr⟩ : ∃ r, r = √m := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √M := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact sqrt_pos.mpr m0
  have rρ : r ≤ ρ := by rw [hr, hρ]; exact sqrt_le_sqrt mM
  have r2 : r ^ 2 = m := by rw [hr]; exact sq_sqrt m0.le
  have ρ2 : ρ ^ 2 = M := by rw [hρ]; exact sq_sqrt (m0.le.trans mM)
  rw [← hr, ← hρ] at g1 g2 ⊢
  have γ0 : 0 < γ := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (r + ρ) / 2 := ⟨_, rfl⟩
  have σ0 : 0 < σ := by rw [hσ]; linarith
  obtain ⟨R, hR⟩ : ∃ R, R = (ρ - r) * σ + γ ^ 2 / 4 - (ρ - r) ^ 2 / 4 := ⟨_, rfl⟩
  have k1 : γ / 2 - R / (2 * σ) = (γ - ρ + r) * (ρ + 3 * r - γ) / (8 * σ) := by
    field_simp; rw [hR, hσ]; ring
  have k2 : σ ^ 2 * (γ / 2) - R * σ / 2 = σ * (γ - ρ + r) * (ρ + 3 * r - γ) / 8 := by rw [hR, hσ]; ring
  have p1 : 0 < γ - ρ + r := by linarith
  have p2 : 0 < ρ + 3 * r - γ := by linarith
  have main := grad_free (k := σ ^ 2 + γ ^ 2 / 4) (R := R) (t := σ) (β := γ / 2) (q := γ / 2) (p := σ ^ 2) Q P scs hs
    sym σ0 (fun x w => by
      have := lo x w
      have e : σ ^ 2 + γ ^ 2 / 4 - R = m := by rw [hR, hσ, ← r2]; ring
      rwa [e])
    (fun x w => by
      refine (hi x w).trans ?_
      have : M ≤ σ ^ 2 + γ ^ 2 / 4 + R := by
        rw [hR, hσ, ← ρ2]
        nlinarith [mul_nonneg (by linarith : 0 ≤ γ - (ρ - r)) (by linarith : 0 ≤ γ + (ρ - r))]
      gcongr) h γ0.le
    (by positivity) (by ring) (by ring) (pos_deriv sG e) sG (by rw [k1]; positivity)
    (by rw [k2]; positivity)
  simp only [pos_grad sG e] at main
  rw [mean_fst P fun x => ‖fderiv ℝ f x‖ ^ 2, k1, k2] at main
  refine main.trans ?_
  have I0 : 0 ≤ ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂pr := integral_nonneg fun _ => by positivity
  refine mul_le_mul_of_nonneg_right ?_ I0
  have e1 : (4 * ((γ - ρ + r) * (ρ + 3 * r - γ) / (8 * σ)) * (σ * (γ - ρ + r) * (ρ + 3 * r - γ) / 8))⁻¹ =
      16 / ((ρ + 3 * r - γ) ^ 2 * (γ - ρ + r) ^ 2) := by field_simp; norm_num
  rw [e1, div_le_div_iff₀ (by positivity) (by positivity)]
  have k3 : (2 * r) ^ 2 ≤ (ρ + 3 * r - γ) ^ 2 := by gcongr; linarith
  have k4 : 4 * m ≤ (ρ + 3 * r - γ) ^ 2 := by rw [← r2]; linarith
  have : 0 ≤ (γ - ρ + r) ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right k4 this]

end bound

section sharp
variable [MeasurableSpace E] [BorelSpace E]

/-- **The bound is attained** by the linear functions of a Gaussian target with precision `m`. -/
theorem sharp {m : ℝ} (m0 : 0 < m) (γ : ℝ) (e : E) :
    (∀ z : E × E, gen (fun x => -(m • x)) γ (fun z => -(γ / m) * ⟪e, z.1⟫ - m⁻¹ * ⟪e, z.2⟫) z = ⟪e, z.1⟫) ∧
      ∀ z : E × E, ‖gv (fun z => -(γ / m) * ⟪e, z.1⟫ - m⁻¹ * ⟪e, z.2⟫) z‖ ^ 2 =
        (m ^ 2)⁻¹ * ‖fderiv ℝ (fun x : E => ⟪e, x⟫) z.1‖ ^ 2 := by
  let L : (E × E) →L[ℝ] ℝ := (-(γ / m)) • (innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ E E) -
    m⁻¹ • (innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)
  have hL : (fun z : E × E => -(γ / m) * ⟪e, z.1⟫ - m⁻¹ * ⟪e, z.2⟫) = L := by ext z; simp [L]
  have d1 : ∀ z, fderiv ℝ (fun z : E × E => -(γ / m) * ⟪e, z.1⟫ - m⁻¹ * ⟪e, z.2⟫) z = L := fun z => by
    rw [hL]; exact L.fderiv
  refine ⟨fun z => ?_, fun z => ?_⟩
  · have d2 : fderiv ℝ (fderiv ℝ (fun z : E × E => -(γ / m) * ⟪e, z.1⟫ - m⁻¹ * ⟪e, z.2⟫)) z = 0 := by
      have : fderiv ℝ (fun z : E × E => -(γ / m) * ⟪e, z.1⟫ - m⁻¹ * ⟪e, z.2⟫) = fun _ => L := funext d1
      rw [this]; simp
    rw [gen, d1, lapV, d2]
    simp only [L, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, smul_eq_mul, inner_sub_right, inner_neg_right, inner_smul_right,
      _root_.zero_apply, sum_const_zero, mul_zero, add_zero]
    field_simp; ring
  · have : gv (fun z : E × E => -(γ / m) * ⟪e, z.1⟫ - m⁻¹ * ⟪e, z.2⟫) z = (-m⁻¹) • e := by
      refine ext_inner_right ℝ fun u => ?_
      rw [gv_inner, d1, inner_smul_left]
      simp [L]
    have n : fderiv ℝ (fun x : E => ⟪e, x⟫) z.1 = innerSL ℝ e := (innerSL ℝ e).fderiv
    rw [this, n, innerSL_apply_norm, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, neg_sq, inv_pow]

end sharp

end RTS.ExplGrad
