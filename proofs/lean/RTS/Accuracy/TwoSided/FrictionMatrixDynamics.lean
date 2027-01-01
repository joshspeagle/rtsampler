import RTS.Accuracy.TwoSided.PoissonThreeTests

/-!
# Kinetic Langevin dynamics with a friction matrix that depends on the position (paper: `prop:two-sided`)

The friction is a matrix `G(x)`. The generator is
`genM s G φ = v · ∇ₓφ + s · ∇_v φ + ∇_v · (G ∇_v φ) - (G v) · ∇_v φ`. By `genM_one` a constant multiple of the identity gives the
generator `gen` with a number as the friction. This module has the integral identities for a solution of `genM s G φ = f(x) - c`:
* `genM_test`: `E_π [(f - c) u] = - E [∇_v φ · ∇u]` for every `u(x)`. The friction does not enter.
* `genM_energy`: `E [φ (f - c)] = - E [∇_v φ · G ∇_v φ]`.
* `genM_field`: `E [φ (∇ · X + s · X)] = - E [∇_v φ · (G X + DX v)]` for every field `X(x)`.
* `div_ibp`: `E_π [w (∇ · X + s · X)] = - E_π [∇w · X]`.
The module `DuoFric` deduces the two-sided bound from them.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.DuoMatrix

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad GrowExpand
  HypoBoch HypoGrad ExplThird ExplNoise DuoForm
open ChainGenerator (gauss_second gen)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {Cv : ℝ} {s : E → E} {G : E → E →L[ℝ] E}

/-- The refreshment with the friction matrix `G(x)`. -/
noncomputable def refM (G : E → E →L[ℝ] E) (φ : E × E → ℝ) (z : E × E) : ℝ :=
  ∑ i, dir (0, stdOrthonormalBasis ℝ E i) (dir (0, G z.1 (stdOrthonormalBasis ℝ E i)) φ) z - fderiv ℝ φ z (0, G z.1 z.2)

/-- The generator of kinetic Langevin dynamics with the friction matrix `G(x)`. -/
noncomputable def genM (s : E → E) (G : E → E →L[ℝ] E) (φ : E × E → ℝ) (z : E × E) : ℝ :=
  fderiv ℝ φ z (z.2, s z.1) + refM G φ z

/-- The generator at friction zero is the transport. -/
theorem gen_zero (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) (z : E × E) : gen s 0 φ z = fderiv ℝ φ z (z.2, s z.1) := by
  rw [gen_eq hV h, along, Yg]; simp

/-- A constant multiple of the identity gives the generator with a number as the friction. -/
theorem genM_one (hV : ∀ z, 0 ≤ V z) {φ : E × E → ℝ} (h : SC V φ) (γ : ℝ) (z : E × E) :
    genM s (fun _ => γ • ContinuousLinearMap.id ℝ E) φ z = gen s γ φ z := by
  have a : ∀ i, dir (0, stdOrthonormalBasis ℝ E i) (dir (0, γ • stdOrthonormalBasis ℝ E i) φ) z =
      γ * dir (0, stdOrthonormalBasis ℝ E i) (dir (0, stdOrthonormalBasis ℝ E i) φ) z := fun i => by
    have : dir (0, γ • stdOrthonormalBasis ℝ E i) φ = fun y => γ * dir (0, stdOrthonormalBasis ℝ E i) φ y := funext fun y => by
      rw [dir, dir, show ((0 : E), γ • stdOrthonormalBasis ℝ E i) = γ • ((0 : E), stdOrthonormalBasis ℝ E i) by simp, map_smul,
        smul_eq_mul]
    rw [this, dir, fderiv_const_mul ((contDiff_dir _ h.1).differentiable (by simp)).differentiableAt]; rfl
  have b : fderiv ℝ φ z (z.2, s z.1 - γ • z.2) = fderiv ℝ φ z (z.2, s z.1) - fderiv ℝ φ z (0, γ • z.2) := by
    rw [← map_sub]; simp
  rw [genM, refM, gen_eq hV h, along, Yg, b, lap, mul_sum]
  simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, a]
  ring

/-- The divergence of a field with respect to the target, `∇ · X + s · X`. -/
noncomputable def pdiv (s X : E → E) (x : E) : ℝ := trc (fderiv ℝ X x) + ⟪s x, X x⟫

omit [FiniteDimensional ℝ E] in
theorem field_smooth {X : E → E} (h : SC V fun z : E × E => X z.1) : ContDiff ℝ ∞ X := by
  have : X = (fun z : E × E => X z.1) ∘ fun x => (x, (0 : E)) := rfl
  rw [this]; exact h.1.comp (by fun_prop)

omit [FiniteDimensional ℝ E] in
/-- The derivative of `v · X(x)`. -/
theorem field_fd {X : E → E} (cX : ContDiff ℝ ∞ X) (z c : E × E) :
    fderiv ℝ (fun z : E × E => ⟪X z.1, z.2⟫) z c = ⟪z.2, fderiv ℝ X z.1 c.1⟫ + ⟪X z.1, c.2⟫ := by
  have a : HasFDerivAt (fun z : E × E => X z.1) ((fderiv ℝ X z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
    HasFDerivAt.comp z (cX.differentiable (by simp)).differentiableAt.hasFDerivAt (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E) (p := z))
  have b := a.inner ℝ (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E) (p := z))
  rw [b.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd']
  rw [real_inner_comm z.2, add_comm]

theorem field_gv {X : E → E} (cX : ContDiff ℝ ∞ X) (z : E × E) : gv (fun z : E × E => ⟪X z.1, z.2⟫) z = X z.1 := by
  refine ext_inner_right ℝ fun w => ?_
  rw [gv_inner, field_fd cX]; simp

theorem field_test_fn (Q : Quad V Cv) {X : E → E} (sX : SC V fun z : E × E => X z.1) (pX : ∀ g ∈ Γ, ∀ x, X (x + g) = X x) :
    Test V Γ fun z : E × E => ⟪X z.1, z.2⟫ :=
  ⟨SC_inner Q.nonneg sX (SC_snd Q), fun g hg z => by simp [pX g hg]⟩

variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

/-- A function of the class is integrable in the velocity. -/
theorem vel_int (Q : Quad V Cv) {ψ : E × E → ℝ} (h : SC V ψ) (x : E) : Integrable (fun v => ψ (x, v)) (stdGaussian E) := by
  have m : ∀ v, mv (x, 0) 0 1 v = (x, v) := fun v => by simp [mv]
  have := Um_int Q h.1.continuous h.slow' (x, 0) le_rfl zero_le_one zero_le_one le_rfl
  simpa only [m] using this

/-- **The refreshment is a divergence form in the velocity** at every position. -/
theorem refM_ibp (Q : Quad V Cv) {φ F : E × E → ℝ} (h : SC V φ) (hF : SC V F) (x : E) :
    ∫ v, F (x, v) * refM G φ (x, v) ∂stdGaussian E = -∫ v, ⟪gv φ (x, v), G x (gv F (x, v))⟫ ∂stdGaussian E := by
  let b := stdOrthonormalBasis ℝ E
  have V0 := Q.nonneg
  have sD : ∀ i, SC V (dir (0, G x (b i)) φ) := fun i => SC_dir V0 _ h
  have k := fun i => vel_ibp Q (SC_mul V0 hF (sD i)) x (b i)
  have d : ∀ i v, dir (0, b i) (fun z => F z * dir (0, G x (b i)) φ z) (x, v) =
      dir (0, b i) F (x, v) * dir (0, G x (b i)) φ (x, v) + F (x, v) * dir (0, b i) (dir (0, G x (b i)) φ) (x, v) := fun i v => by
    have a1 : HasFDerivAt F (fderiv ℝ F (x, v)) (x, v) := (hF.1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have a2 : HasFDerivAt (dir (0, G x (b i)) φ) (fderiv ℝ (dir (0, G x (b i)) φ) (x, v)) (x, v) :=
      ((sD i).1.differentiable (by simp)).differentiableAt.hasFDerivAt
    have a3 : HasFDerivAt (fun z => F z * dir (0, G x (b i)) φ z) _ (x, v) := a1.mul a2
    rw [dir, a3.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    simp only [dir]; ring
  have e1 : ∀ v, fderiv ℝ φ (x, v) (0, G x v) = ∑ i, ⟪v, b i⟫ * dir (0, G x (b i)) φ (x, v) := fun v => by
    have := congrArg (fun u => fderiv ℝ φ (x, v) (ContinuousLinearMap.inr ℝ E E (G x u))) (b.sum_repr' v)
    simp only [_root_.map_sum, map_smul, smul_eq_mul] at this
    change fderiv ℝ φ (x, v) (ContinuousLinearMap.inr ℝ E E (G x v)) = _
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_comm]; rfl
  have e2 : ∀ v, ⟪gv φ (x, v), G x (gv F (x, v))⟫ = ∑ i, dir (0, b i) F (x, v) * dir (0, G x (b i)) φ (x, v) := fun v => by
    have := congrArg (fun u => ⟪gv φ (x, v), G x u⟫) (b.sum_repr' (gv F (x, v)))
    simp only [_root_.map_sum, map_smul, inner_sum, real_inner_smul_right] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [gv_inner, real_inner_comm, gv_inner]; rfl
  have i1 : Integrable (fun v => ∑ i, dir (0, b i) F (x, v) * dir (0, G x (b i)) φ (x, v)) (stdGaussian E) :=
    integrable_finsetSum _ fun i _ => vel_int Q (SC_mul V0 (SC_dir V0 (0, b i) hF) (sD i)) x
  have p : ∀ v, F (x, v) * refM G φ (x, v) = ∑ i, (dir (0, b i) (fun z => F z * dir (0, G x (b i)) φ z) (x, v) -
      ⟪v, b i⟫ * (F (x, v) * dir (0, G x (b i)) φ (x, v))) - ∑ i, dir (0, b i) F (x, v) * dir (0, G x (b i)) φ (x, v) := fun v => by
    rw [refM, e1, ← sum_sub_distrib, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by rw [d]; ring
  simp only [p, e2]
  have i2 : ∀ i, Integrable (fun v => dir (0, b i) (fun z => F z * dir (0, G x (b i)) φ z) (x, v) -
      ⟪v, b i⟫ * (F (x, v) * dir (0, G x (b i)) φ (x, v))) (stdGaussian E) := fun i => (k i).2.1.sub (k i).1
  rw [integral_sub (integrable_finsetSum _ fun i _ => i2 i) i1, integral_finsetSum _ fun i _ => i2 i]
  have z0 : ∀ i, ∫ v, (dir (0, b i) (fun z => F z * dir (0, G x (b i)) φ z) (x, v) -
      ⟪v, b i⟫ * (F (x, v) * dir (0, G x (b i)) φ (x, v))) ∂stdGaussian E = 0 := fun i => by
    rw [integral_sub (k i).2.1 (k i).1, (k i).2.2, sub_self]
  rw [sum_eq_zero fun i _ => z0 i, zero_sub]

/-- The generator with a friction matrix against a function of the class. -/
theorem genM_form (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (sG : SC V fun z : E × E => G z.1)
    {φ F g : E × E → ℝ} (h : SC V φ) (hF : SC V F) (sg : SC V g) (e : ∀ z, genM s G φ z = g z) :
    ∫ z, F z * g z ∂pr.prod (stdGaussian E) = ∫ z, F z * gen s 0 φ z ∂pr.prod (stdGaussian E) -
      ∫ z, ⟪gv φ z, G z.1 (gv F z)⟫ ∂pr.prod (stdGaussian E) := by
  have := P.prob
  have V0 := Q.nonneg
  have r : ∀ z, F z * refM G φ z = F z * g z - F z * gen s 0 φ z := fun z => by rw [← e, genM, gen_zero V0 h]; ring
  have i1 : Integrable (fun z => F z * g z) (pr.prod (stdGaussian E)) := P.int _ (SC_mul V0 hF sg)
  have i2 : Integrable (fun z => F z * gen s 0 φ z) (pr.prod (stdGaussian E)) := by
    simp only [gen_zero V0 h]; exact P.int _ (SC_mul V0 hF (T_sc Q scs h))
  have i3 : Integrable (fun z => F z * refM G φ z) (pr.prod (stdGaussian E)) := (i1.sub i2).congr (.of_forall fun z => (r z).symm)
  have i4 : Integrable (fun z => ⟪gv φ z, G z.1 (gv F z)⟫) (pr.prod (stdGaussian E)) :=
    P.int _ (SC_inner V0 (SC_gv V0 h) (SC.app sG (SC_gv V0 hF)))
  have k : ∫ z, F z * refM G φ z ∂pr.prod (stdGaussian E) = -∫ z, ⟪gv φ z, G z.1 (gv F z)⟫ ∂pr.prod (stdGaussian E) := by
    rw [integral_prod _ i3, integral_prod _ i4, ← integral_neg]
    exact integral_congr_ae (.of_forall fun x => refM_ibp Q h hF x)
  simp only [r] at k
  rw [integral_sub i1 i2] at k
  linarith

variable {φ : E × E → ℝ} {f u w : E → ℝ} {c : ℝ} {X : E → E}

theorem right_sc (hV : ∀ z, 0 ≤ V z) (tf : SC V fun z : E × E => f z.1) (c : ℝ) : SC V fun z : E × E => f z.1 - c := by
  simpa [sub_eq_add_neg] using tf.add (SC.const hV (-c))

/-- **Test function `u(x)`.** `E_π [(f - c) u] = - E [∇_v φ · ∇u]` for every friction matrix. -/
theorem genM_test (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (sG : SC V fun z : E × E => G z.1) (h : Test V Γ φ) (e : ∀ z, genM s G φ z = f z.1 - c) (tf : SC V fun z : E × E => f z.1)
    (t : Test V Γ fun z : E × E => u z.1) :
    ∫ x, (f x - c) * u x ∂pr = -∫ z, fderiv ℝ u z.1 (gv φ z) ∂pr.prod (stdGaussian E) := by
  have g0 : ∀ z, gv (fun z : E × E => u z.1) z = 0 := fun z => by
    refine ext_inner_right ℝ fun w => ?_
    rw [gv_inner, (pos_fd (diff_of t.1) z).fderiv]; simp
  have k := genM_form Q P scs sG h.1 t.1 (right_sc Q.nonneg tf c) e
  have q : ∀ z, ⟪gv φ z, gv (fun z : E × E => fderiv ℝ u z.1 z.2) z⟫ = fderiv ℝ u z.1 (gv φ z) := fun z => by
    rw [real_inner_comm, gvG_inner (smooth_of t.1)]
  rw [low_form Q P scs ps h t 0, mean_fst P fun x => u x * (f x - c)] at k
  simp only [g0, map_zero, inner_zero_right, integral_zero, sub_zero, q] at k
  simp only [mul_comm (f _ - c)]
  exact k

/-- **Test function `φ`.** `E [φ (f - c)] = - E [∇_v φ · G ∇_v φ]`. -/
theorem genM_energy (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (sG : SC V fun z : E × E => G z.1) (h : Test V Γ φ) (e : ∀ z, genM s G φ z = f z.1 - c) (tf : SC V fun z : E × E => f z.1) :
    ∫ z, φ z * (f z.1 - c) ∂pr.prod (stdGaussian E) = -∫ z, ⟪gv φ z, G z.1 (gv φ z)⟫ ∂pr.prod (stdGaussian E) := by
  have k := genM_form Q P scs sG h.1 h.1 (right_sc Q.nonneg tf c) e
  have l := form Q P scs ps h h 0
  linarith

/-- The transport against `v · X(x)`. -/
theorem field_form (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (h : Test V Γ φ) (sX : SC V fun z : E × E => X z.1) (pX : ∀ g ∈ Γ, ∀ x, X (x + g) = X x) :
    ∫ z, φ z * pdiv s X z.1 ∂pr.prod (stdGaussian E) + ∫ z, ⟪X z.1, z.2⟫ * gen s 0 φ z ∂pr.prod (stdGaussian E) =
      -∫ z, ⟪gv φ z, fderiv ℝ X z.1 z.2⟫ ∂pr.prod (stdGaussian E) := by
  have := P.prob
  have V0 := Q.nonneg
  have cX := field_smooth sX
  have sD : SC V fun z : E × E => fderiv ℝ X z.1 := ExplFull.SC_pos V0 sX (cX.differentiable (by simp))
  have sDv : SC V fun z : E × E => fderiv ℝ X z.1 z.2 := SC.app sD (SC_snd Q)
  have tF := field_test_fn Q sX pX
  have k := form Q P scs ps h tF 0
  have gF : ∀ z, φ z * gen s 0 (fun z : E × E => ⟪X z.1, z.2⟫) z =
      φ z * (⟪z.2, fderiv ℝ X z.1 z.2⟫ - trc (fderiv ℝ X z.1)) + φ z * pdiv s X z.1 := fun z => by
    rw [gen_zero V0 tF.1, field_fd cX, pdiv, real_inner_comm (X z.1)]; ring
  have i1 : Integrable (fun z : E × E => φ z * (⟪z.2, fderiv ℝ X z.1 z.2⟫ - trc (fderiv ℝ X z.1))) (pr.prod (stdGaussian E)) := by
    have := P.int _ (SC_mul V0 h.1 ((SC_inner V0 (SC_snd Q) sDv).add ((SC_trc V0 sD).smul (-1))))
    refine this.congr (.of_forall fun z => ?_)
    simp only [smul_eq_mul]; ring
  have i2 : Integrable (fun z : E × E => φ z * pdiv s X z.1) (pr.prod (stdGaussian E)) :=
    P.int _ (SC_mul V0 h.1 ((SC_trc V0 sD).add (SC_inner V0 scs sX)))
  have i3 : Integrable (fun z : E × E => ⟪gv φ z, fderiv ℝ X z.1 z.2⟫) (pr.prod (stdGaussian E)) :=
    P.int _ (SC_inner V0 (SC_gv V0 h.1) sDv)
  have j : ∫ z : E × E, φ z * (⟪z.2, fderiv ℝ X z.1 z.2⟫ - trc (fderiv ℝ X z.1)) ∂pr.prod (stdGaussian E) =
      ∫ z, ⟪gv φ z, fderiv ℝ X z.1 z.2⟫ ∂pr.prod (stdGaussian E) := by
    rw [integral_prod _ i1, integral_prod _ i3]
    refine integral_congr_ae (.of_forall fun x => ?_)
    obtain ⟨-, -, l⟩ := lin_ibp (.of_quad Q) h.1 x (fderiv ℝ X x)
    refine Eq.trans (integral_congr_ae (.of_forall fun v => ?_)) (l.symm.trans (integral_congr_ae (.of_forall fun v => ?_)))
    · simp only; ring
    · simp only [gv_inner]
  simp only [gF] at k
  rw [integral_add i1 i2, j] at k
  linarith

/-- **Test function `v · X(x)`.** `E [φ (∇ · X + s · X)] = - E [∇_v φ · (G X + DX v)]` for every field `X(x)`. -/
theorem genM_field (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (sG : SC V fun z : E × E => G z.1) (h : Test V Γ φ) (e : ∀ z, genM s G φ z = f z.1 - c) (tf : SC V fun z : E × E => f z.1)
    (sX : SC V fun z : E × E => X z.1) (pX : ∀ g ∈ Γ, ∀ x, X (x + g) = X x) :
    ∫ z, φ z * pdiv s X z.1 ∂pr.prod (stdGaussian E) =
      -∫ z, ⟪gv φ z, G z.1 (X z.1) + fderiv ℝ X z.1 z.2⟫ ∂pr.prod (stdGaussian E) := by
  have := P.prob
  have V0 := Q.nonneg
  have cX := field_smooth sX
  have sg := right_sc V0 tf c
  have tF := field_test_fn Q sX pX
  have k := genM_form Q P scs sG h.1 tF.1 sg e
  have l := field_form Q P scs ps h sX pX
  have z0 : ∫ z : E × E, ⟪X z.1, z.2⟫ * (f z.1 - c) ∂pr.prod (stdGaussian E) = 0 := by
    rw [integral_prod _ (P.int _ (SC_mul V0 tF.1 sg))]
    refine integral_eq_zero_of_ae (.of_forall fun x => ?_)
    simp only
    rw [integral_mul_const]
    have := lin_mean (innerSL ℝ (X x))
    simp only [innerSL_apply_apply] at this
    rw [this, zero_mul]; rfl
  simp only [field_gv cX] at k
  have i1 : Integrable (fun z => ⟪gv φ z, G z.1 (X z.1)⟫) (pr.prod (stdGaussian E)) :=
    P.int _ (SC_inner V0 (SC_gv V0 h.1) (SC.app sG sX))
  have i2 : Integrable (fun z : E × E => ⟪gv φ z, fderiv ℝ X z.1 z.2⟫) (pr.prod (stdGaussian E)) :=
    P.int _ (SC_inner V0 (SC_gv V0 h.1) (SC.app (ExplFull.SC_pos V0 sX (cX.differentiable (by simp))) (SC_snd Q)))
  simp only [inner_add_right]
  rw [integral_add i1 i2]
  linarith

/-- **Integration by parts for a field of the position.** `E_π [w (∇ · X + s · X)] = - E_π [∇w · X]`. -/
theorem div_ibp (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (sX : SC V fun z : E × E => X z.1) (pX : ∀ g ∈ Γ, ∀ x, X (x + g) = X x) (t : Test V Γ fun z : E × E => w z.1) :
    ∫ x, w x * pdiv s X x ∂pr = -∫ x, fderiv ℝ w x (X x) ∂pr := by
  have := P.prob
  have V0 := Q.nonneg
  let b := stdOrthonormalBasis ℝ E
  have g0 : ∀ z, gv (fun z : E × E => w z.1) z = 0 := fun z => by
    refine ext_inner_right ℝ fun a => ?_
    rw [gv_inner, (pos_fd (diff_of t.1) z).fderiv]; simp
  have gw : ∀ z, gen s 0 (fun z : E × E => w z.1) z = fderiv ℝ w z.1 z.2 := fun z => by
    rw [gen_zero V0 t.1, (pos_fd (diff_of t.1) z).fderiv]; simp
  have k := field_form Q P scs ps t sX pX
  simp only [g0, inner_zero_left, integral_zero, neg_zero, gw] at k
  rw [mean_fst P fun x => w x * pdiv s X x, integral_prod _ (P.int _ (SC_mul V0 (field_test_fn Q sX pX).1 (test_G Q t).1))] at k
  have m : ∀ x, ∫ v, ⟪X x, v⟫ * fderiv ℝ w x v ∂stdGaussian E = fderiv ℝ w x (X x) := fun x => by
    obtain ⟨-, k3⟩ := gauss_second ((innerSL ℝ (X x)).smulRight (fderiv ℝ w x))
    simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul, innerSL_apply_apply] at k3
    rw [k3]
    have := congrArg (fderiv ℝ w x) (b.sum_repr' (X x))
    simp only [_root_.map_sum, map_smul, smul_eq_mul] at this
    rw [← this]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm]
  simp only [m] at k
  linarith

end RTS.DuoMatrix
