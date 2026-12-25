import RTS.Accuracy.BiasSize.IndependentDrawsField
import RTS.Accuracy.BiasSize.FullGradientTermGradient
import RTS.Bias.Overdamped.OverdampedPoisson
import RTS.Accuracy.GrowingNoise.GrowthTheorem

/-!
# The overdamped generator, Bochner's formula and the Poincaré inequality (paper: `prop:bias-size`)

For functions of the position let `Λψ = Δψ + s · ∇ψ`, which is `OverStep.gen s ψ`, and let `π` be the target with score `s = -∇L`.
* `ibp`: `E_π [∇u · ∇w + u Λw] = 0`.
* `bochner`: `E_π [|Hess ψ|² + ⟨H ∇ψ, ∇ψ⟩] = E_π (Λψ)²` with `H = Hess L`.
* `solv_space`: `Λψ = g - E_π g` has a solution in the class for every smooth `g` with compact support, in every dimension.
* `dual_bound`: if `|E_π [r Λψ]| ≤ M |Λψ|` for all `ψ` in the class, then `|r - E_π r| ≤ M` in `L²(π)`.
* `poinc`: if `H ≥ m > 0`, then `Var_π g ≤ E_π |∇g|² / m`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff ENNReal

namespace RTS.HypoBoch

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad GrowExpand
open ChainBounds (Force)
open ChainGenerator (gauss_second)
open OverDeriv (Cx)

section density
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A bound against all smooth functions with compact support is a bound in `L²`. -/
theorem dense_bound {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {r : E → ℝ} (hr : MemLp r 2 μ) {M : ℝ} (M0 : 0 ≤ M)
    (h : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → |∫ x, r x * g x ∂μ| ≤ M * √(∫ x, g x ^ 2 ∂μ)) :
    √(∫ x, r x ^ 2 ∂μ) ≤ M := by
  obtain ⟨R, hR⟩ : ∃ R : Lp ℝ 2 μ, R = hr.toLp r := ⟨_, rfl⟩
  have nr : ∀ {u : E → ℝ} (hu : MemLp u 2 μ), ‖hu.toLp u‖ = √(∫ x, u x ^ 2 ∂μ) := fun {u} hu => by
    rw [← sqrt_sq (norm_nonneg (hu.toLp u)), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hx
    rw [hx]; simp [pow_two]
  have inn : ∀ {u : E → ℝ} (hu : MemLp u 2 μ), ⟪R, hu.toLp u⟫ = ∫ x, r x * u x ∂μ := fun {u} hu => by
    rw [hR, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hr.coeFn_toLp, hu.coeFn_toLp] with x h1 h2
    rw [h1, h2]; simp [mul_comm]
  have cl : IsClosed {F : Lp ℝ 2 μ | |⟪R, F⟫| ≤ M * ‖F‖} := isClosed_le (by fun_prop) (by fun_prop)
  have all : ∀ F : Lp ℝ 2 μ, |⟪R, F⟫| ≤ M * ‖F‖ := fun F => by
    have d := MeasureTheory.Lp.dense_hasCompactSupport_contDiff (E := E) (F := ℝ) (μ := μ) (p := 2) (by norm_num)
    refine cl.closure_subset_iff.mpr ?_ (d F)
    rintro F ⟨g, e, cs, cg⟩
    have mg : MemLp g 2 μ := cg.continuous.memLp_of_hasCompactSupport cs
    have eF : F = mg.toLp g := Lp.ext (e.trans mg.coeFn_toLp.symm)
    change |⟪R, F⟫| ≤ M * ‖F‖
    rw [eF, inn mg, nr mg]; exact h g cg cs
  have k := all R
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at k
  rw [← nr hr, ← hR]
  rcases (norm_nonneg R).eq_or_lt with z | z
  · rw [← z]; exact M0
  · nlinarith

omit [FiniteDimensional ℝ E] [BorelSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
/-- The variance is the second moment minus the square of the mean. -/
theorem center {μ : Measure E} [IsProbabilityMeasure μ] {h : E → ℝ} (h2 : MemLp h 2 μ) :
    ∫ x, (h x - ∫ y, h y ∂μ) ^ 2 ∂μ = ∫ x, h x ^ 2 ∂μ - (∫ x, h x ∂μ) ^ 2 := by
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ y, h y ∂μ := ⟨_, rfl⟩
  have i1 : Integrable h μ := h2.integrable (by norm_num)
  have i2 : Integrable (fun x => h x ^ 2) μ := h2.integrable_sq
  have e : ∀ x, (h x - c) ^ 2 = h x ^ 2 - (2 * c * h x - c ^ 2) := fun x => by ring
  have e1 : ∫ x, (h x ^ 2 - (2 * c * h x - c ^ 2)) ∂μ = ∫ x, h x ^ 2 ∂μ - ∫ x, (2 * c * h x - c ^ 2) ∂μ :=
    integral_sub i2 ((i1.const_mul _).sub (integrable_const _))
  have e2 : ∫ x, (2 * c * h x - c ^ 2) ∂μ = ∫ x, 2 * c * h x ∂μ - ∫ _, c ^ 2 ∂μ :=
    integral_sub (i1.const_mul _) (integrable_const _)
  rw [← hc]
  simp only [e]
  rw [e1, e2, integral_const_mul, ← hc]
  simp; ring

omit [FiniteDimensional ℝ E] [BorelSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem mem_center {μ : Measure E} [IsProbabilityMeasure μ] {h : E → ℝ} (h2 : MemLp h 2 μ) (c : ℝ) :
    MemLp (fun x => h x - c) 2 μ := h2.sub (memLp_const c)

end density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E × E → ℝ} {Γ : Set E}
  {Cv γ : ℝ} {s : E → E} {H : E → E →L[ℝ] E}

section calculus

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem pos_fd [NormedSpace ℝ E] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {u : E → G} (hu : Differentiable ℝ u) (z : E × E) :
    HasFDerivAt (fun z : E × E => u z.1) ((fderiv ℝ u z.1).comp (ContinuousLinearMap.fst ℝ E E)) z :=
  ((hu z.1).hasFDerivAt).comp z hasFDerivAt_fst

omit [FiniteDimensional ℝ E] in
theorem smooth_of {u : E → ℝ} (h : SC V fun z : E × E => u z.1) : ContDiff ℝ ∞ u := by
  have : u = (fun z : E × E => u z.1) ∘ fun x => (x, (0 : E)) := rfl
  rw [this]; exact h.1.comp (by fun_prop)

omit [FiniteDimensional ℝ E] in
theorem diff_of {u : E → ℝ} (h : SC V fun z : E × E => u z.1) : Differentiable ℝ u :=
  (smooth_of h).differentiable (by simp)

/-- Derivatives of functions of the position in the class. -/
theorem test_d (hV : ∀ z, 0 ≤ V z) {u : E → ℝ} (h : Test V Γ fun z : E × E => u z.1) (e : E) :
    Test V Γ fun z : E × E => dir e u z.1 := by
  have := test_dir hV h (e, 0)
  refine cast (congrArg (Test V Γ) (funext fun z => ?_)) this
  change fderiv ℝ (fun z : E × E => u z.1) z (e, 0) = _
  rw [(pos_fd (diff_of h.1) z).fderiv]; simp [dir]

theorem test_mul (hV : ∀ z, 0 ≤ V z) {f g : E × E → ℝ} (hf : Test V Γ f) (hg : Test V Γ g) : Test V Γ fun z => f z * g z :=
  ⟨SC_mul hV hf.1 hg.1, fun c hc z => by simp only [hf.2 c hc z, hg.2 c hc z]⟩

omit [FiniteDimensional ℝ E] in
theorem second_dir {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (a c x : E) : dir a (dir c u) x = fderiv ℝ (fderiv ℝ u) x a c := by
  have := fderiv_along (Y := fun _ : E => c) hu contDiff_const x a
  change fderiv ℝ (fun y => fderiv ℝ u y c) x a = _
  rw [this]; simp

theorem lap_dir {u : E → ℝ} (hu : ContDiff ℝ ∞ u) (x : E) :
    OverStep.lap u x = ∑ i, dir (stdOrthonormalBasis ℝ E i) (dir (stdOrthonormalBasis ℝ E i) u) x :=
  sum_congr rfl fun i _ => (second_dir hu _ _ x).symm

theorem test_L (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x) {u : E → ℝ}
    (h : Test V Γ fun z : E × E => u z.1) : Test V Γ fun z : E × E => OverStep.gen s u z.1 := by
  have V0 := Q.nonneg
  have a : Test V Γ (along (fun z : E × E => ((s z.1, 0) : E × E)) fun z : E × E => u z.1) :=
    ⟨h.1.along (SC.clm V0 (ContinuousLinearMap.inl ℝ E E) scs), along_inv h.2 fun g hg z => by simp [ps g hg]⟩
  have b : Test V Γ (∑ i, fun z : E × E => dir (stdOrthonormalBasis ℝ E i) (dir (stdOrthonormalBasis ℝ E i) u) z.1) :=
    (TS V0 Γ).sum_mem fun i _ => test_d V0 (test_d V0 h _) _
  refine cast (congrArg (Test V Γ) (funext fun z => ?_)) ((TS V0 Γ).add_mem a b)
  rw [Pi.add_apply, Finset.sum_apply, OverStep.gen, lap_dir (smooth_of h.1), along, (pos_fd (diff_of h.1) z).fderiv]
  simp

theorem norm_d (u : E → ℝ) (x : E) : ∑ i, dir (stdOrthonormalBasis ℝ E i) u x ^ 2 = ‖fderiv ℝ u x‖ ^ 2 := by
  have g : ∀ v, fderiv ℝ u x v = ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x), v⟫ := fun v => by
    rw [InnerProductSpace.toDual_symm_apply]
  rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ u x),
    ← (stdOrthonormalBasis ℝ E).sum_sq_norm_inner_left]
  refine sum_congr rfl fun i _ => ?_
  rw [dir, g, Real.norm_eq_abs, sq_abs]

/-- **The commutator** of a derivative and `Λ`. -/
theorem comm (hs : ∀ x, HasFDerivAt s (-(H x)) x) (cs : ContDiff ℝ ∞ s) {ψ : E → ℝ} (h : ContDiff ℝ ∞ ψ) (e x : E) :
    OverStep.gen s (dir e ψ) x = dir e (OverStep.gen s ψ) x + fderiv ℝ ψ x (H x e) := by
  let b := stdOrthonormalBasis ℝ E
  have e1 : OverStep.gen s ψ = fun x => fderiv ℝ ψ x (s x) + ∑ i, dir (b i) (dir (b i) ψ) x :=
    funext fun x => by rw [OverStep.gen, lap_dir h]
  have d1 : DifferentiableAt ℝ (fun x => fderiv ℝ ψ x (s x)) x :=
    (((h.fderiv_right (m := ∞) (by simp)).clm_apply cs).differentiable (by simp)).differentiableAt
  have d2 : ∀ i, DifferentiableAt ℝ (dir (b i) (dir (b i) ψ)) x := fun i =>
    ((contDiff_dir _ (contDiff_dir _ h)).differentiable (by simp)).differentiableAt
  have l : dir e (OverStep.gen s ψ) x =
      fderiv ℝ (fderiv ℝ ψ) x e (s x) + fderiv ℝ ψ x (fderiv ℝ s x e) + ∑ i, dir e (dir (b i) (dir (b i) ψ)) x := by
    rw [dir, e1, fderiv_fun_add d1 (DifferentiableAt.fun_sum fun i _ => d2 i), _root_.add_apply, fderiv_along h cs,
      fderiv_fun_sum fun i _ => d2 i, _root_.sum_apply]
    rfl
  have t : ∀ i, dir e (dir (b i) (dir (b i) ψ)) x = dir (b i) (dir (b i) (dir e ψ)) x := fun i => by
    rw [dir_symm (contDiff_dir _ h)]
    have : dir e (dir (b i) ψ) = dir (b i) (dir e ψ) := funext fun y => dir_symm h _ _ y
    rw [this]
  have k : fderiv ℝ (dir e ψ) x (s x) = fderiv ℝ (fderiv ℝ ψ) x e (s x) := by
    have := second_dir h (s x) e x
    rw [dir] at this
    rw [this]; exact (h.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  rw [l, OverStep.gen, lap_dir (contDiff_dir e h), k, (hs x).fderiv]
  simp only [t, _root_.neg_apply, map_neg]; ring

end calculus

section mean
variable [MeasurableSpace E] [BorelSpace E] {pr : Measure E}

omit [BorelSpace E] in
/-- Functions of the position in the class are integrable. -/
theorem int1 (P : Prd V Γ s pr) {F : E → ℝ} (h : SC V fun z : E × E => F z.1) : Integrable F pr := by
  have := P.prob
  have i := (P.int _ h).integral_prod_left
  simpa using i

theorem mem1 (Q : Quad V Cv) (P : Prd V Γ s pr) {F : E → ℝ} (h : SC V fun z : E × E => F z.1) : MemLp F 2 pr := by
  refine (memLp_two_iff_integrable_sq (smooth_of h).continuous.aestronglyMeasurable).mpr (int1 P ?_)
  simp only [pow_two]; exact SC_mul Q.nonneg h h

omit [MeasurableSpace E] [BorelSpace E] in
/-- The derivative along the transport of the reference dynamics. -/
theorem T_sc (Q : Quad V Cv) (scs : SC V fun z : E × E => s z.1) {φ : E × E → ℝ} (h : SC V φ) :
    SC V fun z => fderiv ℝ φ z (z.2, s z.1) := h.along (ExplFull.pair_sc Q.nonneg (SC_snd Q) scs)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The function `v · ∇w(x)`. -/
theorem test_G (Q : Quad V Cv) {w : E → ℝ} (h : Test V Γ fun z : E × E => w z.1) :
    Test V Γ fun z : E × E => fderiv ℝ w z.1 z.2 := by
  have a : Test V Γ (along (fun z : E × E => ((z.2, 0) : E × E)) fun z : E × E => w z.1) :=
    ⟨h.1.along (SC.clm Q.nonneg (ContinuousLinearMap.inl ℝ E E) (SC_snd Q)), along_inv h.2 fun g hg z => by simp⟩
  refine cast (congrArg (Test V Γ) (funext fun z => ?_)) a
  rw [along, (pos_fd (diff_of h.1) z).fderiv]; simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem G_fd {w : E → ℝ} (hw : ContDiff ℝ ∞ w) (z c : E × E) :
    HasFDerivAt (fun z : E × E => fderiv ℝ w z.1 z.2) (fderiv ℝ (fun z : E × E => fderiv ℝ w z.1 z.2) z) z ∧
    fderiv ℝ (fun z : E × E => fderiv ℝ w z.1 z.2) z c = fderiv ℝ (fderiv ℝ w) z.1 c.1 z.2 + fderiv ℝ w z.1 c.2 := by
  have d : Differentiable ℝ (fderiv ℝ w) := (hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have k := (pos_fd d z).clm_apply (hasFDerivAt_snd (𝕜 := ℝ) (E := E) (F := E) (p := z))
  refine ⟨k.differentiableAt.hasFDerivAt, ?_⟩
  rw [k.fderiv]; simp [add_comm]

/-- **Integration by parts under the target**, from the invariance of the reference law under the transport. -/
theorem ibp (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) {u w : E → ℝ}
    (hu : Test V Γ fun z : E × E => u z.1) (hw : Test V Γ fun z : E × E => w z.1) :
    ∫ x, (∑ i, dir (stdOrthonormalBasis ℝ E i) u x * dir (stdOrthonormalBasis ℝ E i) w x + u x * OverStep.gen s w x) ∂pr = 0 := by
  have := P.prob
  have t := test_mul Q.nonneg hu (test_G Q hw)
  have cw := smooth_of hw.1
  have e : ∀ z : E × E, fderiv ℝ (fun z : E × E => u z.1 * fderiv ℝ w z.1 z.2) z (z.2, s z.1) =
      fderiv ℝ u z.1 z.2 * fderiv ℝ w z.1 z.2 +
        u z.1 * (fderiv ℝ (fderiv ℝ w) z.1 z.2 z.2 + fderiv ℝ w z.1 (s z.1)) := fun z => by
    obtain ⟨g1, g2⟩ := G_fd cw z (z.2, s z.1)
    have k : HasFDerivAt (fun z : E × E => u z.1 * fderiv ℝ w z.1 z.2) _ z := (pos_fd (diff_of hu.1) z).mul g1
    rw [k.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, g2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst']
    ring
  have sc := P.score _ t
  have I := P.int _ (T_sc Q scs t.1)
  rw [integral_prod _ I] at sc
  rw [← sc]
  refine integral_congr_ae (.of_forall fun x => ?_)
  obtain ⟨B, hB⟩ : ∃ B : E →L[ℝ] E →L[ℝ] ℝ, B = (fderiv ℝ u x).smulRight (fderiv ℝ w x) + u x • fderiv ℝ (fderiv ℝ w) x := ⟨_, rfl⟩
  obtain ⟨i, k⟩ := gauss_second B
  have e' : ∀ v, fderiv ℝ (fun z : E × E => u z.1 * fderiv ℝ w z.1 z.2) (x, v) (v, s x) = B v v + u x * fderiv ℝ w x (s x) :=
    fun v => by
      rw [e (x, v), hB]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]; ring
  simp only [e']
  rw [integral_add i (integrable_const _), k, integral_const, hB]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, sum_add_distrib,
    ← mul_sum, probReal_univ, one_mul, OverStep.gen, OverStep.lap, dir]
  ring

/-- `Λψ` has mean zero. -/
theorem mean_L (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) {ψ : E → ℝ}
    (h : Test V Γ fun z : E × E => ψ z.1) : ∫ x, OverStep.gen s ψ x ∂pr = 0 := by
  have := ibp Q P scs (u := fun _ => 1) ⟨SC.const Q.nonneg 1, fun _ _ _ => rfl⟩ h
  simpa [dir] using this

omit [MeasurableSpace E] [BorelSpace E] in
/-- Bochner's formula at one point, as a sum of integrands of `ibp`. -/
theorem boch_pt (hs : ∀ x, HasFDerivAt s (-(H x)) x) (cs : ContDiff ℝ ∞ s) {ψ : E → ℝ} (h : ContDiff ℝ ∞ ψ) (x : E) :
    ∑ i, ∑ j, dir (stdOrthonormalBasis ℝ E j) (dir (stdOrthonormalBasis ℝ E i) ψ) x ^ 2 +
      ∑ i, dir (stdOrthonormalBasis ℝ E i) ψ x * fderiv ℝ ψ x (H x (stdOrthonormalBasis ℝ E i)) =
    (∑ i, (∑ j, dir (stdOrthonormalBasis ℝ E j) (dir (stdOrthonormalBasis ℝ E i) ψ) x *
        dir (stdOrthonormalBasis ℝ E j) (dir (stdOrthonormalBasis ℝ E i) ψ) x +
        dir (stdOrthonormalBasis ℝ E i) ψ x * OverStep.gen s (dir (stdOrthonormalBasis ℝ E i) ψ) x) -
      (∑ j, dir (stdOrthonormalBasis ℝ E j) (OverStep.gen s ψ) x * dir (stdOrthonormalBasis ℝ E j) ψ x +
        OverStep.gen s ψ x * OverStep.gen s ψ x)) + OverStep.gen s ψ x ^ 2 := by
  have e : ∑ i, dir (stdOrthonormalBasis ℝ E i) ψ x * dir (stdOrthonormalBasis ℝ E i) (OverStep.gen s ψ) x =
      ∑ i, dir (stdOrthonormalBasis ℝ E i) (OverStep.gen s ψ) x * dir (stdOrthonormalBasis ℝ E i) ψ x :=
    sum_congr rfl fun i _ => mul_comm _ _
  simp only [comm hs cs h, mul_add, sum_add_distrib, e, ← pow_two]
  ring

/-- **Bochner's formula** in the mean. -/
theorem bochner (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (hs : ∀ x, HasFDerivAt s (-(H x)) x) (cs : ContDiff ℝ ∞ s) {ψ : E → ℝ} (h : Test V Γ fun z : E × E => ψ z.1) :
    Integrable (fun x => ∑ i, ∑ j, dir (stdOrthonormalBasis ℝ E j) (dir (stdOrthonormalBasis ℝ E i) ψ) x ^ 2 +
      ∑ i, dir (stdOrthonormalBasis ℝ E i) ψ x * fderiv ℝ ψ x (H x (stdOrthonormalBasis ℝ E i))) pr ∧
    ∫ x, (∑ i, ∑ j, dir (stdOrthonormalBasis ℝ E j) (dir (stdOrthonormalBasis ℝ E i) ψ) x ^ 2 +
      ∑ i, dir (stdOrthonormalBasis ℝ E i) ψ x * fderiv ℝ ψ x (H x (stdOrthonormalBasis ℝ E i))) ∂pr =
      ∫ x, OverStep.gen s ψ x ^ 2 ∂pr := by
  have V0 := Q.nonneg
  have cψ := smooth_of h.1
  have tL := test_L Q scs ps h
  have sc : ∀ {u w : E → ℝ}, Test V Γ (fun z : E × E => u z.1) → Test V Γ (fun z : E × E => w z.1) →
      Integrable (fun x => ∑ i, dir (stdOrthonormalBasis ℝ E i) u x * dir (stdOrthonormalBasis ℝ E i) w x +
        u x * OverStep.gen s w x) pr := fun {u w} hu hw =>
    int1 P ((SC.sum _ V0 fun i _ => SC_mul V0 (test_d V0 hu _).1 (test_d V0 hw _).1).add
      (SC_mul V0 hu.1 (test_L Q scs ps hw).1))
  have i1 := fun i => sc (test_d V0 h (stdOrthonormalBasis ℝ E i)) (test_d V0 h (stdOrthonormalBasis ℝ E i))
  have i1' := integrable_finsetSum univ fun i _ => i1 i
  have i2 := sc tL h
  have i3 : Integrable (fun x => OverStep.gen s ψ x ^ 2) pr := by
    simp only [pow_two]; exact int1 P (SC_mul V0 tL.1 tL.1)
  simp only [boch_pt hs cs cψ]
  refine ⟨(i1'.sub i2).add i3, ?_⟩
  refine (integral_add (i1'.sub i2) i3).trans ?_
  rw [integral_sub' i1' i2, integral_finsetSum _ fun i _ => i1 i, ibp Q P scs tL h,
    sum_eq_zero fun i _ => ibp Q P scs (test_d V0 h (stdOrthonormalBasis ℝ E i)) (test_d V0 h (stdOrthonormalBasis ℝ E i))]
  ring

/-- The mean square of the second derivatives. -/
noncomputable def hs2 (ψ : E → ℝ) (x : E) : ℝ :=
  ∑ i, ∑ j, dir (stdOrthonormalBasis ℝ E j) (dir (stdOrthonormalBasis ℝ E i) ψ) x ^ 2

omit [MeasurableSpace E] [BorelSpace E] in
theorem hs2_nonneg (ψ : E → ℝ) (x : E) : 0 ≤ hs2 ψ x := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

omit [MeasurableSpace E] [BorelSpace E] in
theorem hs2_sc (hV : ∀ z, 0 ≤ V z) {ψ : E → ℝ} (h : Test V Γ fun z : E × E => ψ z.1) : SC V fun z : E × E => hs2 ψ z.1 := by
  refine SC.sum _ hV fun i _ => SC.sum _ hV fun j _ => ?_
  have := (test_d hV (test_d hV h (stdOrthonormalBasis ℝ E i)) (stdOrthonormalBasis ℝ E j)).1
  simp only [pow_two]; exact SC_mul hV this this

omit [MeasurableSpace E] [BorelSpace E] in
theorem d2_sc (hV : ∀ z, 0 ≤ V z) {ψ : E → ℝ} (h : Test V Γ fun z : E × E => ψ z.1) :
    SC V fun z : E × E => ‖fderiv ℝ ψ z.1‖ ^ 2 := by
  simp only [← norm_d]
  refine SC.sum _ hV fun i _ => ?_
  have := (test_d hV h (stdOrthonormalBasis ℝ E i)).1
  simp only [pow_two]; exact SC_mul hV this this

/-- **The bound from Bochner's formula** for `Hess L ≥ η`. -/
theorem boch_low (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (hs : ∀ x, HasFDerivAt s (-(H x)) x) (cs : ContDiff ℝ ∞ s) {η : ℝ} (lo : ∀ x w, η * ‖w‖ ^ 2 ≤ ⟪H x w, w⟫) {ψ : E → ℝ}
    (h : Test V Γ fun z : E × E => ψ z.1) :
    ∫ x, hs2 ψ x ∂pr + η * ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂pr ≤ ∫ x, OverStep.gen s ψ x ^ 2 ∂pr := by
  let b := stdOrthonormalBasis ℝ E
  have V0 := Q.nonneg
  have i1 := int1 P (hs2_sc V0 h)
  have i2 := int1 P (F := fun x => ‖fderiv ℝ ψ x‖ ^ 2) (d2_sc V0 h)
  have sL := (test_L Q scs ps h).1
  have pt : ∀ x, η * ‖fderiv ℝ ψ x‖ ^ 2 ≤ ∑ i, dir (b i) ψ x * fderiv ℝ ψ x (H x (b i)) := fun x => by
    obtain ⟨g, hg⟩ : ∃ g, g = ∑ i, dir (b i) ψ x • b i := ⟨_, rfl⟩
    have gi : ∀ v, ⟪g, v⟫ = fderiv ℝ ψ x v := fun v => by
      have e := congrArg (fderiv ℝ ψ x) (b.sum_repr' v)
      rw [_root_.map_sum] at e
      rw [← e, hg, sum_inner]
      refine sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, map_smul, conj_trivial, smul_eq_mul, mul_comm]; rfl
    have ng : ‖g‖ ^ 2 = ‖fderiv ℝ ψ x‖ ^ 2 := by
      rw [← norm_d, ← real_inner_self_eq_norm_sq, gi, hg, _root_.map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, pow_two]; rfl
    have e : ∑ i, dir (b i) ψ x * fderiv ℝ ψ x (H x (b i)) = ⟪H x g, g⟫ := by
      rw [real_inner_comm, gi, hg, _root_.map_sum, _root_.map_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, smul_eq_mul]
    rw [e, ← ng]; exact lo x g
  obtain ⟨boi, boc⟩ := bochner Q P scs ps hs cs h
  have i4 : Integrable (fun x => OverStep.gen s ψ x ^ 2) pr := by simp only [pow_two]; exact int1 P (SC_mul V0 sL sL)
  have i5 : Integrable (fun x => ∑ i, dir (b i) ψ x * fderiv ℝ ψ x (H x (b i))) pr := by
    have k := boi.sub i1
    refine k.congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply, hs2, b]; ring
  rw [← integral_const_mul, ← integral_add i1 (i2.const_mul η), ← boc]
  refine integral_mono (i1.add (i2.const_mul η)) (i1.add i5) fun x => ?_
  exact add_le_add le_rfl (pt x)

/-- The mean of `u Λw` is bounded by the norms of the gradients. -/
theorem cs_d (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    {u w : E → ℝ} (hu : Test V Γ fun z : E × E => u z.1) (hw : Test V Γ fun z : E × E => w z.1) :
    |∫ x, u x * OverStep.gen s w x ∂pr| ≤ √(∫ x, ‖fderiv ℝ u x‖ ^ 2 ∂pr) * √(∫ x, ‖fderiv ℝ w x‖ ^ 2 ∂pr) := by
  let b := stdOrthonormalBasis ℝ E
  have V0 := Q.nonneg
  have i1 : Integrable (fun x => ∑ i, dir (b i) u x * dir (b i) w x) pr :=
    int1 P (SC.sum _ V0 fun i _ => SC_mul V0 (test_d V0 hu _).1 (test_d V0 hw _).1)
  have i2 : Integrable (fun x => u x * OverStep.gen s w x) pr := int1 P (SC_mul V0 hu.1 (test_L Q scs ps hw).1)
  have z := ibp Q P scs hu hw
  rw [integral_add i1 i2] at z
  have e : ∫ x, u x * OverStep.gen s w x ∂pr = -∫ x, ∑ i, dir (b i) u x * dir (b i) w x ∂pr := by linarith
  have mem : ∀ {q : E → ℝ}, Test V Γ (fun z : E × E => q z.1) → MemLp (fun x => ‖fderiv ℝ q x‖) 2 pr := fun {q} hq =>
    (memLp_two_iff_integrable_sq ((smooth_of hq.1).continuous_fderiv (by simp)).norm.aestronglyMeasurable).mpr
      (int1 P (F := fun x => ‖fderiv ℝ q x‖ ^ 2) (d2_sc V0 hq))
  obtain ⟨j, k⟩ := GapSmall.cs (mem hu) (mem hw)
  rw [e, abs_neg]
  refine le_trans ?_ ((le_abs_self _).trans k)
  refine abs_integral_le_integral_abs.trans (integral_mono i1.abs j fun x => ?_)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, ← norm_d, ← norm_d]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

/-- **The gradient of a solution** of `Λψ = g` when the target has the Poincaré constant `lam`. -/
theorem grad_le (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    {lam : ℝ} (l0 : 0 < lam) (pc : ∀ g : E → ℝ, Test V Γ (fun z : E × E => g z.1) →
      ∫ x, (g x - ∫ y, g y ∂pr) ^ 2 ∂pr ≤ lam⁻¹ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂pr) {ψ : E → ℝ}
    (h : Test V Γ fun z : E × E => ψ z.1) :
    ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂pr ≤ lam⁻¹ * ∫ x, OverStep.gen s ψ x ^ 2 ∂pr := by
  have := P.prob
  let b := stdOrthonormalBasis ℝ E
  have V0 := Q.nonneg
  have tL := test_L Q scs ps h
  have i1 : Integrable (fun x => ∑ i, dir (b i) ψ x * dir (b i) ψ x) pr :=
    int1 P (SC.sum _ V0 fun i _ => SC_mul V0 (test_d V0 h _).1 (test_d V0 h _).1)
  have i2 : Integrable (fun x => ψ x * OverStep.gen s ψ x) pr := int1 P (SC_mul V0 h.1 tL.1)
  have z := ibp Q P scs h h
  rw [integral_add i1 i2] at z
  simp only [b, ← pow_two, norm_d] at z
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ y, ψ y ∂pr := ⟨_, rfl⟩
  have e : ∫ x, (ψ x - c) * OverStep.gen s ψ x ∂pr = ∫ x, ψ x * OverStep.gen s ψ x ∂pr := by
    simp only [sub_mul]
    rw [integral_sub i2 ((int1 P tL.1).const_mul c), integral_const_mul, mean_L Q P scs h]; ring
  obtain ⟨-, k⟩ := GapSmall.cs (mem_center (mem1 Q P h.1) c) (mem1 Q P tL.1)
  have p := pc ψ h
  rw [← hc] at p
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂pr := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ x, OverStep.gen s ψ x ^ 2 ∂pr := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact integral_nonneg fun _ => by positivity
  have B0 : 0 ≤ B := by rw [hB]; exact integral_nonneg fun _ => by positivity
  rw [e, ← hB] at k
  rw [← hA] at z p ⊢
  rw [← hB]
  have k1 : A ≤ √(lam⁻¹ * A) * √B := by
    calc A = |∫ x, ψ x * OverStep.gen s ψ x ∂pr| := by
            rw [show ∫ x, ψ x * OverStep.gen s ψ x ∂pr = -A by linarith, abs_neg, abs_of_nonneg A0]
      _ ≤ _ := k.trans (by gcongr)
  have k2 : A ^ 2 ≤ lam⁻¹ * A * B := by
    calc A ^ 2 ≤ (√(lam⁻¹ * A) * √B) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, sq_sqrt (by positivity), sq_sqrt B0]
  rcases A0.eq_or_lt with a | a
  · rw [← a]; positivity
  · nlinarith

/-! ### Solutions of `Λψ = g` and duality -/

/-- `Λψ = g - E_π g` has a solution in the class for every smooth `g` with compact support. -/
def Solv (V : E × E → ℝ) (Γ : Set E) (s : E → E) (pr : Measure E) : Prop :=
  ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → ∃ ψ : E → ℝ, Test V Γ (fun z : E × E => ψ z.1) ∧
    ∀ x, OverStep.gen s ψ x = g x - ∫ y, g y ∂pr

/-- **Duality.** A bound for the means of `r Λψ` bounds the standard deviation of `r`. -/
theorem dual_bound (P : Prd V Γ s pr) (sol : Solv V Γ s pr) {r : E → ℝ} (hr : MemLp r 2 pr) {M : ℝ} (M0 : 0 ≤ M)
    (h : ∀ ψ : E → ℝ, Test V Γ (fun z : E × E => ψ z.1) →
      |∫ x, r x * OverStep.gen s ψ x ∂pr| ≤ M * √(∫ x, OverStep.gen s ψ x ^ 2 ∂pr)) :
    √(∫ x, (r x - ∫ y, r y ∂pr) ^ 2 ∂pr) ≤ M := by
  have := P.prob
  refine dense_bound (mem_center hr _) M0 fun g cg sg => ?_
  obtain ⟨ψ, t, e⟩ := sol g cg sg
  have mg : MemLp g 2 pr := cg.continuous.memLp_of_hasCompactSupport sg
  have k := h ψ t
  simp only [e] at k
  rw [center mg] at k
  obtain ⟨c, hc⟩ : ∃ c, c = ∫ y, r y ∂pr := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = ∫ y, g y ∂pr := ⟨_, rfl⟩
  have i : Integrable (fun x => r x * g x) pr := hr.integrable_mul mg
  have e1 : ∫ x, (r x - c) * g x ∂pr = ∫ x, r x * (g x - d) ∂pr := by
    simp only [sub_mul, mul_sub]
    rw [integral_sub i ((mg.integrable (by norm_num)).const_mul c), integral_sub i ((hr.integrable (by norm_num)).mul_const d),
      integral_const_mul, integral_mul_const, ← hc, ← hd]
  rw [← hc, e1]
  rw [← hd] at k
  refine k.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ?_) M0)
  linarith [sq_nonneg d]

/-- **The Poincaré inequality** of a target with `Hess L ≥ m > 0`. -/
theorem poinc (Q : Quad V Cv) (P : Prd V Γ s pr) (scs : SC V fun z : E × E => s z.1) (ps : ∀ g ∈ Γ, ∀ x, s (x + g) = s x)
    (hs : ∀ x, HasFDerivAt s (-(H x)) x) (cs : ContDiff ℝ ∞ s) (sol : Solv V Γ s pr) {m : ℝ} (m0 : 0 < m)
    (lo : ∀ x w, m * ‖w‖ ^ 2 ≤ ⟪H x w, w⟫) {g : E → ℝ} (hg : Test V Γ fun z : E × E => g z.1) :
    ∫ x, (g x - ∫ y, g y ∂pr) ^ 2 ∂pr ≤ m⁻¹ * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂pr := by
  have D0 : 0 ≤ ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂pr := integral_nonneg fun _ => by positivity
  refine (sqrt_le_sqrt_iff (by positivity)).mp ?_
  refine dual_bound P sol (mem1 Q P hg.1) (sqrt_nonneg _) fun ψ t => ?_
  refine (cs_d Q P scs ps hg t).trans ?_
  have k := boch_low Q P scs ps hs cs lo t
  have k0 : 0 ≤ ∫ x, hs2 ψ x ∂pr := integral_nonneg fun x => hs2_nonneg ψ x
  obtain ⟨A, hA⟩ : ∃ A, A = ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂pr := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = ∫ x, OverStep.gen s ψ x ^ 2 ∂pr := ⟨_, rfl⟩
  rw [← hA, ← hB] at k
  have k1 : A ≤ m⁻¹ * B := by rw [inv_mul_eq_div, le_div_iff₀ m0]; linarith
  rw [← hA, ← hB]
  calc _ ≤ √(∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂pr) * √(m⁻¹ * B) := by gcongr
    _ = _ := by
      rw [← sqrt_mul D0, ← sqrt_mul (by positivity)]
      congr 1; ring

end mean

section space

omit [FiniteDimensional ℝ E] in
/-- Functions of the position whose derivatives grow at most exponentially belong to the class. -/
theorem test_cx {u : E → ℝ} (h : Cx u) : Test (Nz : E × E → ℝ) {0} fun z : E × E => u z.1 := by
  refine ⟨⟨h.1.comp contDiff_fst, fun k θ θ0 => ?_⟩, fun g hg z => by rw [Set.mem_singleton_iff.mp hg]; simp⟩
  obtain ⟨A, B, A0, B0, hA⟩ := h.2 k
  refine ⟨A * exp (B + B ^ 2 / (4 * θ)), by positivity, fun z => ?_⟩
  rw [abs_of_nonneg (dn_nonneg _ _ _)]
  have a : dn k (fun z : E × E => u z.1) z ≤ dn k u z.1 := sum_le_sum fun i _ => by
    have e : iteratedFDeriv ℝ i (fun z : E × E => u z.1) z =
        (iteratedFDeriv ℝ i u z.1).compContinuousLinearMap fun _ => ContinuousLinearMap.fst ℝ E E :=
      ContinuousLinearMap.iteratedFDeriv_comp_right (ContinuousLinearMap.fst ℝ E E) h.1 z (by exact_mod_cast le_top)
    rw [e]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E E))
  refine a.trans ((hA z.1).trans ?_)
  rw [mul_assoc, ← exp_add]
  have h1 := OverDrift.V_le z.1
  have h2 := norm_fst_le z
  have h3 : B * ‖z‖ ≤ B ^ 2 / (4 * θ) + θ * ‖z‖ ^ 2 := by
    have : B ^ 2 / (4 * θ) + θ * ‖z‖ ^ 2 - B * ‖z‖ = (B - 2 * θ * ‖z‖) ^ 2 / (4 * θ) := by field_simp; ring
    have : 0 ≤ (B - 2 * θ * ‖z‖) ^ 2 / (4 * θ) := by positivity
    linarith
  have h4 : B * OverDrift.V z.1 ≤ B * (1 + ‖z‖) := by gcongr; linarith
  gcongr
  change _ ≤ _ + θ * ‖z‖ ^ 2
  linarith

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem cx_compact [InnerProductSpace ℝ E] {g : E → ℝ} (cg : ContDiff ℝ ∞ g) (sg : HasCompactSupport g) : Cx g := by
  have b : ∀ j : ℕ, ∃ C, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ C := fun j =>
    (sg.iteratedFDeriv j).exists_bound_of_continuous (cg.continuous_iteratedFDeriv (by exact_mod_cast le_top))
  choose C hC using b
  refine ⟨cg, fun i => ⟨∑ j ∈ range (i + 1), C j, 0, sum_nonneg fun j _ => (norm_nonneg _).trans (hC j 0), le_rfl, fun z => ?_⟩⟩
  rw [zero_mul, exp_zero, mul_one]
  exact sum_le_sum fun j _ => hC j z

variable [MeasurableSpace E] [BorelSpace E]

theorem force_growth {S : ℕ → ℝ} (hs : Force s S) : 0 ≤ S 1 ∧ ∀ x, ‖s x‖ ≤ ‖s 0‖ + S 1 * ‖x‖ := by
  refine ⟨(norm_nonneg _).trans (hs.bound 1 le_rfl 0), fun x => ?_⟩
  have a := MinibatchTheorem.lip_of hs.smooth (hs.bound 1 le_rfl) x 0
  rw [sub_zero] at a
  linarith [norm_sub_norm_le (s x) (s 0)]

/-- The score belongs to the class. -/
theorem scs_space {S : ℕ → ℝ} (hs : Force s S) : SC (Nz : E × E → ℝ) fun z : E × E => s z.1 := by
  obtain ⟨S0, g⟩ := force_growth hs
  refine MinibatchTheorem.SC_pos quadN.nonneg hs.smooth ?_ hs.bound
  refine GaussIBP.slow_sq quadN.nonneg (C := 2 * ‖s 0‖ ^ 2 + 2 * S 1 ^ 2) (by positivity) fun z => ?_
  have h1 := g z.1
  have h2 : S 1 * ‖z.1‖ ≤ S 1 * ‖z‖ := by gcongr; exact norm_fst_le z
  have h3 : ‖s z.1‖ ^ 2 ≤ (‖s 0‖ + S 1 * ‖z‖) ^ 2 := by gcongr; linarith
  change _ ≤ _ * (1 + ‖z‖ ^ 2)
  nlinarith [sq_nonneg (‖s 0‖ - S 1 * ‖z‖), mul_nonneg (sq_nonneg ‖s 0‖) (sq_nonneg ‖z‖), sq_nonneg (S 1)]

/-- **The Poisson equation of the overdamped generator** on the whole space, in every dimension. -/
theorem solv_space {U : E → ℝ} (hU : ContDiff ℝ ∞ U) (gr : ∀ x w, fderiv ℝ U x w = -⟪s x, w⟫) {S : ℕ → ℝ} (hs : Force s S)
    {α ζ : ℝ} (α0 : 0 < α) (inw : ∀ x, ⟪x, s x⟫ ≤ -α * ‖x‖ ^ 2 + ζ) : Solv (Nz : E × E → ℝ) {0} s (volume.tilted fun x => -U x) := by
  intro g cg sg
  have P := GrowTheorem.prd_space one_pos hU gr hs α0 inw
  have := P.prob
  obtain ⟨S0, gw⟩ := force_growth hs
  obtain ⟨ψ, a, cψ, e⟩ := OverLimit.poisson hs (fun θ₀ h0 => OverDrift.drift_exists S0 α0 (le_max_right ζ 0) (norm_nonneg (s 0)) gw
    (fun x => by have := inw x; have := le_max_left ζ 0; linarith) h0) (cx_compact cg sg)
  have t := test_cx cψ
  refine ⟨ψ, t, fun x => ?_⟩
  have m := mean_L quadN P (scs_space hs) t
  simp only [e] at m
  rw [integral_sub ((cg.continuous.memLp_of_hasCompactSupport sg).integrable le_rfl) (integrable_const _)] at m
  simp only [integral_const, probReal_univ, one_smul] at m
  rw [e]; linarith

end space

end RTS.HypoBoch
