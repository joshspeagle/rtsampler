import RTS.Models.PoissonModels.ModelDefs

/-!
# Integrals under the target of a model (family `MdlCut*`, see `MdlCutTrunc`)

`L` is the potential of a `MdlDefs.Model`, `s = -∇L`, and `ρ` is the law with density `e^{-L(x)}` for the position and an independent
standard normal velocity.
* `int_exp`: `e^{-c L}` is integrable for every `c > 0`.
* `slow_int`: functions that grow more slowly than `e^{θ (L(x) + ‖v‖²)}` for every `θ > 0` are integrable under `ρ`.
* `mean_zero`: the generator of the kinetic diffusion has mean zero under `ρ` on smooth slow functions. The proof uses two integrations
  by parts and the symmetry of the second derivative.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace RTS.MdlCutLaw

open MdlDefs StepExpansion StepBias ChainGenerator CurveTaylor KineticRefresh GaussIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {L : E → ℝ} {F s : E → E}

/-- **`e^{-c L}` is integrable** for every `c > 0`, because `‖x‖` grows more slowly than every exponential of `L`. -/
theorem int_exp (h : Model L F) {c : ℝ} (hc : 0 < c) : Integrable (fun x : E => exp (-(c * L x))) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = Module.finrank ℝ E + 1 := ⟨_, rfl⟩
  have D0 : 0 < D := by rw [hD]; positivity
  obtain ⟨A, hA⟩ := h.pos (c / D) (by positivity)
  have i := (integrable_one_add_norm (E := E) (μ := volume) (r := D) (by rw [hD]; linarith)).const_mul ((1 + |A|) ^ D)
  refine i.mono' (by have := h.smooth.continuous; fun_prop) (.of_forall fun x => ?_)
  have e1 : 1 ≤ exp (c / D * L x) := one_le_exp (mul_nonneg (by positivity) (by linarith [h.one x]))
  have b : 1 + ‖x‖ ≤ (1 + |A|) * exp (c / D * L x) := by
    have := (hA x).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (exp_pos _).le)
    linarith
  have x0 : 0 < 1 + ‖x‖ := by positivity
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), rpow_neg x0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have p := rpow_le_rpow x0.le b D0.le
  rw [mul_rpow (by positivity) (exp_pos _).le, ← exp_mul, show c / D * L x * D = c * L x by field_simp] at p
  calc _ ≤ exp (-(c * L x)) * ((1 + |A|) ^ D * exp (c * L x)) := by gcongr
    _ = (1 + |A|) ^ D * (exp (-(c * L x)) * exp (c * L x)) := by ring
    _ = _ := by rw [← exp_add, neg_add_cancel, exp_zero, mul_one]

theorem int_one (h : Model L F) : Integrable (fun x : E => exp (-L x)) := by simpa using int_exp h one_pos

/-- The target law of the position and an independent standard normal velocity. -/
noncomputable def law (L : E → ℝ) : Measure (E × E) := (volume.tilted fun x => -L x).prod (stdGaussian E)

theorem prob_pos (h : Model L F) : IsProbabilityMeasure ((volume : Measure E).tilted fun x => -L x) :=
  isProbabilityMeasure_tilted (int_one h)

theorem prob (h : Model L F) : IsProbabilityMeasure (law L) := by
  have := prob_pos h; unfold law; infer_instance

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Nm_nonneg (h : ∀ x, 1 ≤ L x) (z : E × E) : 0 ≤ Nm L z := by
  have := h z.1; unfold Nm; positivity

/-- **Slow functions are integrable.** -/
theorem slow_int (h : Model L F) {f : E × E → ℝ} (cf : Continuous f) (hf : Slow (Nm L) f) : Integrable f (law L) := by
  obtain ⟨A, A0, hA⟩ := hf (1 / 4) (by norm_num)
  have := prob_pos h
  have i1 : Integrable (fun x : E => exp (1 / 4 * L x)) (volume.tilted fun x => -L x) := by
    rw [integrable_tilted_iff (int_one h)]
    refine (int_exp h (by norm_num : (0 : ℝ) < 3 / 4)).congr (.of_forall fun x => ?_)
    beta_reduce
    rw [smul_eq_mul, ← exp_add]; congr 1; ring
  refine ((i1.mul_prod exp_sq_int).const_mul A).mono' cf.aestronglyMeasurable (.of_forall fun z => ?_)
  refine (hA z).trans (le_of_eq ?_)
  rw [← exp_add]; congr 2; unfold Nm; ring

/-- `slow_int` for smooth functions all of whose derivatives are slow. -/
theorem sc_int (h : Model L F) {f : E × E → ℝ} (hf : SC (Nm L) f) : Integrable f (law L) :=
  slow_int h hf.1.continuous hf.slow'

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem slow_vel (h : ∀ x, 1 ≤ L x) (e : E) : Slow (Nm L) fun z => ⟪z.2, e⟫ := by
  refine slow_sq (Nm_nonneg h) (sq_nonneg ‖e‖) fun z => ?_
  have a : ⟪z.2, e⟫ ^ 2 ≤ (‖z.2‖ * ‖e‖) ^ 2 := by
    rw [← sq_abs]; gcongr; exact abs_real_inner_le_norm _ _
  have b := mul_nonneg (sq_nonneg ‖e‖) (by linarith [h z.1] : 0 ≤ 1 + L z.1)
  refine a.trans ?_
  unfold Nm; linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem slow_force (h : Model L F) (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) (e : E) :
    Slow (Nm L) fun z => ⟪s z.1, e⟫ := fun θ hθ => by
  obtain ⟨A, hA⟩ := h.slow 1 θ hθ
  refine ⟨|A| * ‖e‖, by positivity, fun z => ?_⟩
  have a : ⟪s z.1, e⟫ = -fderiv ℝ L z.1 e := by rw [gr, neg_neg]
  beta_reduce
  rw [a, abs_neg, ← Real.norm_eq_abs]
  refine ((fderiv ℝ L z.1).le_opNorm e).trans ?_
  rw [← norm_iteratedFDeriv_one]
  have b : exp (θ * L z.1) ≤ exp (θ * Nm L z) := by
    refine exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hθ.le)
    unfold Nm; linarith [sq_nonneg ‖z.2‖]
  calc _ ≤ |A| * exp (θ * L z.1) * ‖e‖ := by
        gcongr; exact (hA _).trans (mul_le_mul_of_nonneg_right (le_abs_self A) (exp_pos _).le)
    _ ≤ |A| * exp (θ * Nm L z) * ‖e‖ := by gcongr
    _ = _ := by ring

/-- **Integration by parts in the velocity.** -/
theorem ibp_vel (h : Model L F) {ψ : E × E → ℝ} (hψ : SC (Nm L) ψ) (e : E) :
    ∫ z, ⟪z.2, e⟫ * ψ z ∂law L = ∫ z, dir (0, e) ψ z ∂law L := by
  have := prob_pos h
  have i0 := sc_int h hψ
  have i1 : Integrable (fun z : E × E => ⟪z.2, e⟫ * ψ z) (law L) :=
    slow_int h (by have := hψ.1.continuous; fun_prop) ((slow_vel h.one e).mul hψ.slow')
  have i2 := sc_int h (SC_dir (Nm_nonneg h.one) (0, e) hψ)
  unfold law at i0 i1 i2 ⊢
  rw [integral_prod _ i1, integral_prod _ i2]
  refine integral_congr_ae ?_
  filter_upwards [i0.prod_right_ae, i1.prod_right_ae, i2.prod_right_ae] with x h0 h1 h2
  have d : ∀ v, HasFDerivAt (fun v => ψ (x, v)) ((fderiv ℝ ψ (x, v)).comp (ContinuousLinearMap.inr ℝ E E)) v :=
    fun v => ((hψ.1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp v (hasFDerivAt_prodMk_right x v)
  have fe : ∀ v, fderiv ℝ (fun v => ψ (x, v)) v e = dir (0, e) ψ (x, v) := fun v => by rw [(d v).fderiv]; rfl
  rw [gauss_ibp (fun v => (d v).differentiableAt) e h0 h1 (by simp only [fe]; exact h2)]
  simp only [fe]

/-- **Integration by parts in the position.** -/
theorem ibp_pos (h : Model L F) (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) (cs : Continuous s) {ψ : E × E → ℝ}
    (hψ : SC (Nm L) ψ) (e : E) : ∫ z, ⟪s z.1, e⟫ * ψ z ∂law L = -∫ z, dir (e, 0) ψ z ∂law L := by
  have := prob_pos h
  have i0 := sc_int h hψ
  have i1 : Integrable (fun z : E × E => ⟪s z.1, e⟫ * ψ z) (law L) :=
    slow_int h (by have := hψ.1.continuous; fun_prop) ((slow_force h gr e).mul hψ.slow')
  have i2 := sc_int h (SC_dir (Nm_nonneg h.one) (e, 0) hψ)
  have key : ∫ z, (dir (e, 0) ψ z + ⟪s z.1, e⟫ * ψ z) ∂law L = 0 := by
    have i3 : Integrable (fun z => dir (e, 0) ψ z + ⟪s z.1, e⟫ * ψ z) (law L) := i2.add i1
    unfold law at i0 i3 ⊢
    rw [integral_prod_symm _ i3]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [i0.prod_left_ae, i3.prod_left_ae] with v h0 h1
    let f : E → ℝ := fun x => exp (-L x) * ψ (x, v)
    have dψ : ∀ x, HasFDerivAt (fun x => ψ (x, v)) (fderiv ℝ ψ (x, v) ∘L ContinuousLinearMap.inl ℝ E E) x := fun x =>
      ((hψ.1.differentiable (by simp)).differentiableAt.hasFDerivAt (x := (x, v))).comp x (hasFDerivAt_prodMk_left x v)
    have dL : ∀ x, HasFDerivAt (fun x => exp (-L x)) (exp (-L x) • -fderiv ℝ L x) x := fun x =>
      ((h.smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.neg).exp
    have df : ∀ x, fderiv ℝ f x e = exp (-L x) • (dir (e, 0) ψ (x, v) + ⟪s x, e⟫ * ψ (x, v)) := fun x => by
      have dd : HasFDerivAt f _ x := (dL x).mul (dψ x)
      rw [dd.fderiv]
      simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        _root_.neg_apply, smul_eq_mul, gr x e, neg_neg, dir]
      ring
    have cf : ContDiff ℝ 1 f := by
      have : ContDiff ℝ ∞ f := (h.smooth.neg.exp).mul (hψ.1.comp (by fun_prop))
      exact this.of_le (by simp)
    have j0 : Integrable f := (integrable_tilted_iff (int_one h) _).mp h0
    have j1 : Integrable fun x => fderiv ℝ f x e := by
      simp only [df]; exact (integrable_tilted_iff (int_one h) _).mp h1
    have z := TargetLaw.base_space.ibp f cf (fun g hg x => by rw [Set.mem_singleton_iff.mp hg, add_zero]) e j0 j1
    simp only [df] at z
    beta_reduce
    rw [integral_tilted]
    have : ∀ x, (exp (-L x) / ∫ x, exp (-L x)) • (dir (e, 0) ψ (x, v) + ⟪s x, e⟫ * ψ (x, v)) =
        (∫ x, exp (-L x))⁻¹ * (exp (-L x) • (dir (e, 0) ψ (x, v) + ⟪s x, e⟫ * ψ (x, v))) := fun x => by
      simp only [smul_eq_mul]; ring
    simp only [this, Pi.zero_apply]
    rw [integral_const_mul, z, mul_zero]
  rw [integral_add i2 i1] at key
  linarith

/-- **The generator has mean zero.** -/
theorem mean_zero (h : Model L F) (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) (cs : Continuous s) (γ : ℝ) {φ : E × E → ℝ}
    (hφ : SC (Nm L) φ) : ∫ z, gen s γ φ z ∂law L = 0 := by
  let b := stdOrthonormalBasis ℝ E
  have N0 := Nm_nonneg h.one
  let X := fun i => dir (b i, (0 : E)) φ
  let Y := fun i => dir ((0 : E), b i) φ
  have hX : ∀ i, SC (Nm L) (X i) := fun i => SC_dir N0 _ hφ
  have hY : ∀ i, SC (Nm L) (Y i) := fun i => SC_dir N0 _ hφ
  have ex : ∀ x : E, x = ∑ i, ⟪x, b i⟫ • b i := fun x => by
    conv_lhs => rw [← b.sum_repr' x]
    exact sum_congr rfl fun i _ => by rw [real_inner_comm]
  have e : ∀ z, gen s γ φ z = ∑ i, (⟪z.2, b i⟫ * X i z + ⟪s z.1, b i⟫ * Y i z - γ * (⟪z.2, b i⟫ * Y i z) +
      γ * dir ((0 : E), b i) (Y i) z) := fun z => by
    have e1 : fderiv ℝ φ z (z.2, 0) = ∑ i, ⟪z.2, b i⟫ * X i z := by
      have : ((z.2, 0) : E × E) = ∑ i, ⟪z.2, b i⟫ • (b i, (0 : E)) := by
        have := congrArg (ContinuousLinearMap.inl ℝ E E) (ex z.2)
        simpa only [_root_.map_sum, map_smul, ContinuousLinearMap.inl_apply] using this
      rw [this, _root_.map_sum]; exact sum_congr rfl fun i _ => by rw [map_smul]; rfl
    have e2 : ∀ w : E, fderiv ℝ φ z (0, w) = ∑ i, ⟪w, b i⟫ * Y i z := fun w => by
      have : (((0 : E), w) : E × E) = ∑ i, ⟪w, b i⟫ • ((0 : E), b i) := by
        have := congrArg (ContinuousLinearMap.inr ℝ E E) (ex w)
        simpa only [_root_.map_sum, map_smul, ContinuousLinearMap.inr_apply] using this
      rw [this, _root_.map_sum]; exact sum_congr rfl fun i _ => by rw [map_smul]; rfl
    have e3 : lapV φ z = ∑ i, dir ((0 : E), b i) (Y i) z := sum_congr rfl fun i _ => by
      have d : HasFDerivAt (Y i) _ z :=
        ((hφ.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt.clm_apply
          (hasFDerivAt_const ((0 : E), b i) z)
      rw [dir, d.fderiv]; simp; rfl
    have e4 : ((z.2, s z.1 - γ • z.2) : E × E) = (z.2, 0) + ((0, s z.1) + (-γ) • ((0 : E), z.2)) := by
      refine Prod.ext ?_ ?_
      · simp
      · simp [sub_eq_add_neg]
    rw [gen, e4, map_add, map_add, map_smul, e1, e2, e2, e3]
    simp only [sum_add_distrib, sum_sub_distrib, mul_sum, smul_eq_mul, neg_mul, sum_neg_distrib]
    ring
  have i1 : ∀ i, Integrable (fun z : E × E => ⟪z.2, b i⟫ * X i z) (law L) := fun i =>
    slow_int h (by have := (hX i).1.continuous; fun_prop) ((slow_vel h.one _).mul (hX i).slow')
  have i2 : ∀ i, Integrable (fun z : E × E => ⟪s z.1, b i⟫ * Y i z) (law L) := fun i =>
    slow_int h (by have := (hY i).1.continuous; fun_prop) ((slow_force h gr _).mul (hY i).slow')
  have i3 : ∀ i, Integrable (fun z : E × E => ⟪z.2, b i⟫ * Y i z) (law L) := fun i =>
    slow_int h (by have := (hY i).1.continuous; fun_prop) ((slow_vel h.one _).mul (hY i).slow')
  have i4 : ∀ i, Integrable (dir ((0 : E), b i) (Y i)) (law L) := fun i => sc_int h (SC_dir N0 _ (hY i))
  have j1 : ∀ i, Integrable (fun z => ⟪z.2, b i⟫ * X i z + ⟪s z.1, b i⟫ * Y i z) (law L) := fun i => (i1 i).add (i2 i)
  have j2 : ∀ i, Integrable (fun z => ⟪z.2, b i⟫ * X i z + ⟪s z.1, b i⟫ * Y i z - γ * (⟪z.2, b i⟫ * Y i z)) (law L) :=
    fun i => (j1 i).sub ((i3 i).const_mul γ)
  have j3 : ∀ i, Integrable (fun z => ⟪z.2, b i⟫ * X i z + ⟪s z.1, b i⟫ * Y i z - γ * (⟪z.2, b i⟫ * Y i z) +
      γ * dir ((0 : E), b i) (Y i) z) (law L) := fun i => (j2 i).add ((i4 i).const_mul γ)
  simp only [e]
  rw [integral_finsetSum _ fun i _ => j3 i]
  refine sum_eq_zero fun i _ => ?_
  rw [integral_add (j2 i) ((i4 i).const_mul γ), integral_sub (j1 i) ((i3 i).const_mul γ), integral_add (i1 i) (i2 i),
    integral_const_mul, integral_const_mul, ibp_vel h (hX i), ibp_vel h (hY i), ibp_pos h gr cs (hY i)]
  have sym : ∀ z, dir ((0 : E), b i) (X i) z = dir (b i, (0 : E)) (Y i) z := fun z => by
    have d1 : HasFDerivAt (X i) _ z :=
      ((hφ.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt.clm_apply
        (hasFDerivAt_const (b i, (0 : E)) z)
    have d2 : HasFDerivAt (Y i) _ z :=
      ((hφ.1.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt.clm_apply
        (hasFDerivAt_const ((0 : E), b i) z)
    have sy := (hφ.1.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) ((0 : E), b i) (b i, (0 : E))
    rw [dir, dir, d1.fderiv, d2.fderiv]
    simpa using sy
  simp only [sym]
  ring

/-- The law is a reference law in the sense of `StepBias.Ref`. -/
theorem ref (h : Model L F) (gr : ∀ x w, fderiv ℝ L x w = -⟪s x, w⟫) (cs : Continuous s) (γ : ℝ) :
    Ref (Nm L) {0} s γ (law L) := ⟨prob h, fun _ hf => sc_int h hf, fun _ hφ => mean_zero h gr cs γ hφ.1⟩

end RTS.MdlCutLaw
