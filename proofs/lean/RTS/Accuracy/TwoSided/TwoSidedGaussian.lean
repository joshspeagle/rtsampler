import RTS.Accuracy.TwoSided.TwoSidedWholeSpace
import RTS.Accuracy.BiasSize.PoissonUniqueGaussian

/-!
# Gaussian targets attain the bounds (paper: `prop:two-sided`, `prop:bias-size`)

The target is `N(0, I / m)` with the score `s(x) = - m x`, and `e` is a vector.
* `gauss_quad`: for `f(x) = ⟨e, x⟩²` both Poisson equations have explicit solutions, and
  `E |∇_v φ|² = E_π |∇ψ|² + E_π |∇²ψ|² / γ²` at every friction. The upper bound of `DuoSpace.two_sided` is an equality.
* `gauss_linear`: for `f(x) = ⟨e, x⟩` one has `E |∇_v φ|² = E_π |∇ψ|²` at every friction. The lower bound is an equality.
* `gauss_eq`: for `f(x) = ⟨e, x⟩` and `γ² ≥ m` the two bounds of `DuoConst.space_low` with the constant `max (1 / γ) (1 / √m)` are
  equalities, for every solution.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.DuoGauss

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad GrowExpand HypoBoch
  HypoGrad HypoSize HypoEq DuoForm DuoBound DuoConst DuoSpace
open ChainGenerator (gen)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {m γ : ℝ}

section calculus

omit [FiniteDimensional ℝ E] in
/-- The derivative of a quadratic form in `⟨e, x⟩` and `⟨e, v⟩`. -/
theorem quad_dir (a b d : ℝ) (e : E) (c z : E × E) :
    dir c (fun z : E × E => a * ⟪e, z.1⟫ ^ 2 + b * (⟪e, z.1⟫ * ⟪e, z.2⟫) + d * ⟪e, z.2⟫ ^ 2) z =
      (2 * a * ⟪e, c.1⟫ + b * ⟪e, c.2⟫) * ⟪e, z.1⟫ + (b * ⟪e, c.1⟫ + 2 * d * ⟪e, c.2⟫) * ⟪e, z.2⟫ := by
  have T : HasFDerivAt (fun z : E × E => ⟪e, z.1⟫) ((innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ E E)) z :=
    ((innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ E E)).hasFDerivAt
  have W : HasFDerivAt (fun z : E × E => ⟪e, z.2⟫) ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)) z :=
    ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt
  have k : HasFDerivAt (fun z : E × E => a * ⟪e, z.1⟫ ^ 2 + b * (⟪e, z.1⟫ * ⟪e, z.2⟫) + d * ⟪e, z.2⟫ ^ 2) _ z :=
    (((T.pow 2).const_mul a).add ((T.mul W).const_mul b)).add ((W.pow 2).const_mul d)
  rw [dir, k.fderiv]
  simp
  ring

omit [FiniteDimensional ℝ E] in
/-- The derivative of a linear form in `⟨e, x⟩` and `⟨e, v⟩`. -/
theorem lin_dir (p q : ℝ) (e : E) (c z : E × E) :
    dir c (fun z : E × E => p * ⟪e, z.1⟫ + q * ⟪e, z.2⟫) z = p * ⟪e, c.1⟫ + q * ⟪e, c.2⟫ := by
  have T : HasFDerivAt (fun z : E × E => ⟪e, z.1⟫) ((innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ E E)) z :=
    ((innerSL ℝ e).comp (ContinuousLinearMap.fst ℝ E E)).hasFDerivAt
  have W : HasFDerivAt (fun z : E × E => ⟪e, z.2⟫) ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)) z :=
    ((innerSL ℝ e).comp (ContinuousLinearMap.snd ℝ E E)).hasFDerivAt
  have k : HasFDerivAt (fun z : E × E => p * ⟪e, z.1⟫ + q * ⟪e, z.2⟫) _ z := (T.const_mul p).add (W.const_mul q)
  rw [dir, k.fderiv]
  simp

omit [FiniteDimensional ℝ E] in
theorem sq_dir (k : ℝ) (e c x : E) : dir c (fun x : E => k * ⟪e, x⟫ ^ 2) x = 2 * k * ⟪e, c⟫ * ⟪e, x⟫ := by
  have T : HasFDerivAt (fun x : E => ⟪e, x⟫) (innerSL ℝ e) x := (innerSL ℝ e).hasFDerivAt
  rw [dir, ((T.pow 2).const_mul k).fderiv]
  simp
  ring

omit [FiniteDimensional ℝ E] in
theorem one_dir (k : ℝ) (e c x : E) : dir c (fun x : E => k * ⟪e, x⟫) x = k * ⟪e, c⟫ := by
  have T : HasFDerivAt (fun x : E => ⟪e, x⟫) (innerSL ℝ e) x := (innerSL ℝ e).hasFDerivAt
  rw [dir, (T.const_mul k).fderiv]
  simp

theorem basis_sq (e : E) : ∑ i, ⟪e, stdOrthonormalBasis ℝ E i⟫ ^ 2 = ‖e‖ ^ 2 := (stdOrthonormalBasis ℝ E).sum_sq_inner_left e

theorem quad_sc (a b d : ℝ) (e : E) : Test (fun z : E × E => ‖z‖ ^ 2) {0}
    fun z : E × E => a * ⟪e, z.1⟫ ^ 2 + b * (⟪e, z.1⟫ * ⟪e, z.2⟫) + d * ⟪e, z.2⟫ ^ 2 := by
  have V0 := (ExplSize.quadN (E := E)).nonneg
  have sx : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ⟪e, z.1⟫ := (ExplSize.mean_fn e).1.1
  have sv : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ⟪e, z.2⟫ := SC_inner V0 (SC.const V0 e) (SC_snd ExplSize.quadN)
  refine ⟨?_, fun g hg z => by rw [Set.mem_singleton_iff.mp hg]; simp⟩
  have := (((SC_mul V0 sx sx).smul a).add ((SC_mul V0 sx sv).smul b)).add ((SC_mul V0 sv sv).smul d)
  refine cast (congrArg (SC _) (funext fun z => ?_)) this
  simp only [smul_eq_mul]; ring

/-- The generator on the quadratic form. -/
theorem quad_gen (a b d : ℝ) (e : E) (z : E × E) :
    gen (fun x : E => -(m • x)) γ (fun z : E × E => a * ⟪e, z.1⟫ ^ 2 + b * (⟪e, z.1⟫ * ⟪e, z.2⟫) + d * ⟪e, z.2⟫ ^ 2) z =
      -(m * b) * ⟪e, z.1⟫ ^ 2 + (2 * a - γ * b - 2 * m * d) * (⟪e, z.1⟫ * ⟪e, z.2⟫) + (b - 2 * γ * d) * ⟪e, z.2⟫ ^ 2 +
        2 * γ * d * ‖e‖ ^ 2 := by
  have l : lap (fun z : E × E => a * ⟪e, z.1⟫ ^ 2 + b * (⟪e, z.1⟫ * ⟪e, z.2⟫) + d * ⟪e, z.2⟫ ^ 2) z = 2 * d * ‖e‖ ^ 2 := by
    rw [lap, ← basis_sq e, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have k : dir (0, stdOrthonormalBasis ℝ E i)
        (fun z : E × E => a * ⟪e, z.1⟫ ^ 2 + b * (⟪e, z.1⟫ * ⟪e, z.2⟫) + d * ⟪e, z.2⟫ ^ 2) =
        fun z : E × E => b * ⟪e, stdOrthonormalBasis ℝ E i⟫ * ⟪e, z.1⟫ + 2 * d * ⟪e, stdOrthonormalBasis ℝ E i⟫ * ⟪e, z.2⟫ :=
      funext fun z => by rw [quad_dir]; simp
    rw [k, lin_dir]; simp; ring
  rw [gen_eq ExplSize.quadN.nonneg (quad_sc a b d e).1, l]
  change dir (Yg (fun x : E => -(m • x)) γ z) _ z + _ = _
  rw [quad_dir, Yg]
  simp only [inner_sub_right, inner_neg_right, real_inner_smul_right]
  ring

/-- The velocity gradient of the quadratic form. -/
theorem quad_gv (a b d : ℝ) (e : E) (z : E × E) :
    gv (fun z : E × E => a * ⟪e, z.1⟫ ^ 2 + b * (⟪e, z.1⟫ * ⟪e, z.2⟫) + d * ⟪e, z.2⟫ ^ 2) z =
      (b * ⟪e, z.1⟫ + 2 * d * ⟪e, z.2⟫) • e := by
  refine ext_inner_right ℝ fun w => ?_
  rw [gv_inner, real_inner_smul_left]
  have := quad_dir a b d e (0, w) z
  rw [dir] at this
  rw [this]; simp; ring

/-- The solution of the overdamped equation for `⟨e, x⟩²`, with its derivatives. -/
theorem sq_facts (m0 : 0 < m) (e : E) :
    Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => (fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) z.1) ∧
    (∀ x, OverStep.gen (fun x : E => -(m • x)) (fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) x = ⟪e, x⟫ ^ 2 - ‖e‖ ^ 2 / m) ∧
    (∀ x, ‖fderiv ℝ (fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) x‖ ^ 2 = ‖e‖ ^ 2 / m ^ 2 * ⟪e, x⟫ ^ 2) ∧
    (∀ x, hs2 (fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) x = ‖e‖ ^ 4 / m ^ 2) ∧
    ∀ z : E × E, γ ≠ 0 → γ⁻¹ • Kf γ (fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) z =
      (-(1 / m) * ⟪e, z.1⟫ - 1 / (γ * m) * ⟪e, z.2⟫) • e := by
  have t : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => (fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) z.1) := by
    have := quad_sc (-(1 / (2 * m))) 0 0 e; simpa using this
  have c := smooth_of (u := fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) t.1
  have d2 : ∀ a b x, dir a (dir b fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) x = -(1 / m) * ⟪e, b⟫ * ⟪e, a⟫ := fun a b x => by
    have : dir b (fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) = fun x => -(1 / m) * ⟪e, b⟫ * ⟪e, x⟫ := funext fun y => by
      rw [sq_dir]; field_simp
    rw [this, one_dir]
  refine ⟨t, fun x => ?_, fun x => ?_, fun x => ?_, fun z γ0 => ?_⟩
  · rw [OverStep.gen, lap_dir c]
    simp only [d2]
    have := sq_dir (-(1 / (2 * m))) e (-(m • x)) x
    rw [dir] at this
    rw [this, inner_neg_right, real_inner_smul_right]
    have q : ∑ i, -(1 / m) * ⟪e, stdOrthonormalBasis ℝ E i⟫ * ⟪e, stdOrthonormalBasis ℝ E i⟫ = -(1 / m) * ‖e‖ ^ 2 := by
      rw [← basis_sq e, mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [q]; field_simp; ring
  · rw [← norm_d]
    simp only [sq_dir]
    calc _ = ∑ i, (1 / m * ⟪e, x⟫) ^ 2 * ⟪e, stdOrthonormalBasis ℝ E i⟫ ^ 2 := sum_congr rfl fun i _ => by field_simp
      _ = _ := by rw [← mul_sum, basis_sq]; field_simp
  · rw [hs2]
    simp only [d2]
    calc _ = ∑ i, (1 / m ^ 2 * ⟪e, stdOrthonormalBasis ℝ E i⟫ ^ 2) * ‖e‖ ^ 2 := sum_congr rfl fun i _ => by
          rw [← basis_sq e, mul_sum]; exact sum_congr rfl fun j _ => by field_simp
      _ = _ := by rw [← sum_mul, ← mul_sum, basis_sq]; field_simp
  · refine ext_inner_right ℝ fun w => ?_
    rw [real_inner_smul_left, Kf_inner c, real_inner_smul_left]
    have a1 := sq_dir (-(1 / (2 * m))) e w z.1
    have a2 := d2 z.2 w z.1
    rw [second_dir c] at a2
    rw [dir] at a1
    rw [a1, a2]; field_simp; ring

end calculus

variable [MeasurableSpace E] [BorelSpace E]

/-- **A quadratic function of a Gaussian target attains the upper bound** at every friction: for `f(x) = ⟨e, x⟩²` the two Poisson
equations have the solutions `φ` and `ψ`, and `E |∇_v φ|² = E_π |∇ψ|² + E_π |∇²ψ|² / γ²`. -/
theorem gauss_quad (m0 : 0 < m) (γ0 : 0 < γ) (e : E) : ∃ (φ : E × E → ℝ) (ψ : E → ℝ),
    Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧ (∀ z, gen (fun x : E => -(m • x)) γ φ z = ⟪e, z.1⟫ ^ 2 - ‖e‖ ^ 2 / m) ∧
    Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => ψ z.1) ∧
    (∀ x, OverStep.gen (fun x : E => -(m • x)) ψ x = ⟪e, x⟫ ^ 2 - ‖e‖ ^ 2 / m) ∧
    ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) = ‖e‖ ^ 4 / m ^ 3 ∧
    ∫ x, hs2 ψ x ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) = ‖e‖ ^ 4 / m ^ 2 ∧
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) =
      ‖e‖ ^ 4 / m ^ 3 + ‖e‖ ^ 4 / m ^ 2 / γ ^ 2 := by
  have T := gauss_target (E := E) m0
  obtain ⟨P, scs, ps, -⟩ := setting T
  have := P.prob
  obtain ⟨t, l, n1, n2, k⟩ := sq_facts (γ := γ) m0 e
  obtain ⟨φ, hφ⟩ : ∃ φ : E × E → ℝ, φ = fun z : E × E => -(1 / (2 * γ) + γ / (2 * m)) * ⟪e, z.1⟫ ^ 2 +
    -(1 / m) * (⟪e, z.1⟫ * ⟪e, z.2⟫) + -(1 / (2 * γ * m)) * ⟪e, z.2⟫ ^ 2 := ⟨_, rfl⟩
  have tφ : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ := by rw [hφ]; exact quad_sc _ _ _ e
  have g : ∀ z, gen (fun x : E => -(m • x)) γ φ z = ⟪e, z.1⟫ ^ 2 - ‖e‖ ^ 2 / m := fun z => by
    rw [hφ, quad_gen]; field_simp; ring
  have h1 : ∫ x, ‖fderiv ℝ (fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) x‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) =
      ‖e‖ ^ 4 / m ^ 3 := by
    simp only [n1]; rw [integral_const_mul, (gauss_mom m0 e).2]; field_simp
  have h2 : ∫ x, hs2 (fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) x ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) =
      ‖e‖ ^ 4 / m ^ 2 := by simp only [n2]; simp
  refine ⟨φ, fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2, tφ, g, t, l, h1, h2, ?_⟩
  have z0 : ∀ z, gv φ z - γ⁻¹ • Kf γ (fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) z = 0 := fun z => by
    rw [k z γ0.ne', hφ, quad_gv, ← sub_smul]
    have : -(1 / m) * ⟪e, z.1⟫ + 2 * -(1 / (2 * γ * m)) * ⟪e, z.2⟫ - (-(1 / m) * ⟪e, z.1⟫ - 1 / (γ * m) * ⟪e, z.2⟫) = 0 := by
      field_simp; ring
    rw [this, zero_smul]
  have := split_high (ψ := fun x : E => -(1 / (2 * m)) * ⟪e, x⟫ ^ 2) quadN P scs ps γ0 tφ (f := fun x => ⟪e, x⟫ ^ 2) g t l
  rw [this, h1, h2]
  simp only [z0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, integral_zero, sub_zero]

/-- **A linear function of a Gaussian target attains the lower bound** at every friction. -/
theorem gauss_linear (m0 : 0 < m) (γ : ℝ) (e : E) : ∃ (φ : E × E → ℝ) (ψ : E → ℝ),
    Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧ (∀ z, gen (fun x : E => -(m • x)) γ φ z = ⟪e, z.1⟫) ∧
    Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => ψ z.1) ∧ (∀ x, OverStep.gen (fun x : E => -(m • x)) ψ x = ⟪e, x⟫) ∧
    ∫ x, ‖fderiv ℝ ψ x‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) = ‖e‖ ^ 2 / m ^ 2 ∧
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) = ‖e‖ ^ 2 / m ^ 2 := by
  have T := gauss_target (E := E) m0
  have := (setting T).1.prob
  obtain ⟨φ, t, g, -, b, -⟩ := gauss_sol (E := E) m0 γ e
  have tψ : Test (fun z : E × E => ‖z‖ ^ 2) {0} (fun z : E × E => (fun x : E => -(1 / m) * ⟪e, x⟫) z.1) :=
    ⟨((ExplSize.mean_fn e).1.1.smul (-(1 / m))), fun g hg z => by rw [Set.mem_singleton_iff.mp hg]; simp⟩
  have d2 : ∀ a b x, dir a (dir b fun x : E => -(1 / m) * ⟪e, x⟫) x = 0 := fun a b x => by
    have : dir b (fun x : E => -(1 / m) * ⟪e, x⟫) = fun _ => -(1 / m) * ⟪e, b⟫ := funext fun y => one_dir _ _ _ _
    rw [this]; simp [dir]
  refine ⟨φ, fun x : E => -(1 / m) * ⟪e, x⟫, t, g, tψ, fun x => ?_, ?_, by rw [b]; ring⟩
  · rw [OverStep.gen, lap_dir (smooth_of (u := fun x : E => -(1 / m) * ⟪e, x⟫) tψ.1)]
    simp only [d2, sum_const_zero, add_zero]
    have := one_dir (-(1 / m)) e (-(m • x)) x
    rw [dir] at this
    rw [this, inner_neg_right, real_inner_smul_right]; field_simp
  · have n : ∀ x, ‖fderiv ℝ (fun x : E => -(1 / m) * ⟪e, x⟫) x‖ ^ 2 = ‖e‖ ^ 2 / m ^ 2 := fun x => by
      rw [← norm_d]
      simp only [one_dir, mul_pow]
      rw [← mul_sum, basis_sq]; field_simp
    simp only [n]; simp

/-- The constant for `γ² ≥ m`. -/
theorem low_sq (m0 : 0 < m) (γ0 : 0 < γ) (g1 : m ≤ γ ^ 2) : max (1 / γ) (1 / √m) ^ 2 = 1 / m := by
  rw [← Cd_low m0 γ0, Cd_sq m0, max_eq_left (by linarith)]; field_simp; ring

/-- **Both bounds are equalities** for `N(0, I / m)`, `f = ⟨e, x⟩` and `γ² ≥ m`, for every solution in the class. -/
theorem gauss_eq (m0 : 0 < m) (γ0 : 0 < γ) (g1 : m ≤ γ ^ 2) (e : E) {φ : E × E → ℝ}
    (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {c : ℝ} (hφ : ∀ z, gen (fun x : E => -(m • x)) γ φ z = ⟪e, z.1⟫ - c) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) =
        max (1 / γ) (1 / √m) ^ 2 * ∫ x, (⟪e, x⟫ - ∫ y, ⟪e, y⟫ ∂volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) ^ 2
          ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) ∧
      (∫ z, φ z ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) = 0 →
        ∫ z, φ z ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) =
          (1 + γ ^ 2 * max (1 / γ) (1 / √m) ^ 2) * max (1 / γ) (1 / √m) ^ 2 *
            ∫ x, (⟪e, x⟫ - ∫ y, ⟪e, y⟫ ∂volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) ^ 2
              ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2))) := by
  obtain ⟨ψ, t, a, z0, b1, b2⟩ := gauss_sol m0 γ e
  obtain ⟨m1, m2⟩ := gauss_mom (E := E) m0 e
  have u := HypoEq.unique (gauss_target (E := E) m0) γ0 h t (f := fun x => ⟪e, x⟫) (c' := 0) hφ (fun z => by rw [a, sub_zero])
  rw [z0, sub_zero] at u
  simp only [m1, sub_zero, m2, low_sq m0 γ0 g1]
  constructor
  · have g : ∀ z, gv φ z = gv ψ z := fun z => by
      refine ext_inner_right ℝ fun w => ?_
      rw [gv_inner, gv_inner, funext u, fderiv_add_const]
    simp only [g, b1]; field_simp
  · intro z1
    rw [z1] at u
    simp only [u, add_zero, b2]; field_simp; ring

end RTS.DuoGauss
