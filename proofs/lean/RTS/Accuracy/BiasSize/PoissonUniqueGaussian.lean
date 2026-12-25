import RTS.Accuracy.BiasSize.BiasSizeEveryFriction

/-!
# Uniqueness of the solution and equality on Gaussian targets (paper: `prop:bias-size`)

`unique`: two solutions of the Poisson equation in the class differ by a constant. This is the second bound of
`HypoGrad.space_grad` for the right side zero.
`gauss_target`: `π = N(0, I / m)` satisfies the hypotheses with `η = lam = m`. `gauss_mom`: its mean and its second moment.
`gauss_eq`: for `f = ⟨e, x⟩` and `γ² ≥ 2 m` both bounds of `HypoGrad.space_low` are equalities, for every solution in the class.
`gauss_sol`: such a solution with mean zero exists, and `E φ² = (γ² / m³ + 1 / m²) |e|²`.
-/

open MeasureTheory Measure Real ProbabilityTheory Finset
open scoped RealInnerProductSpace ContDiff

namespace RTS.HypoEq

open DerivNorm StepExpansion CurveTaylor RandomStep KineticRefresh StepSplitting BiasTerm BiasFormula ExplGrad HypoBoch HypoGrad HypoSize
open ChainBounds (Force)
open ChainGenerator (gen gauss_second)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The reference law charges every open set. -/
theorem open_pos {U : E → ℝ} (h : IsProbabilityMeasure (volume.tilted fun x : E => -U x)) :
    IsOpenPosMeasure ((volume.tilted fun x : E => -U x).prod (stdGaussian E)) := by
  have a : ∀ {W : E → ℝ}, IsProbabilityMeasure (volume.tilted fun x : E => -W x) →
      (volume : Measure E) ≪ volume.tilted fun x : E => -W x := fun {W} hW => by
    refine absolutelyContinuous_tilted ?_
    by_contra hn
    have := hW.measure_univ
    rw [tilted_of_not_integrable hn] at this
    simp at this
  have b := a (W := fun x : E => ‖x‖ ^ 2 / 2) (by rw [gauss_law]; infer_instance)
  rw [gauss_law] at b
  exact ((a h).prod b).isOpenPosMeasure

/-- **Two solutions differ by a constant.** -/
theorem unique {U : E → ℝ} {s : E → E} {η lam γ : ℝ} (T : Target U s η lam) (γ0 : 0 < γ) {φ φ' : E × E → ℝ}
    (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) (h' : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ') {f : E → ℝ} {c c' : ℝ}
    (e : ∀ z, gen s γ φ z = f z.1 - c) (e' : ∀ z, gen s γ φ' z = f z.1 - c') :
    ∀ z, φ z = φ' z + (∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) -
      ∫ z, φ' z ∂(volume.tilted fun x => -U x).prod (stdGaussian E)) := by
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  have P := GrowTheorem.prd_space one_pos T.smooth T.grad hs α0 inw
  have := P.prob
  have V0 := (ExplSize.quadN (E := E)).nonneg
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ z, φ z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) -
    ∫ z, φ' z ∂(volume.tilted fun x => -U x).prod (stdGaussian E) := ⟨_, rfl⟩
  have k : Test (fun z : E × E => ‖z‖ ^ 2) {0} fun z => φ z - (φ' z + a) := by
    have := (TS V0 ({0} : Set E)).sub_mem h ((TS V0 ({0} : Set E)).add_mem h' ⟨SC.const V0 a, fun _ _ _ => rfl⟩)
    exact this
  have g : ∀ z, gen s γ (fun z => φ z - (φ' z + a)) z = (fun _ : E => (0 : ℝ)) z.1 - (c - c') := fun z => by
    rw [ChainLimit.gen_sub s γ h.1.1 (h'.1.1.add contDiff_const), gen_add ExplSize.quadN h'.1 (SC.const V0 a),
      ChainLimit.gen_const, e, e']
    ring
  have i : Integrable φ ((volume.tilted fun x => -U x).prod (stdGaussian E)) := P.int _ h.1
  have i' : Integrable φ' ((volume.tilted fun x => -U x).prod (stdGaussian E)) := P.int _ h'.1
  have z0 : ∫ z, (φ z - (φ' z + a)) ∂(volume.tilted fun x => -U x).prod (stdGaussian E) = 0 := by
    have i3 : Integrable (fun z => φ' z + a) ((volume.tilted fun x => -U x).prod (stdGaussian E)) := i'.add (integrable_const a)
    rw [integral_sub i i3, integral_add i' (integrable_const a)]
    simp only [integral_const, probReal_univ, one_smul]
    rw [ha]; ring
  have b := (space_grad T.smooth T.grad hs α0 inw T.hess T.pos T.poinc γ0 k (f := fun _ => 0) (c := c - c') g).2 z0
  simp only [integral_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at b
  have i2 : Integrable (fun z => (φ z - (φ' z + a)) ^ 2) ((volume.tilted fun x => -U x).prod (stdGaussian E)) :=
    P.int _ (test_sq V0 k).1
  have ae := (integral_eq_zero_iff_of_nonneg (fun z => sq_nonneg _) i2).mp (le_antisymm b (integral_nonneg fun z => sq_nonneg _))
  have := open_pos P.prob
  have cont : Continuous fun z => (φ z - (φ' z + a)) ^ 2 := (test_sq V0 k).1.1.continuous
  have all := (cont.ae_eq_iff_eq _ continuous_const).mp ae
  intro z
  have := congrFun all z
  rw [← ha]
  have := pow_eq_zero_iff (two_ne_zero) |>.mp this
  linarith

section gauss
variable {m γ : ℝ}

/-- **The Gaussian target** `N(0, I / m)` satisfies the hypotheses with `η = lam = m`. -/
theorem gauss_target (m0 : 0 < m) : Target (fun x : E => m / 2 * ‖x‖ ^ 2) (fun x => -(m • x)) m m := by
  obtain ⟨S, hS⟩ := LogisticBias.force (CutSharp.BD.const (0 : E)) m
  simp only [zero_sub] at hS
  have g := full_grad (ι := Fin 0) (l := fun _ _ => 0) (r := fun _ _ => (0 : E)) (fun i => i.elim0) (fun i => i.elim0) m
  simp only [univ_eq_empty, sum_empty, zero_add, LogisticBias.full, zero_sub] at g
  refine target_low g.1 g.2 hS m0 fun x w => ?_
  have d : HasFDerivAt (fun x : E => -(m • x)) (-(m • ContinuousLinearMap.id ℝ E)) x := ((hasFDerivAt_id x).const_smul m).neg
  rw [d.fderiv]
  simp [real_inner_smul_left]

/-- The mean and the second moment of `⟨e, x⟩` under `N(0, I / m)`. -/
theorem gauss_mom (m0 : 0 < m) (e : E) : ∫ x, ⟪e, x⟫ ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) = 0 ∧
    ∫ x, ⟪e, x⟫ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) = ‖e‖ ^ 2 / m := by
  have T := gauss_target (E := E) m0
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  have P := GrowTheorem.prd_space one_pos T.smooth T.grad hs α0 inw
  have := P.prob
  have t := (ExplSize.mean_fn e).1
  have d : ∀ x, fderiv ℝ (fun x : E => ⟪e, x⟫) x = innerSL ℝ e := fun x => (innerSL ℝ e).fderiv
  have g : ∀ x, OverStep.gen (fun x : E => -(m • x)) (fun x : E => ⟪e, x⟫) x = -(m * ⟪e, x⟫) := fun x => by
    have d2 : fderiv ℝ (fderiv ℝ fun x : E => ⟪e, x⟫) x = 0 := by
      rw [show fderiv ℝ (fun x : E => ⟪e, x⟫) = fun _ => innerSL ℝ e from funext d]; simp
    rw [OverStep.gen, OverStep.lap, d, d2]; simp [inner_smul_right]
  constructor
  · have a := mean_L ExplSize.quadN P (scs_space hs) t
    simp only [g, integral_neg, integral_const_mul] at a
    have := neg_eq_zero.mp a
    exact (mul_eq_zero.mp this).resolve_left m0.ne'
  · have a := ibp ExplSize.quadN P (scs_space hs) t t
    have n : ∀ x : E, ∑ i, dir (stdOrthonormalBasis ℝ E i) (fun x : E => ⟪e, x⟫) x *
        dir (stdOrthonormalBasis ℝ E i) (fun x : E => ⟪e, x⟫) x = ‖e‖ ^ 2 := fun x => by
      simp only [← pow_two, norm_d]; exact (ExplSize.mean_fn e).2 x
    simp only [n, g] at a
    have i : Integrable (fun x : E => ⟪e, x⟫ ^ 2) (volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) :=
      int1 P (F := fun x : E => ⟪e, x⟫ ^ 2) (test_sq ExplSize.quadN.nonneg t).1
    have r : ∀ x : E, ‖e‖ ^ 2 + ⟪e, x⟫ * -(m * ⟪e, x⟫) = ‖e‖ ^ 2 - m * ⟪e, x⟫ ^ 2 := fun x => by ring
    simp only [r] at a
    rw [integral_sub (integrable_const _) (i.const_mul m), integral_const_mul] at a
    simp only [integral_const, probReal_univ, one_smul] at a
    rw [eq_div_iff m0.ne']; linarith

/-- The constant for `γ² ≥ 2 m`. -/
theorem low_sq (m0 : 0 < m) (γ0 : 0 < γ) (g1 : 2 * m ≤ γ ^ 2) : max (√2 / γ) (1 / √m) ^ 2 = 1 / m := by
  rw [← Cg_low m0 γ0, Cg_sq m0, max_eq_left (by linarith)]; field_simp; ring

/-- **An explicit solution** with mean zero, and its second moment. -/
theorem gauss_sol (m0 : 0 < m) (γ : ℝ) (e : E) : ∃ φ : E × E → ℝ, Test (fun z : E × E => ‖z‖ ^ 2) {0} φ ∧
    (∀ z, gen (fun x : E => -(m • x)) γ φ z = ⟪e, z.1⟫) ∧
    ∫ z, φ z ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) = 0 ∧
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) = 1 / m ^ 2 * ‖e‖ ^ 2 ∧
    ∫ z, φ z ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) =
      (γ ^ 2 / m ^ 3 + 1 / m ^ 2) * ‖e‖ ^ 2 := by
  have T := gauss_target (E := E) m0
  obtain ⟨S, hs⟩ := T.force
  obtain ⟨α, ζ, α0, inw⟩ := T.inward
  have P := GrowTheorem.prd_space one_pos T.smooth T.grad hs α0 inw
  have := P.prob
  have V0 := (ExplSize.quadN (E := E)).nonneg
  obtain ⟨a1, a2⟩ := ExplGrad.sharp m0 γ e
  obtain ⟨m1, m2⟩ := gauss_mom (E := E) m0 e
  have sx : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ⟪e, z.1⟫ := (ExplSize.mean_fn e).1.1
  have sv : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => ⟪e, z.2⟫ := SC_inner V0 (SC.const V0 e) (SC_snd ExplSize.quadN)
  have t : SC (fun z : E × E => ‖z‖ ^ 2) fun z : E × E => -(γ / m) * ⟪e, z.1⟫ - m⁻¹ * ⟪e, z.2⟫ := by
    have := (sx.smul (-(γ / m))).add (sv.smul (-m⁻¹))
    refine cast (congrArg (SC _) (funext fun z => ?_)) this
    simp only [smul_eq_mul]; ring
  have lm : ∫ v, ⟪e, v⟫ ∂stdGaussian E = 0 := lin_mean (innerSL ℝ e)
  obtain ⟨k2, k3⟩ := gauss_second ((innerSL ℝ e).smulRight (innerSL ℝ e))
  simp only [ContinuousLinearMap.smulRight_apply, _root_.smul_apply, smul_eq_mul, innerSL_apply_apply, ← pow_two] at k2 k3
  have k4 : ∑ i, ⟪e, stdOrthonormalBasis ℝ E i⟫ ^ 2 = ‖e‖ ^ 2 := (stdOrthonormalBasis ℝ E).sum_sq_inner_left e
  have k1 : Integrable (fun v : E => ⟪e, v⟫) (stdGaussian E) :=
    (innerSL ℝ e).integrable_comp ((IsGaussian.memLp_two_id (μ := stdGaussian E)).integrable (by norm_num))
  have fib1 : ∀ x : E, ∫ v, (-(γ / m) * ⟪e, x⟫ - m⁻¹ * ⟪e, v⟫) ∂stdGaussian E = -(γ / m) * ⟪e, x⟫ := fun x => by
    rw [integral_sub (integrable_const _) (k1.const_mul _), integral_const_mul m⁻¹, lm]; simp
  have fib2 : ∀ x : E, ∫ v, (-(γ / m) * ⟪e, x⟫ - m⁻¹ * ⟪e, v⟫) ^ 2 ∂stdGaussian E =
      (γ / m) ^ 2 * ⟪e, x⟫ ^ 2 + (m ^ 2)⁻¹ * ‖e‖ ^ 2 := fun x => by
    have r : ∀ v : E, (-(γ / m) * ⟪e, x⟫ - m⁻¹ * ⟪e, v⟫) ^ 2 = (γ / m) ^ 2 * ⟪e, x⟫ ^ 2 +
        ((2 * (γ / m) * ⟪e, x⟫ * m⁻¹) * ⟪e, v⟫ + (m ^ 2)⁻¹ * ⟪e, v⟫ ^ 2) := fun v => by ring
    simp only [r]
    refine (integral_add (integrable_const _) ((k1.const_mul _).add (k2.const_mul _))).trans ?_
    rw [integral_add' (k1.const_mul _) (k2.const_mul _), integral_const_mul (2 * (γ / m) * ⟪e, x⟫ * m⁻¹),
      integral_const_mul (m ^ 2)⁻¹, lm, k3, k4]; simp
  refine ⟨_, ⟨t, fun g hg z => by rw [Set.mem_singleton_iff.mp hg]; simp⟩, a1, ?_, ?_, ?_⟩
  · rw [integral_prod _ (P.int _ t)]
    simp only [fib1, integral_const_mul, m1, mul_zero]
  · simp only [a2, (ExplSize.mean_fn e).2, integral_const, probReal_univ, one_smul, one_div]
  · have i2 := P.int _ (test_sq V0 (Γ := {0}) ⟨t, fun g hg z => by rw [Set.mem_singleton_iff.mp hg]; simp⟩).1
    have i3 : Integrable (fun x : E => ⟪e, x⟫ ^ 2) (volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) :=
      int1 P (F := fun x : E => ⟪e, x⟫ ^ 2) (test_sq V0 (ExplSize.mean_fn e).1).1
    rw [integral_prod _ i2]
    simp only [fib2]
    rw [integral_add (i3.const_mul _) (integrable_const _), integral_const_mul, m2]
    simp only [integral_const, probReal_univ, one_smul]
    field_simp

/-- **Both bounds are equalities** for `N(0, I / m)`, `f = ⟨e, x⟩` and `γ² ≥ 2 m`, for every solution in the class. -/
theorem gauss_eq (m0 : 0 < m) (γ0 : 0 < γ) (g1 : 2 * m ≤ γ ^ 2) (e : E) {φ : E × E → ℝ}
    (h : Test (fun z : E × E => ‖z‖ ^ 2) {0} φ) {c : ℝ} (hφ : ∀ z, gen (fun x : E => -(m • x)) γ φ z = ⟪e, z.1⟫ - c) :
    ∫ z, ‖gv φ z‖ ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) =
        max (√2 / γ) (1 / √m) ^ 2 * ∫ x, (⟪e, x⟫ - ∫ y, ⟪e, y⟫ ∂volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) ^ 2
          ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) ∧
      (∫ z, φ z ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) = 0 →
        ∫ z, φ z ^ 2 ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)).prod (stdGaussian E) =
          (1 + γ ^ 2 * max (√2 / γ) (1 / √m) ^ 2) * max (√2 / γ) (1 / √m) ^ 2 *
            ∫ x, (⟪e, x⟫ - ∫ y, ⟪e, y⟫ ∂volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2)) ^ 2
              ∂(volume.tilted fun x : E => -(m / 2 * ‖x‖ ^ 2))) := by
  obtain ⟨ψ, t, a, z0, b1, b2⟩ := gauss_sol m0 γ e
  obtain ⟨m1, m2⟩ := gauss_mom (E := E) m0 e
  have u := unique (gauss_target (E := E) m0) γ0 h t (f := fun x => ⟪e, x⟫) (c' := 0) hφ (fun z => by rw [a, sub_zero])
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

end gauss

end RTS.HypoEq
