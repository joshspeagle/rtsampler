import RTS.Collapse.UnitSpeed.UnitSpeedThermostat

/-!
# The unit-speed step with a noise covariance that depends on the position (`thm:unit-speed`(i))

The covariance `R(y)²` is evaluated at the midpoint `y`. It is continuous, invertible and bounded by `ζ/h²`. Then a stationary law
exists, every stationary law has a density, and the mean of `(|v|/τ - √D)²` is bounded by a constant that depends on the refresh
factor only.
-/

open MeasureTheory Measure Real ProbabilityTheory Topology
open scoped RealInnerProductSpace ENNReal

set_option linter.unusedSectionVars false

namespace RTS.SphereDirectionalField

open Sampler ProductStart GaussOp MidpointLaw CoordPath SphereDirectionalStep SphereDirectionalLinear SphereDirectionalAC
  SphereDirectionalExist

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {h c s ζ : ℝ} {Z P R : E → E →L[ℝ] E}

/-- Assumptions for a covariance `R(y)²` that depends on the midpoint `y`. -/
structure Fld (h c s ζ : ℝ) (Z P R : E → E →L[ℝ] E) : Prop where
  con : ∀ y, Con h c s ζ (Z y) (P y) (R y)
  cR : Continuous R
  inj : ∀ y x, R y x = 0 → x = 0

theorem Fld.cZ (A : Fld h c s ζ Z P R) : Continuous Z := by
  have : Z = fun y => h ^ 2 • (R y).comp (R y) := by funext y; ext x; exact ((A.con y).sqR x).symm
  rw [this]; exact (continuous_const (y := h ^ 2)).smul (A.cR.clm_comp A.cR)

theorem Fld.cP (A : Fld h c s ζ Z P R) : Continuous P := by
  have key : ∀ y y', ‖P y - P y'‖ ≤ ‖Z y' - Z y‖ := fun y y' => by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h1 := (A.con y').D.inv' x
    have h2 := (A.con y).D.inv (P y' x)
    have h3 : P y x - P y' x = P y ((1 / 4 : ℝ) • (Z y' (P y' x) - Z y (P y' x))) := by
      calc _ = P y (P y' x + (1 / 4 : ℝ) • Z y' (P y' x)) - P y (P y' x + (1 / 4 : ℝ) • Z y (P y' x)) := by rw [h1, h2]
        _ = P y ((P y' x + (1 / 4 : ℝ) • Z y' (P y' x)) - (P y' x + (1 / 4 : ℝ) • Z y (P y' x))) := (map_sub _ _ _).symm
        _ = _ := by congr 1; module
    change ‖P y x - P y' x‖ ≤ _
    rw [h3]
    refine (damp_one (A.con y).D _).2.trans ?_
    rw [norm_smul, norm_of_nonneg (by norm_num)]
    have h4 : ‖Z y' (P y' x) - Z y (P y' x)‖ ≤ ‖Z y' - Z y‖ * ‖x‖ :=
      ((Z y' - Z y).le_opNorm (P y' x)).trans (mul_le_mul_of_nonneg_left (damp_one (A.con y').D x).2 (norm_nonneg _))
    have := norm_nonneg (Z y' (P y' x) - Z y (P y' x))
    linarith
  rw [continuous_iff_continuousAt]
  intro y
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Filter.Tendsto (fun y' => ‖Z y - Z y'‖) (𝓝 y) (𝓝 0) := by
    have : Continuous fun y' => ‖Z y - Z y'‖ := (continuous_const.sub A.cZ).norm
    simpa using this.tendsto y
  exact squeeze_zero (fun _ => norm_nonneg _) (fun y' => key y' y) h1

theorem Fld.par (A : Fld h c s ζ Z P R) : Par h c s Z P R := by
  have a := A.con 0
  exact ⟨a.h0, a.h2, a.c0, a.s0, a.cs, fun y => (A.con y).D, fun y => (A.con y).symR, fun y => (A.con y).sqR,
    ((A.cP.comp continuous_fst).clm_apply continuous_snd).measurable,
        ((A.cR.comp continuous_fst).clm_apply continuous_snd).measurable⟩

/-- The new velocity for the midpoint `y`. -/
noncomputable def vn (h : ℝ) (P R : E → E →L[ℝ] E) (y w g : E) : E := ((2 : ℝ) • P y w - w) + h • P y (-y + R y g)

theorem kstep_eq (h : ℝ) (P R : E → E →L[ℝ] E) (z : E × E) (g : E) : kstep h P R z g =
    ((z.1 + (h / 2) • z.2) + (h / 2) • vn h P R (z.1 + (h / 2) • z.2) z.2 g, vn h P R (z.1 + (h / 2) • z.2) z.2 g) := rfl

/-- The preimage of a null set under an affine map with injective linear part is a null set. -/
theorem null_inj {L : E →L[ℝ] E} (hL : ∀ x, L x = 0 → x = 0) (a : E) {B : Set E} (hB : (volume : Measure E) B = 0) :
    (volume : Measure E) {g | a + L g ∈ B} = 0 := by
  have hu : IsUnit (L : E →ₗ[ℝ] E) := (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot'.mpr fun x hx => hL x hx)
  have hd : LinearMap.det (L : E →ₗ[ℝ] E) ≠ 0 := (LinearMap.isUnit_det _ hu).ne_zero
  have := Measure.addHaar_preimage_linearMap (volume : Measure E) hd ((fun x => a + x) ⁻¹' B)
  rw [measure_preimage_add, hB, mul_zero] at this
  exact this

theorem vn_split (h : ℝ) (P R : E → E →L[ℝ] E) (y w g : E) :
    vn h P R y w g = (((2 : ℝ) • P y w - w) - h • P y y) + (h • (P y).comp (R y)) g := by
  change _ = (((2 : ℝ) • P y w - w) - h • P y y) + h • P y (R y g)
  unfold vn; rw [map_add, map_neg]; module

theorem inj_PR (A : Fld h c s ζ Z P R) (y x : E) (hx : (h • (P y).comp (R y)) x = 0) : x = 0 := by
  have h1 : h • P y (R y x) = 0 := hx
  have h2 := (smul_eq_zero.mp h1).resolve_left (A.con y).h0.ne'
  have h3 := (A.con y).D.inv' (R y x)
  rw [h2, map_zero, smul_zero, add_zero] at h3
  exact A.inj y x h3.symm

/-- **From every state the next state avoids a given null set almost surely.** -/
theorem op_null (A : Fld h c s ζ Z P R) (e : Dir E) {B : Set (E × E)} (mB : MeasurableSet B)
    (hB : ((volume : Measure E).prod volume) B = 0) (z : E × E) :
    Op (Ph h c s P R e) (NN E) (B.indicator (1 : E × E → ℝ≥0∞)) z = 0 := by
  have a := A.con 0
  obtain ⟨t0, -, m0⟩ := ta_facts a.h0 a.h2
  have mF : Measurable (B.indicator (1 : E × E → ℝ≥0∞)) := measurable_one.indicator mB
  let Sh : E × E → E × E := fun q => (q.1 + (h / 2) • q.2, q.2)
  have mSh : Measurable Sh := by fun_prop
  have mB' : MeasurableSet (Sh ⁻¹' B) := mSh mB
  have hB' : ((volume : Measure E).prod volume) (Sh ⁻¹' B) = 0 := by
    rw [Measure.prod_apply_symm mB', ← hB, Measure.prod_apply_symm mB]
    refine lintegral_congr fun v => ?_
    exact measure_preimage_add_right (volume : Measure E) ((h / 2) • v) ((fun x => (x, v)) ⁻¹' B)
  rw [Measure.measure_prod_null mB'] at hB'
  let N0 : Set E := {y | (volume : Measure E) (Prod.mk y ⁻¹' (Sh ⁻¹' B)) ≠ 0}
  have hN : (volume : Measure E) N0 = 0 := hB'
  rw [Op_two A.par e mF]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  have t1 : h / 2 * (ta h * s) ≠ 0 := by have := a.h0; have := a.s0; positivity
  have n1 := RadialFreq.absCont (null_scale t1 (z.1 + (h / 2) • refr h c s e z.2 0) hN)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp n1] with ξ hξ
  obtain ⟨y, hy⟩ : ∃ y, y = z.1 + (h / 2) • refr h c s e z.2 ξ := ⟨_, rfl⟩
  have y0 : (volume : Measure E) (Prod.mk y ⁻¹' (Sh ⁻¹' B)) = 0 := by
    by_contra hne
    apply hξ
    change z.1 + (h / 2) • refr h c s e z.2 0 + (h / 2 * (ta h * s)) • ξ ∈ N0
    have : z.1 + (h / 2) • refr h c s e z.2 0 + (h / 2 * (ta h * s)) • ξ = y := by rw [hy, refr_split h c s e z.2 ξ]; module
    rw [this]; exact hne
  have n2 := RadialFreq.absCont (null_inj (inj_PR A y)
    (((2 : ℝ) • P y (refr h c s e z.2 ξ) - refr h c s e z.2 ξ) - h • P y y) y0)
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp n2] with g hg
  refine Set.indicator_of_notMem (fun hm => hg ?_) _
  rw [Set.mem_setOf_eq, ← vn_split]
  rw [kstep_eq] at hm
  simp only [← hy] at hm
  exact hm

/-- **Every stationary law has a density** when the covariance is invertible. -/
theorem ac (A : Fld h c s ζ Z P R) (e : Dir E) {μ : Measure (E × E)} [IsProbabilityMeasure μ]
    (st : Stat (Ph h c s P R e) (NN E) μ) : μ ≪ (volume : Measure E).prod volume := by
  refine AbsolutelyContinuous.mk fun B mB hB => ?_
  have h1 := st.lint (Ph_meas A.par e) (f := B.indicator (1 : E × E → ℝ≥0∞)) (measurable_one.indicator mB)
  rw [lintegral_indicator_one mB, lintegral_congr (op_null A e mB hB), lintegral_zero] at h1
  exact h1

theorem vol_pi (h0 : 0 < h) (h2 : h < 2) : (volume : Measure E).prod volume ≪ Pi0 E h := by
  obtain ⟨t0, -, -⟩ := ta_facts h0 h2
  refine vol_ac.prod (AbsolutelyContinuous.mk fun B mB hB => ?_)
  rw [Measure.map_apply (by fun_prop) mB] at hB
  have h1 := vol_ac hB
  have h3 := null_scale (inv_ne_zero t0.ne') (0 : E) h1
  refine Eq.trans (congrArg _ ?_) h3
  ext x
  simp only [Set.mem_setOf_eq, zero_add, Set.mem_preimage, smul_smul, mul_inv_cancel₀ t0.ne', one_smul]

/-! ### Existence -/

theorem R_le (A : Fld h c s ζ Z P R) (y g : E) : h * ‖R y g‖ ≤ √ζ * ‖g‖ := by
  have a := A.con y
  refine le_of_sq_le_sq ?_ (by positivity) |> fun h => h
  rw [mul_pow, mul_pow, sq_sqrt a.z0]
  have h1 : h ^ 2 * ‖R y g‖ ^ 2 = ⟪Z y g, g⟫ := by
    rw [← a.sqR, real_inner_smul_left, a.symR, real_inner_self_eq_norm_sq]
  rw [h1]
  calc _ ≤ ‖Z y g‖ * ‖g‖ := real_inner_le_norm _ _
    _ ≤ ζ * ‖g‖ * ‖g‖ := mul_le_mul_of_nonneg_right (a.z g) (norm_nonneg _)
    _ = _ := by ring

/-- The new position for one step. -/
theorem x_step (A : Fld h c s ζ Z P R) {a : ℝ} (ha : a = h ^ 2 * (1 - h ^ 2 / 4) / (1 + ζ / 4) ^ 2) (a1 : a ≤ 1) (x w g : E) :
    ‖(kstep h P R (x, w) g).1‖ ≤ √(1 - a) * ‖x‖ + (2 * ‖w‖ + √ζ * ‖g‖) := by
  obtain ⟨y, hy⟩ : ∃ y, y = x + (h / 2) • w := ⟨_, rfl⟩
  have c0 := A.con y
  have h0 := c0.h0
  have h2 := c0.h2
  have a0 : 0 ≤ a := by have := (ta_facts h0 h2).2.2; have := c0.z0; rw [ha]; positivity
  have e1 : (kstep h P R (x, w) g).1 = (y - (h ^ 2 / 2) • P y y) + ((h / 2) • ((2 : ℝ) • P y w - w) +
      (h / 2) • P y (h • R y g)) := by
    rw [kstep_eq]; simp only [← hy]; unfold vn; rw [map_add, map_neg, map_smul]; module
  have b1 : ‖y - (h ^ 2 / 2) • P y y‖ ≤ √(1 - a) * ‖y‖ := by
    have := pos_contr c0 y
    rw [← ha] at this
    refine le_of_sq_le_sq ?_ (by positivity) |> fun h => h
    rw [mul_pow, sq_sqrt (by linarith)]; exact this
  have b2 : ‖y‖ ≤ ‖x‖ + ‖w‖ := by
    rw [hy]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have b3 : ‖(h / 2) • ((2 : ℝ) • P y w - w)‖ ≤ ‖w‖ := by
    rw [norm_smul, norm_of_nonneg (by positivity)]
    have := damp_le c0.D w
    have := norm_nonneg ((2 : ℝ) • P y w - w)
    nlinarith
  have b4 : ‖(h / 2) • P y (h • R y g)‖ ≤ √ζ * ‖g‖ := by
    rw [norm_smul, norm_of_nonneg (by positivity)]
    have q1 := (damp_one c0.D (h • R y g)).2
    rw [norm_smul, norm_of_nonneg h0.le] at q1
    have q2 := q1.trans (R_le A y g)
    have := norm_nonneg (P y (h • R y g))
    nlinarith
  have r1 : √(1 - a) ≤ 1 := by rw [sqrt_le_left (by norm_num)]; linarith
  have b5 := mul_le_mul_of_nonneg_left b2 (sqrt_nonneg (1 - a))
  have b6 := mul_le_mul_of_nonneg_right r1 (norm_nonneg w)
  rw [e1]
  have := norm_add₃_le (a := y - (h ^ 2 / 2) • P y y) (b := (h / 2) • ((2 : ℝ) • P y w - w)) (c := (h / 2) • P y (h • R y g))
  rw [add_assoc] at this
  linarith

/-- The step as a function of the position and of the direction of the old velocity. -/
noncomputable def kf (h c s : ℝ) (P R : E → E →L[ℝ] E) (p : (E × Dir E) × (E × E)) : E × E :=
  kstep h P R (p.1.1, ta h • (c • (rd E • (p.1.2 : E)) + s • p.2.1)) p.2.2

theorem kf_meas (A : Fld h c s ζ Z P R) : Measurable (kf h c s P R) := by
  refine (kstep_meas A.par).comp ((measurable_fst.fst.prodMk ?_).prodMk measurable_snd.snd)
  have h1 : Measurable fun p : (E × Dir E) × (E × E) => (p.1.2 : E) := measurable_subtype_coe.comp measurable_fst.snd
  have h2 : Measurable fun p : (E × Dir E) × (E × E) => p.2.1 := measurable_snd.fst
  exact (((h1.const_smul (rd E)).const_smul c).add (h2.const_smul s)).const_smul (ta h)

theorem kf_cont (A : Fld h c s ζ Z P R) (ω : E × E) : Continuous fun y : E × Dir E => kf h c s P R (y, ω) := by
  have c1 : Continuous fun y : E × Dir E => (y.2 : E) := continuous_subtype_val.comp continuous_snd
  have cw : Continuous fun y : E × Dir E => ta h • (c • (rd E • (y.2 : E)) + s • ω.1) := by fun_prop
  have cy : Continuous fun y : E × Dir E => y.1 + (h / 2) • (ta h • (c • (rd E • (y.2 : E)) + s • ω.1)) := by fun_prop
  have cPy := A.cP.comp cy
  have cRy := A.cR.comp cy
  have cv : Continuous fun y : E × Dir E => vn h P R (y.1 + (h / 2) • (ta h • (c • (rd E • (y.2 : E)) + s • ω.1)))
      (ta h • (c • (rd E • (y.2 : E)) + s • ω.1)) ω.2 := by
    unfold vn
    exact (((cPy.clm_apply cw).const_smul (2 : ℝ)).sub cw).add
      ((cPy.clm_apply (cy.neg.add (cRy.clm_apply continuous_const))).const_smul h)
  exact (cy.add (cv.const_smul (h / 2))).prodMk cv

/-- **A stationary law exists.** -/
theorem exists_law [Nontrivial E] (A : Fld h c s ζ Z P R) (e : Dir E) : ∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧
    Stat (Ph h c s P R e) (NN E) μ := by
  have a := A.con 0
  have h0 := a.h0
  have h2 := a.h2
  have z0 := a.z0
  obtain ⟨t0, -, m0⟩ := ta_facts h0 h2
  obtain ⟨d0, -⟩ := rd_facts (E := E)
  have mk := kf_meas A
  have mp := pd_meas (E := E) e
  -- the new velocity is almost surely nonzero
  have ct : ∀ y : E × Dir E, ∀ᵐ ω ∂NN E, ContinuousAt (fun y => pd e (kf h c s P R (y, ω))) y := fun y => by
    have ne : ∀ᵐ ω ∂NN E, (kf h c s P R (y, ω)).2 ≠ 0 := by
      have ms : MeasurableSet {ω : E × E | (kf h c s P R (y, ω)).2 = 0} :=
        (measurable_snd.comp (mk.comp measurable_prodMk_left)) (measurableSet_singleton 0)
      have key : NN E {ω : E × E | (kf h c s P R (y, ω)).2 = 0} = 0 := by
        rw [NN, Measure.prod_apply ms]
        refine (lintegral_congr fun ξ => ?_).trans lintegral_zero
        obtain ⟨w, hw⟩ : ∃ w, w = ta h • (c • (rd E • (y.2 : E)) + s • ξ) := ⟨_, rfl⟩
        obtain ⟨y', hy'⟩ : ∃ y', y' = y.1 + (h / 2) • w := ⟨_, rfl⟩
        have n := RadialFreq.absCont (null_inj (inj_PR A y') (((2 : ℝ) • P y' w - w) - h • P y' y')
          (measure_singleton (0 : E)))
        refine Eq.trans (congrArg _ ?_) n
        ext g
        simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff]
        rw [← vn_split, hy', hw]; rfl
      exact measure_eq_zero_iff_ae_notMem.mp key
    filter_upwards [ne] with ω hω
    have cc := kf_cont A ω
    exact (continuous_fst.comp cc).continuousAt.prodMk
      (ContinuousAt.comp (f := fun y : E × Dir E => (kf h c s P R (y, ω)).2)
          (dir_cont e hω) (continuous_snd.comp cc).continuousAt)
  -- drift of `|x|²`
  have z1 : 1 ≤ 1 + ζ / 4 := by linarith
  obtain ⟨a', ha⟩ : ∃ a', a' = h ^ 2 * (1 - h ^ 2 / 4) / (1 + ζ / 4) ^ 2 := ⟨_, rfl⟩
  have a0 : 0 < a' := by rw [ha]; positivity
  have a1 : a' ≤ 1 := by
    rw [ha, div_le_one (by positivity)]
    have : h ^ 2 * (1 - h ^ 2 / 4) ≤ 1 := by nlinarith [sq_nonneg (h ^ 2 / 2 - 1)]
    nlinarith
  have c1' : c ≤ 1 := by nlinarith [a.cs, sq_nonneg s, a.c0]
  have s1' : s ≤ 1 := by nlinarith [a.cs, sq_nonneg c, a.s0]
  let H : E × E → ℝ := fun ω => (1 + 1 / a') * (16 * ta h ^ 2 * (rd E ^ 2 + ‖ω.1‖ ^ 2) + 2 * ζ * ‖ω.2‖ ^ 2)
  have n2 : Integrable (fun x : E => ‖x‖ ^ 2) (stdGaussian E) := ChiMoments.integrable_norm 2
  have i1 : Integrable (fun ω : E × E => ‖ω.1‖ ^ 2) (NN E) := n2.comp_fst _
  have i2 : Integrable (fun ω : E × E => ‖ω.2‖ ^ 2) (NN E) := n2.comp_snd _
  have iH : Integrable H (NN E) := ((((integrable_const _).add i1).const_mul _).add (i2.const_mul _)).const_mul _
  have H0 : ∀ ω, 0 ≤ H ω := fun ω => by positivity
  let G : E × Dir E → ℝ≥0∞ := fun y => ENNReal.ofReal (‖y.1‖ ^ 2)
  have mG : Measurable G := by fun_prop
  have pt : ∀ (y : E × Dir E) (ω : E × E), ‖(kf h c s P R (y, ω)).1‖ ^ 2 ≤ H ω + (1 - a' ^ 2) * ‖y.1‖ ^ 2 := fun y ω => by
    obtain ⟨w, hw⟩ : ∃ w, w = ta h • (c • (rd E • (y.2 : E)) + s • ω.1) := ⟨_, rfl⟩
    have b1 := x_step A ha a1 y.1 w ω.2
    have hu : ‖(y.2 : E)‖ = 1 := by simpa using y.2.2
    have w1 : ‖w‖ ≤ ta h * (rd E + ‖ω.1‖) := by
      rw [hw, norm_smul, norm_of_nonneg t0.le]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) t0.le
      rw [norm_smul, norm_smul, norm_smul, norm_of_nonneg a.c0, norm_of_nonneg a.s0.le, norm_of_nonneg d0.le, hu, mul_one]
      nlinarith [norm_nonneg ω.1]
    obtain ⟨X, hX⟩ : ∃ X, X = √(1 - a') * ‖y.1‖ := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = 2 * (ta h * (rd E + ‖ω.1‖)) + √ζ * ‖ω.2‖ := ⟨_, rfl⟩
    have X0 : 0 ≤ X := by rw [hX]; positivity
    have Y0 : 0 ≤ Y := by rw [hY]; positivity
    have b2 : ‖(kf h c s P R (y, ω)).1‖ ≤ X + Y := by
      have e1 : (kf h c s P R (y, ω)).1 = (kstep h P R (y.1, w) ω.2).1 := by rw [hw]; rfl
      rw [e1, hX, hY]; linarith
    have b3 : (X + Y) ^ 2 ≤ (1 + a') * X ^ 2 + (1 + 1 / a') * Y ^ 2 := by
      have e2 : (1 + a') * X ^ 2 + (1 + 1 / a') * Y ^ 2 - (X + Y) ^ 2 = (a' * X - Y) ^ 2 / a' := by field_simp; ring
      have : 0 ≤ (a' * X - Y) ^ 2 / a' := by positivity
      linarith
    have b4 : X ^ 2 = (1 - a') * ‖y.1‖ ^ 2 := by rw [hX, mul_pow, sq_sqrt (by linarith)]
    have b5 : Y ^ 2 ≤ 16 * ta h ^ 2 * (rd E ^ 2 + ‖ω.1‖ ^ 2) + 2 * ζ * ‖ω.2‖ ^ 2 := by
      have k1 : (rd E + ‖ω.1‖) ^ 2 ≤ 2 * (rd E ^ 2 + ‖ω.1‖ ^ 2) := by nlinarith [sq_nonneg (rd E - ‖ω.1‖)]
      have k2 := mul_le_mul_of_nonneg_left k1 (sq_nonneg (ta h))
      have k3 : (√ζ * ‖ω.2‖) ^ 2 = ζ * ‖ω.2‖ ^ 2 := by rw [mul_pow, sq_sqrt z0]
      rw [hY]
      nlinarith [sq_nonneg (2 * (ta h * (rd E + ‖ω.1‖)) - √ζ * ‖ω.2‖)]
    have b6 := mul_le_mul_of_nonneg_left b5 (by positivity : 0 ≤ 1 + 1 / a')
    refine (pow_le_pow_left₀ (norm_nonneg _) b2 2).trans (b3.trans ?_)
    rw [b4]
    have e2 : (1 + a') * ((1 - a') * ‖y.1‖ ^ 2) = (1 - a' ^ 2) * ‖y.1‖ ^ 2 := by ring
    rw [e2]; linarith
  have c0 : 0 ≤ 1 - a' ^ 2 := by nlinarith
  have c1 : 1 - a' ^ 2 < 1 := by nlinarith
  have b0 : 0 ≤ ∫ ω, H ω ∂NN E := integral_nonneg H0
  have dr : ∀ y, Op (fun p => pd e (kf h c s P R p)) (NN E) G y ≤ ENNReal.ofReal (∫ ω, H ω ∂NN E) +
      ENNReal.ofReal (1 - a' ^ 2) * G y :=
    fun y => by
      calc _ ≤ ∫⁻ ω, (ENNReal.ofReal (H ω) + ENNReal.ofReal (1 - a' ^ 2) * G y) ∂NN E := by
            refine lintegral_mono fun ω => ?_
            rw [← ENNReal.ofReal_mul c0, ← ENNReal.ofReal_add (H0 ω) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (pt y ω)
        _ = _ := by
            rw [lintegral_add_right _ measurable_const, ofReal_integral_eq_lintegral_ofReal iH (.of_forall H0)]
            simp
  obtain ⟨m, hm, hc⟩ := CoordAffine.exists_half c0 c1
  have it := CoordAffine.iter_drift (mp.comp mk) b0 c0 c1 dr
  obtain ⟨ν, pν, sν⟩ := CoordExist.exists_stat (Φ := fun p => pd e (kf h c s P R p)) (mp.comp mk) ct mG (fun n => by
      refine ⟨Metric.closedBall 0 (√n) ×ˢ Set.univ, (isCompact_closedBall _ _).prod isCompact_univ,
          fun y hy => ⟨?_, Set.mem_univ _⟩⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine Real.le_sqrt_of_sq_le ?_
      have hy' : ENNReal.ofReal (‖y.1‖ ^ 2) < ENNReal.ofReal n := by rw [ENNReal.ofReal_natCast]; exact hy
      exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)).mp hy').le) hm
    (b := ENNReal.ofReal ((∫ ω, H ω ∂NN E) / (1 - (1 - a' ^ 2)))) ENNReal.ofReal_ne_top
    (fun y => (it m y).trans (add_le_add_right (mul_le_mul_left hc _) _)) ((0 : E), e) fun j _ => by
      refine ne_top_of_le_ne_top ?_ (it j ((0 : E), e))
      exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  -- the stationary law of the chain on `E × E`
  have p1 : IsProbabilityMeasure ((ν.prod (NN E)).map (kf h c s P R)) :=
    (Measure.isProbabilityMeasure_map_iff mk.aemeasurable).mpr inferInstance
  refine ⟨(ν.prod (NN E)).map (kf h c s P R), p1, ?_⟩
  have h1 : ((ν.prod (NN E)).map (kf h c s P R)).map (pd e) = ν := by rw [Measure.map_map mp mk]; exact sν
  have h3 := Measure.map_prod_map ((ν.prod (NN E)).map (kf h c s P R)) (NN E) mp (measurable_id (α := E × E))
  rw [h1, Measure.map_id] at h3
  change (((ν.prod (NN E)).map (kf h c s P R)).prod (NN E)).map (Ph h c s P R e) = _
  have h4 : (Ph h c s P R e) = kf h c s P R ∘ Prod.map (pd e) id := by funext p; rfl
  rw [h4, ← Measure.map_map mk (mp.prodMap measurable_id), ← h3]

/-- **`thm:unit-speed`(i).** The constant depends on the refresh factor only. -/
theorem field (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) : ∃ C : ℝ, 0 < C ∧ ∀ (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] (h ζ : ℝ)
    (Z P R : E → E →L[ℝ] E) (e : Dir E), Fld h c s ζ Z P R →
      (∃ μ : Measure (E × E), IsProbabilityMeasure μ ∧ Stat (Ph h c s P R e) (NN E) μ) ∧
      ∀ μ : Measure (E × E), IsProbabilityMeasure μ → Stat (Ph h c s P R e) (NN E) μ → μ ≪ (volume : Measure E).prod volume ∧
        ∫⁻ z, ENNReal.ofReal ((‖z.2‖ / ta h - √(Module.finrank ℝ E)) ^ 2) ∂μ ≤ ENNReal.ofReal C := by
  obtain ⟨C, C0, H⟩ := speed s0 cs
  refine ⟨C, C0, fun E _ _ _ _ _ _ h ζ Z P R e A => ⟨exists_law A e, fun μ _ st => ?_⟩⟩
  have a := ac A e st
  exact ⟨a, H E h Z P R e μ A.par st (a.trans (vol_pi (A.con 0).h0 (A.con 0).h2))⟩

/-- The assumptions hold for every continuous, symmetric, injective `R` with `h² ‖R(y)‖² ≤ ζ`. -/
theorem fld_exists (h0 : 0 < h) (h2 : h < 2) (c0 : 0 ≤ c) (s0 : 0 < s) (cs : c ^ 2 + s ^ 2 = 1) (R : E → E →L[ℝ] E)
    (cR : Continuous R) (sy : ∀ y a b, ⟪R y a, b⟫ = ⟪a, R y b⟫) (inj : ∀ y x, R y x = 0 → x = 0)
    (hR : ∀ y, h ^ 2 * ‖R y‖ ^ 2 ≤ ζ) : ∃ Z P, Fld h c s ζ Z P R := by
  choose P hP using fun y => SphereDirectional.con_exists (ζ := ζ) h0 h2 c0 s0 cs (R y) (sy y) (hR y)
  exact ⟨fun y => h ^ 2 • (R y).comp (R y), P, hP, cR, inj⟩

end RTS.SphereDirectionalField
