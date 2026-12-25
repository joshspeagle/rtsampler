import RTS.Bias.RadialTargets.BiasFirstOrder
import RTS.Bias.Shadow.ShadowStatements

/-!
# Targets with a Lipschitz score and a confining drift (paper: `def:tame`)

`Tame L m b M Γ γ` collects the conditions on the target `π = e^{-L}`: `L ∈ C⁶`, `‖∇²L‖ ≤ M`, `x·∇L ≥ m|x|² - b`, a third derivative of at most
exponential growth, and total mass one. Then every `e^{C|x|}` is integrable (`Tame.expint`), and the energy error of `K` steps of size
`h = S/K` satisfies `|W| ≤ C (1 + |x|)` and `|W| ≤ h² A e^{B|x|}` at every start (`Tame.crude`, `Tame.dom`).
-/

open MeasureTheory Measure Real Set Filter Topology
open scoped ENNReal RealInnerProductSpace ContDiff

namespace RTS.BiasTame

open Sampler FlowSteps ShadowThm ShadowDensity AvgKick BiasKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The conditions on the target. -/
structure Tame (L : E → ℝ) (m b M Γ γ : ℝ) : Prop where
  smooth : ContDiff ℝ 6 L
  m0 : 0 < m
  b0 : 0 ≤ b
  M0 : 0 < M
  G0 : 0 ≤ Γ
  g0 : 0 ≤ γ
  diss : ∀ x, m * ‖x‖ ^ 2 - b ≤ ⟪x, gradient L x⟫
  hess : ∀ x, ‖Hess L x‖ ≤ M
  third : ∀ x y, ‖y - x‖ ≤ 1 → ‖Hess L y - Hess L x‖ ≤ Γ * exp (γ * ‖x‖) * ‖y - x‖
  mass : ∫⁻ x, ENNReal.ofReal (exp (-L x)) = 1

variable {L : E → ℝ} {m b M Γ γ : ℝ}

theorem Tame.prob (h : Tame L m b M Γ γ) : IsProbabilityMeasure (pos L) := by
  constructor; rw [pos, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact h.mass

theorem Tame.score (h : Tame L m b M Γ γ) : FlowInvariance.Score L (scr L) :=
  FlowInvariance.Score.of_contDiff (h.smooth.of_le (by norm_num))

theorem Tame.contScr (h : Tame L m b M Γ γ) : ContDiff ℝ 5 (scr L) := contDiff_score h.smooth (by norm_num)

theorem Tame.contGrad (h : Tame L m b M Γ γ) : ContDiff ℝ 5 (gradient L) := by
  have := h.contScr.neg
  have e : (fun x => -(scr L x)) = gradient L := by funext x; simp [scr]
  rwa [e] at this

theorem Tame.hasD (h : Tame L m b M Γ γ) (x : E) : HasFDerivAt (gradient L) (Hess L x) x :=
  (h.contGrad.differentiable (by norm_num) x).hasFDerivAt

theorem Tame.lip (h : Tame L m b M Γ γ) (x y : E) : ‖scr L x - scr L y‖ ≤ M * ‖x - y‖ := by
  have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := gradient L) (f' := Hess L) (s := univ) (C := M)
    (fun z _ => (h.hasD z).hasFDerivWithinAt) (fun z _ => h.hess z) convex_univ (mem_univ y) (mem_univ x)
  have e : scr L x - scr L y = -(gradient L x - gradient L y) := by simp only [scr]; abel
  rw [e, norm_neg]; exact this

theorem Tame.growth (h : Tame L m b M Γ γ) (x : E) : ‖scr L x‖ ≤ ‖scr L 0‖ + M * ‖x‖ := by
  have h1 := h.lip x 0
  rw [sub_zero] at h1
  have h2 := norm_sub_norm_le (scr L x) (scr L 0)
  linarith

/-- Derivative of `L` along a line. -/
theorem Tame.line (h : Tame L m b M Γ γ) (x v : E) (t : ℝ) : HasDerivAt (fun t : ℝ => L (x + t • v)) (-⟪scr L (x + t • v), v⟫) t := by
  have h1 := (h.score.grad (x + t • v)).hasFDerivAt.comp_hasDerivAt t (ShadowDensity.line x v t)
  have e : InnerProductSpace.toDual ℝ E (-(scr L (x + t • v))) v = -⟪scr L (x + t • v), v⟫ := by
    rw [InnerProductSpace.toDual_apply_apply, inner_neg_left]
  rw [← e]; exact h1

/-- `L` grows at least like `(m/4)|x|²`. -/
theorem Tame.lower (h : Tame L m b M Γ γ) : ∃ C, ∀ x, m / 4 * ‖x‖ ^ 2 - C ≤ L x := by
  have m0 := h.m0
  have b0 := h.b0
  have cL : Continuous L := h.smooth.continuous
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E) 1).exists_bound_of_continuousOn cL.continuousOn
  have A0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simp))
  refine ⟨A + m / 2 + b ^ 2 / m, fun x => ?_⟩
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · have h1 := (abs_le.mp (hA x (by simpa using hx))).1
    have h2 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hx
    have h3 : 0 ≤ b ^ 2 / m := by positivity
    nlinarith
  · obtain ⟨r, hr⟩ : ∃ r, r = ‖x‖ := ⟨_, rfl⟩
    rw [← hr] at hx ⊢
    have r0 : 0 < r := by linarith
    obtain ⟨v, hv⟩ : ∃ v : E, v = r⁻¹ • x := ⟨_, rfl⟩
    have nv : ‖v‖ = 1 := by rw [hv, norm_smul, norm_inv, Real.norm_of_nonneg r0.le, ← hr, inv_mul_cancel₀ r0.ne']
    have xv : x = r • v := by rw [hv, smul_smul, mul_inv_cancel₀ r0.ne', one_smul]
    let G : ℝ → ℝ := fun t => L (0 + t • v) - m / 2 * t ^ 2 + b * t
    have dG : ∀ t, HasDerivAt G (-⟪scr L (0 + t • v), v⟫ - m / 2 * (2 * t) + b) t := fun t => by
      have h1 := ((h.line 0 v t).sub ((hasDerivAt_pow 2 t).const_mul (m / 2))).add ((hasDerivAt_id t).const_mul b)
      have e : -⟪scr L (0 + t • v), v⟫ - m / 2 * (2 * t) + b = -⟪scr L (0 + t • v), v⟫ - m / 2 * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) + b * 1 := by
        norm_num
      rw [e]; exact h1
    have mono : MonotoneOn G (Icc 1 r) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 r) (fun t _ => (dG t).continuousAt.continuousWithinAt)
        (fun t _ => (dG t).differentiableAt.differentiableWithinAt) fun t ht => ?_
      rw [interior_Icc] at ht
      have t0 : 0 < t := by linarith [ht.1]
      rw [(dG t).deriv, zero_add]
      have d := h.diss (t • v)
      rw [norm_smul, nv, mul_one, Real.norm_of_nonneg t0.le, real_inner_smul_left] at d
      have e : -⟪scr L (t • v), v⟫ = ⟪v, gradient L (t • v)⟫ := by simp only [scr]; rw [inner_neg_left, neg_neg, real_inner_comm]
      rw [e]
      have d2 : t * (m * t - b) ≤ t * ⟪v, gradient L (t • v)⟫ := by nlinarith [ht.1]
      have := le_of_mul_le_mul_left d2 t0
      linarith
    have g1 := mono (left_mem_Icc.mpr hx.le) (right_mem_Icc.mpr hx.le) hx.le
    simp only [G, zero_add, one_smul] at g1
    rw [← xv] at g1
    have h1 := (abs_le.mp (hA v (by simp [nv]))).1
    have h2 : b * r ≤ m / 4 * r ^ 2 + b ^ 2 / m := by
      have : 0 ≤ (m / 2 * r - b) ^ 2 / m := by positivity
      have e : (m / 2 * r - b) ^ 2 / m = m / 4 * r ^ 2 - b * r + b ^ 2 / m := by field_simp; ring
      linarith
    nlinarith

theorem expint_aux {c : ℝ} (c0 : 0 < c) (C : ℝ) : Integrable (fun x : E => exp (C * ‖x‖ - c * ‖x‖ ^ 2)) := by
  have g : Integrable fun x : E => exp (-(c / 2) * ‖x‖ ^ 2) := by
    have := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) (b := (c / 2 : ℝ)) (by simpa using c0) 0 0
    refine (this.norm).congr (.of_forall fun x => ?_)
    simp only [zero_mul, add_zero, Complex.norm_exp]
    congr 1
    have : (-((c / 2 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) = ((-(c / 2) * ‖x‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
  refine (g.const_mul (exp (C ^ 2 / (2 * c)))).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le, ← exp_add]
  refine exp_le_exp.mpr ?_
  have : 0 ≤ (c * ‖x‖ - C) ^ 2 / (2 * c) := by positivity
  have e : (c * ‖x‖ - C) ^ 2 / (2 * c) = c / 2 * ‖x‖ ^ 2 - C * ‖x‖ + C ^ 2 / (2 * c) := by field_simp; ring
  linarith

/-- Every exponential of the norm is integrable. -/
theorem Tame.expint (h : Tame L m b M Γ γ) (C : ℝ) : Integrable (fun x => exp (C * ‖x‖)) (pos L) := by
  obtain ⟨A, hA⟩ := h.lower
  have mL : Measurable L := h.smooth.continuous.measurable
  have md : Measurable fun x => (exp (-L x)).toNNReal := by fun_prop
  have : pos L = (volume : Measure E).withDensity fun x => ((exp (-L x)).toNNReal : ℝ≥0∞) := rfl
  rw [this, integrable_withDensity_iff_integrable_smul md]
  refine ((expint_aux (E := E) (c := m / 4) (by have := h.m0; positivity) C).const_mul (exp A)).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [NNReal.smul_def, Real.coe_toNNReal _ (exp_pos _).le, smul_eq_mul, Real.norm_of_nonneg (by positivity), ← exp_add, ← exp_add]
  exact exp_le_exp.mpr (by linarith [hA x])

/-! ### The energy error of one step -/

omit [MeasurableSpace E] [BorelSpace E] in
/-- The trapezoidal rule for the normalizer of a kick. -/
theorem kick_trap (w : E) (u : Dir E) :
    |log (ZK w u) - 1 / 2 * (⟪(u : E), w⟫ + ⟪(KK w u : E), w⟫)| ≤ ‖w‖ ^ 3 := by
  let p : ℝ → ℝ := fun t => ⟪(KK (t • w) u : E), w⟫
  have dp : ∀ t, HasDerivAt p (‖w‖ ^ 2 - p t ^ 2) t := fun t => by
    have h := (hasDerivAt_KK w u t).inner ℝ (hasDerivAt_const t w)
    have e : ⟪(KK (t • w) u : E), (0 : E)⟫ + ⟪w - ⟪(KK (t • w) u : E), w⟫ • (KK (t • w) u : E), w⟫ = ‖w‖ ^ 2 - p t ^ 2 := by
      rw [inner_zero_right, zero_add, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    rw [← e]; exact h
  have w0 := norm_nonneg w
  have bp : ∀ t, |p t| ≤ ‖w‖ := fun t => by
    have := abs_real_inner_le_norm (KK (t • w) u : E) w
    rwa [norm_dir, one_mul] at this
  have sq : ∀ t, 0 ≤ ‖w‖ ^ 2 - p t ^ 2 ∧ ‖w‖ ^ 2 - p t ^ 2 ≤ ‖w‖ ^ 2 := fun t => by
    have := sq_le_sq' (abs_le.mp (bp t)).1 (abs_le.mp (bp t)).2
    exact ⟨by linarith, by linarith [sq_nonneg (p t)]⟩
  have p0 : p 0 = ⟪(u : E), w⟫ := by simp only [p]; rw [zero_smul, KK_zero]
  have p1 : p 1 = ⟪(KK w u : E), w⟫ := by simp only [p]; rw [one_smul]
  -- `p t - p 0 - t p' t = O(t²)`
  have r : ∀ t, |p t - (p 0 + t * (‖w‖ ^ 2 - p t ^ 2))| ≤ 2 * ‖w‖ ^ 3 * |t| ^ 2 := fun t => by
    have dq : ∀ v, HasDerivAt (fun v => p v - v * (‖w‖ ^ 2 - p v ^ 2)) (v * (2 * p v * (‖w‖ ^ 2 - p v ^ 2))) v := fun v => by
      have h1 := (hasDerivAt_const v (‖w‖ ^ 2)).fun_sub ((dp v).fun_pow 2)
      have h2 := (dp v).fun_sub ((hasDerivAt_id' v).fun_mul h1)
      refine h2.congr_deriv ?_
      push_cast; ring
    have g := ShadowTaylor.gain_abs (f := fun v => p v - v * (‖w‖ ^ 2 - p v ^ 2)) (p := fun _ => p 0) (p' := fun _ => 0) (t := t)
      (C := 2 * ‖w‖ ^ 3) 1 (by positivity) (fun v _ => dq v) (fun v => hasDerivAt_const v _) (by simp) fun v _ => by
        rw [sub_zero, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq v).1, abs_two, pow_one]
        have := mul_le_mul (bp v) (sq v).2 (sq v).1 w0
        calc |v| * (2 * |p v| * (‖w‖ ^ 2 - p v ^ 2)) = |v| * (2 * (|p v| * (‖w‖ ^ 2 - p v ^ 2))) := by ring
          _ ≤ |v| * (2 * (‖w‖ * ‖w‖ ^ 2)) := by gcongr
          _ = _ := by ring
    have e : p t - (p 0 + t * (‖w‖ ^ 2 - p t ^ 2)) = p t - t * (‖w‖ ^ 2 - p t ^ 2) - p 0 := by ring
    rw [e]; exact g
  have dE : ∀ t, HasDerivAt (fun t : ℝ => log (ZK (t • w) u) - t / 2 * (p 0 + p t))
      (1 / 2 * (p t - (p 0 + t * (‖w‖ ^ 2 - p t ^ 2)))) t := fun t => by
    have h1 := (hasDerivAt_log_ZK w u t).fun_sub (((hasDerivAt_id' t).div_const 2).fun_mul ((hasDerivAt_const t (p 0)).fun_add (dp t)))
    refine h1.congr_deriv ?_
    simp only [p]; ring
  have g := ShadowTaylor.gain_abs (f := fun t : ℝ => log (ZK (t • w) u) - t / 2 * (p 0 + p t)) (p := fun _ => 0) (p' := fun _ => 0) (t := 1)
    (C := ‖w‖ ^ 3) 2 (by positivity) (fun v _ => dE v) (fun v => hasDerivAt_const v _) (by
      simp only [zero_smul]; simp [ZK, Z]) fun v _ => by
        rw [sub_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith [r v]
  simp only [one_smul, abs_one, one_pow, mul_one, sub_zero, p0, p1] at g
  exact g

omit [MeasurableSpace E] [BorelSpace E] in
theorem sym_quad (A : E →L[ℝ] E) {M : ℝ} (hA : ‖A‖ ≤ M) {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    |⟪A v, v⟫ - ⟪A u, u⟫| ≤ 2 * M * ‖v - u‖ := by
  have e : ⟪A v, v⟫ - ⟪A u, u⟫ = ⟪A (v - u), v⟫ + ⟪A u, v - u⟫ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  rw [e]
  have a1 : |⟪A (v - u), v⟫| ≤ M * ‖v - u‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, mul_one]; exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have a2 : |⟪A u, v - u⟫| ≤ M * ‖v - u‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    have := (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    rw [hu, mul_one] at this
    exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  refine (abs_add_le _ _).trans ?_
  linarith

theorem Tame.taylor1 (h : Tame L m b M Γ γ) (y : E) {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : |t| ≤ 1) :
    |-⟪scr L (y + t • v), v⟫ - (-⟪scr L y, v⟫ + t * ⟪Hess L y v, v⟫)| ≤ Γ * exp (γ * ‖y‖) * |t| ^ 2 := by
  have G' : 0 ≤ Γ * exp (γ * ‖y‖) := mul_nonneg h.G0 (exp_pos _).le
  have d1 : ∀ r : ℝ, HasDerivAt (fun r : ℝ => -⟪scr L (y + r • v), v⟫) ⟪Hess L (y + r • v) v, v⟫ r := fun r => by
    have h1 := (h.hasD (y + r • v)).comp_hasDerivAt r (ShadowDensity.line y v r)
    have h2 := h1.inner ℝ (hasDerivAt_const r v)
    have e : (fun r : ℝ => -⟪scr L (y + r • v), v⟫) = fun r => ⟪(gradient L ∘ fun r : ℝ => y + r • v) r, v⟫ := by
      funext r; simp only [scr, Function.comp]; rw [inner_neg_left, neg_neg]
    rw [e]
    refine h2.congr_deriv ?_
    rw [inner_zero_right, zero_add]
  refine ShadowTaylor.gain_abs (f' := fun r => ⟪Hess L (y + r • v) v, v⟫) (p := fun r => -⟪scr L y, v⟫ + r * ⟪Hess L y v, v⟫)
    (p' := fun _ => ⟪Hess L y v, v⟫) 1 G' (fun q _ => d1 q) (fun q => ?_) (by simp) fun q hq => ?_
  · have := ((hasDerivAt_id' q).mul_const ⟪Hess L y v, v⟫).const_add (-⟪scr L y, v⟫)
    simpa using this
  · have e : ⟪Hess L (y + q • v) v, v⟫ - ⟪Hess L y v, v⟫ = ⟪(Hess L (y + q • v) - Hess L y) v, v⟫ := by
      rw [← inner_sub_left]; rfl
    rw [e, pow_one]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [hv, mul_one]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hv, mul_one]
    have n : ‖y + q • v - y‖ = |q| := by rw [add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs]
    have := h.third y (y + q • v) (by rw [n]; exact hq.trans ht)
    rwa [n] at this

/-- Taylor expansion of `L` to second order along a line. -/
theorem Tame.taylor (h : Tame L m b M Γ γ) (y : E) {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : |t| ≤ 1) :
    |L (y + t • v) - (L y - t * ⟪scr L y, v⟫ + t ^ 2 / 2 * ⟪Hess L y v, v⟫)| ≤ Γ * exp (γ * ‖y‖) * |t| ^ 3 := by
  have G' : 0 ≤ Γ * exp (γ * ‖y‖) := mul_nonneg h.G0 (exp_pos _).le
  have s1 : ∀ r : ℝ, |r| ≤ |t| → |-⟪scr L (y + r • v), v⟫ - (-⟪scr L y, v⟫ + r * ⟪Hess L y v, v⟫)| ≤ Γ * exp (γ * ‖y‖) * |r| ^ 2 :=
    fun r hr => h.taylor1 y hv (hr.trans ht)
  refine ShadowTaylor.gain_abs (f' := fun r => -⟪scr L (y + r • v), v⟫) (p := fun r => L y - r * ⟪scr L y, v⟫ + r ^ 2 / 2 * ⟪Hess L y v, v⟫)
    (p' := fun r => -⟪scr L y, v⟫ + r * ⟪Hess L y v, v⟫) 2 G' (fun q _ => h.line y v q) (fun q => ?_) (by simp) s1
  have := (((hasDerivAt_id' q).mul_const ⟪scr L y, v⟫).const_sub (L y)).add (((hasDerivAt_pow 2 q).div_const 2).mul_const ⟪Hess L y v, v⟫)
  refine this.congr_deriv ?_
  simp

/-- The one-step energy error is of third order in the step, with at most exponential growth in the start. -/
def StepBound (L : E → ℝ) (l : List Sub) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ h : ℝ, 0 ≤ h → h ≤ 1 → ∀ z : Phase E,
    |L (st (fld (scr L)) (l.map (scale h)) z).1 - L z.1 + cod E * lt (fld (scr L)) (l.map (scale h)) z| ≤ h ^ 3 * (A * exp (B * ‖z.1‖))

theorem Tame.size (h : Tame L m b M Γ γ) (x y : E) (hy : ‖y - x‖ ≤ 1) :
    ‖scr L y‖ ≤ (‖scr L 0‖ + 2 * M) * exp ‖x‖ ∧ exp (γ * ‖y‖) ≤ exp γ * exp (γ * ‖x‖) := by
  have n : ‖y‖ ≤ ‖x‖ + 1 := by have := norm_le_norm_add_norm_sub' y x; linarith
  have M0 := h.M0
  have g0 := h.g0
  have e1 := add_one_le_exp ‖x‖
  have x0 := norm_nonneg x
  have s0 := norm_nonneg (scr L 0)
  refine ⟨(h.growth y).trans ?_, ?_⟩
  · have a1 : M * ‖y‖ ≤ M * (‖x‖ + 1) := mul_le_mul_of_nonneg_left n M0.le
    have a2 := mul_le_mul_of_nonneg_left e1 (by positivity : 0 ≤ ‖scr L 0‖ + 2 * M)
    nlinarith [mul_nonneg s0 x0, mul_nonneg M0.le x0]
  · rw [← exp_add]
    refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left n g0
    linarith

theorem Tame.step_DKD (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) : StepBound L (DKD 1) := by
  have cn := cod_ne hD
  have c0 : (0 : ℝ) < cod E := by positivity
  have M0 := h.M0
  have G0 := h.G0
  have g0 := h.g0
  have s0 := norm_nonneg (scr L 0)
  obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = ‖scr L 0‖ + 2 * M := ⟨_, rfl⟩
  have A0 : 0 ≤ A₁ := by rw [hA₁]; positivity
  obtain ⟨c, hc⟩ : ∃ c, c = (cod E : ℝ)⁻¹ := ⟨_, rfl⟩
  have cp : 0 < c := by rw [hc]; positivity
  refine ⟨cod E * (c * A₁) ^ 3 + M * (c * A₁) + Γ * exp γ, 3 + γ, by positivity, by positivity, fun t t0 t1 z => ?_⟩
  obtain ⟨x, u⟩ := z
  rw [← DKD_scale]
  obtain ⟨y, hy⟩ : ∃ y : E, y = x + (t / 2) • (u : E) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : E, w = t • fld (scr L) y := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Dir E, v = KK w u := ⟨_, rfl⟩
  have e1 : (st (fld (scr L)) (DKD t) (x, u)).1 = y + (t / 2) • (v : E) := by
    simp only [st, DKD, List.map, run, act]; rw [← hy, ← hw, ← hv]
  have e2 : lt (fld (scr L)) (DKD t) (x, u) = log (ZK w u) := by
    simp only [lt, DKD, List.map, tot, act, lz]; rw [← hy, ← hw]; ring
  rw [e1, e2]
  change |L (y + (t / 2) • (v : E)) - L x + cod E * log (ZK w u)| ≤ t ^ 3 * (_ * exp ((3 + γ) * ‖x‖))
  have th : |t / 2| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
  have dy : ‖y - x‖ ≤ 1 := by
    rw [hy, add_sub_cancel_left, norm_smul, norm_dir, mul_one, Real.norm_eq_abs]; exact th
  obtain ⟨b1, b2⟩ := h.size x y dy
  rw [← hA₁] at b1
  have nw : ‖w‖ ≤ t * (c * A₁ * exp ‖x‖) := by
    rw [hw, fld, norm_smul, norm_smul, Real.norm_of_nonneg t0, ← hc, Real.norm_of_nonneg cp.le]
    refine mul_le_mul_of_nonneg_left ?_ t0
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left b1 cp.le
  have w0 := norm_nonneg w
  -- the three expansions
  have k := kick_trap w u
  have T1 := h.taylor y (norm_dir v) th
  have T2 := h.taylor y (v := -(u : E)) (by rw [norm_neg, norm_dir]) th
  have ex : y + (t / 2) • -(u : E) = x := by rw [hy]; module
  rw [ex] at T2
  have q := sym_quad (Hess L y) (h.hess y) (norm_dir u) (norm_dir v)
  have dv : ‖(v : E) - u‖ ≤ ‖w‖ := by rw [hv]; exact (kick_est w u).1
  have iw : ∀ v : E, ⟪v, w⟫ = t * c * ⟪scr L y, v⟫ := fun v => by
    rw [hw, fld, inner_smul_right, inner_smul_right, ← hc, real_inner_comm]; ring
  rw [iw, ← hv, iw] at k
  rw [map_neg, inner_neg_right, inner_neg_neg] at T2
  have cc : (cod E : ℝ) * c = 1 := by rw [hc]; exact mul_inv_cancel₀ cn
  have key : L (y + (t / 2) • (v : E)) - L x + cod E * log (ZK w u) =
      (L (y + (t / 2) • (v : E)) - (L y - t / 2 * ⟪scr L y, (v : E)⟫ + (t / 2) ^ 2 / 2 * ⟪Hess L y v, (v : E)⟫)) -
      (L x - (L y - t / 2 * -⟪scr L y, (u : E)⟫ + (t / 2) ^ 2 / 2 * ⟪Hess L y u, (u : E)⟫)) +
      cod E * (log (ZK w u) - 1 / 2 * (t * c * ⟪scr L y, (u : E)⟫ + t * c * ⟪scr L y, (v : E)⟫)) +
      (t / 2) ^ 2 / 2 * (⟪Hess L y v, (v : E)⟫ - ⟪Hess L y u, (u : E)⟫) := by
    linear_combination (1 / 2 * t * (⟪scr L y, (u : E)⟫ + ⟪scr L y, (v : E)⟫)) * cc
  rw [key]
  have G' : 0 ≤ Γ * exp (γ * ‖y‖) := by positivity
  have a3 : |t / 2| ^ 3 ≤ t ^ 3 / 8 := by rw [abs_of_nonneg (by linarith)]; exact le_of_eq (by ring)
  have k' : |(cod E : ℝ) * (log (ZK w u) - 1 / 2 * (t * c * ⟪scr L y, (u : E)⟫ + t * c * ⟪scr L y, (v : E)⟫))| ≤ cod E * ‖w‖ ^ 3 := by
    rw [abs_mul, abs_of_pos c0]; exact mul_le_mul_of_nonneg_left k c0.le
  have q' : |(t / 2) ^ 2 / 2 * (⟪Hess L y v, (v : E)⟫ - ⟪Hess L y u, (u : E)⟫)| ≤ t ^ 2 / 4 * (M * ‖w‖) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (t / 2) ^ 2 / 2)]
    have : |⟪Hess L y v, (v : E)⟫ - ⟪Hess L y u, (u : E)⟫| ≤ 2 * M * ‖w‖ := q.trans (mul_le_mul_of_nonneg_left dv (by positivity))
    calc _ ≤ (t / 2) ^ 2 / 2 * (2 * M * ‖w‖) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have s1 : |L (y + (t / 2) • (v : E)) - (L y - t / 2 * ⟪scr L y, (v : E)⟫ + (t / 2) ^ 2 / 2 * ⟪Hess L y v, (v : E)⟫)| ≤
      Γ * exp (γ * ‖y‖) * (t ^ 3 / 8) := T1.trans (mul_le_mul_of_nonneg_left a3 G')
  have s2 : |L x - (L y - t / 2 * -⟪scr L y, (u : E)⟫ + (t / 2) ^ 2 / 2 * ⟪Hess L y u, (u : E)⟫)| ≤
      Γ * exp (γ * ‖y‖) * (t ^ 3 / 8) := T2.trans (mul_le_mul_of_nonneg_left a3 G')
  -- sizes
  obtain ⟨e, he⟩ : ∃ e, e = exp ‖x‖ := ⟨_, rfl⟩
  have e1' : 1 ≤ e := by rw [he]; exact one_le_exp (norm_nonneg x)
  have eg1 : 1 ≤ exp (γ * ‖x‖) := one_le_exp (by positivity)
  have ee : exp ((3 + γ) * ‖x‖) = e ^ 3 * exp (γ * ‖x‖) := by
    rw [he, ← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  rw [← he] at nw
  have t3 : 0 ≤ t ^ 3 := by positivity
  have z1 : cod E * ‖w‖ ^ 3 ≤ t ^ 3 * (cod E * (c * A₁) ^ 3 * (e ^ 3 * exp (γ * ‖x‖))) := by
    have : ‖w‖ ^ 3 ≤ (t * (c * A₁ * e)) ^ 3 := pow_le_pow_left₀ w0 nw 3
    calc cod E * ‖w‖ ^ 3 ≤ cod E * (t * (c * A₁ * e)) ^ 3 := mul_le_mul_of_nonneg_left this c0.le
      _ = t ^ 3 * (cod E * (c * A₁) ^ 3 * (e ^ 3 * 1)) := by ring
      _ ≤ _ := by gcongr
  have z2 : t ^ 2 / 4 * (M * ‖w‖) ≤ t ^ 3 * (M * (c * A₁) * (e ^ 3 * exp (γ * ‖x‖))) := by
    have e3 : e ≤ e ^ 3 := le_self_pow₀ e1' (by norm_num)
    calc t ^ 2 / 4 * (M * ‖w‖) ≤ t ^ 2 / 4 * (M * (t * (c * A₁ * e))) := by gcongr
      _ = t ^ 3 * (M * (c * A₁) * (e * 1)) / 4 := by ring
      _ ≤ t ^ 3 * (M * (c * A₁) * (e * 1)) := by
          have : 0 ≤ t ^ 3 * (M * (c * A₁) * (e * 1)) := by positivity
          linarith
      _ ≤ _ := by gcongr
  have z3 : Γ * exp (γ * ‖y‖) * (t ^ 3 / 8) ≤ t ^ 3 * (Γ * exp γ * (e ^ 3 * exp (γ * ‖x‖))) / 8 := by
    have e3 : (1 : ℝ) ≤ e ^ 3 := one_le_pow₀ e1'
    calc Γ * exp (γ * ‖y‖) * (t ^ 3 / 8) ≤ Γ * (exp γ * exp (γ * ‖x‖)) * (t ^ 3 / 8) := by gcongr
      _ = t ^ 3 * (Γ * exp γ * (1 * exp (γ * ‖x‖))) / 8 := by ring
      _ ≤ _ := by gcongr
  rw [ee]
  have pz : 0 ≤ t ^ 3 * (Γ * exp γ * (e ^ 3 * exp (γ * ‖x‖))) := by positivity
  have f1 := abs_add_le ((L (y + (t / 2) • (v : E)) - (L y - t / 2 * ⟪scr L y, (v : E)⟫ + (t / 2) ^ 2 / 2 * ⟪Hess L y v, (v : E)⟫)) -
      (L x - (L y - t / 2 * -⟪scr L y, (u : E)⟫ + (t / 2) ^ 2 / 2 * ⟪Hess L y u, (u : E)⟫)) +
      cod E * (log (ZK w u) - 1 / 2 * (t * c * ⟪scr L y, (u : E)⟫ + t * c * ⟪scr L y, (v : E)⟫)))
      ((t / 2) ^ 2 / 2 * (⟪Hess L y v, (v : E)⟫ - ⟪Hess L y u, (u : E)⟫))
  have f2 := abs_add_le ((L (y + (t / 2) • (v : E)) - (L y - t / 2 * ⟪scr L y, (v : E)⟫ + (t / 2) ^ 2 / 2 * ⟪Hess L y v, (v : E)⟫)) -
      (L x - (L y - t / 2 * -⟪scr L y, (u : E)⟫ + (t / 2) ^ 2 / 2 * ⟪Hess L y u, (u : E)⟫)))
      (cod E * (log (ZK w u) - 1 / 2 * (t * c * ⟪scr L y, (u : E)⟫ + t * c * ⟪scr L y, (v : E)⟫)))
  have f3 := abs_sub (L (y + (t / 2) • (v : E)) - (L y - t / 2 * ⟪scr L y, (v : E)⟫ + (t / 2) ^ 2 / 2 * ⟪Hess L y v, (v : E)⟫))
      (L x - (L y - t / 2 * -⟪scr L y, (u : E)⟫ + (t / 2) ^ 2 / 2 * ⟪Hess L y u, (u : E)⟫))
  have fin : t ^ 3 * ((cod E * (c * A₁) ^ 3 + M * (c * A₁) + Γ * exp γ) * (e ^ 3 * exp (γ * ‖x‖))) =
      t ^ 3 * (cod E * (c * A₁) ^ 3 * (e ^ 3 * exp (γ * ‖x‖))) + t ^ 3 * (M * (c * A₁) * (e ^ 3 * exp (γ * ‖x‖))) +
        t ^ 3 * (Γ * exp γ * (e ^ 3 * exp (γ * ‖x‖))) := by ring
  rw [fin]
  linarith

/-! ### The energy error of a trajectory -/

/-- The energy error of `K` steps of the scheme `l` with step size `S/K`. -/
noncomputable def werr (L : E → ℝ) (l : List Sub) (S : ℝ) (K : ℕ) (z : Phase E) : ℝ :=
  energy L (fun _ : Unit => fld (scr L)) (moves (l.map (scale (S / K))) fun _ : Fin K => ()) z

/-- The end of `K` steps of the scheme `l` with step size `S/K`. -/
noncomputable def wend (L : E → ℝ) (l : List Sub) (S : ℝ) (K : ℕ) (z : Phase E) : Phase E :=
  (st (fld (scr L)) (l.map (scale (S / K))))^[K] z

/-- The path length of the kicks. -/
def karc : List Sub → ℝ
  | [] => 0
  | .drift _ :: l => karc l
  | .kick a :: l => |a| + karc l

theorem karc_nonneg (l : List Sub) : 0 ≤ karc l := by
  induction l with
  | nil => exact le_rfl
  | cons m l ih => cases m <;> simp only [karc] <;> [exact ih; positivity]

omit [MeasurableSpace E] [BorelSpace E] in
theorem lt_crude {F : E → E} {B h : ℝ} (B0 : 0 ≤ B) (h0 : 0 ≤ h) (l : List Sub) : ∀ z : Phase E, (∀ y, ‖y - z.1‖ ≤ h * darc l → ‖F y‖ ≤ B) →
    |lt F (l.map (scale h)) z| ≤ h * karc l * B := by
  induction l with
  | nil => intro z _; simp [lt, tot, karc]
  | cons m l ih =>
    intro z hz
    cases m with
    | drift a =>
      have e : lt F ((Sub.drift a :: l).map (scale h)) z = lt F (l.map (scale h)) (z.1 + (h * a) • (z.2 : E), z.2) := by
        simp [lt, tot, scale, lz, act]
      rw [e]
      refine (ih _ fun y hy => hz y ?_).trans (le_of_eq rfl)
      have : y - z.1 = (y - (z.1 + (h * a) • (z.2 : E))) + (h * a) • (z.2 : E) := by module
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_dir, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      simp only [darc]; linarith
    | kick a =>
      have e : lt F ((Sub.kick a :: l).map (scale h)) z = log (ZK ((h * a) • F z.1) z.2) + lt F (l.map (scale h)) (z.1, KK ((h * a) • F z.1) z.2) := by
        simp [lt, tot, scale, lz, act]
      rw [e]
      have h1 := abs_log_ZK ((h * a) • F z.1) z.2
      have h2 := hz z.1 (by rw [sub_self, norm_zero]; exact mul_nonneg h0 (darc_nonneg _))
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0] at h1
      have h3 := ih (z.1, KK ((h * a) • F z.1) z.2) fun y hy => hz y (by simpa only [darc] using hy)
      refine (abs_add_le _ _).trans ?_
      have h4 := mul_le_mul_of_nonneg_left h2 (mul_nonneg h0 (abs_nonneg a))
      simp only [karc]
      nlinarith

theorem Tame.move (h : Tame L m b M Γ γ) (l : List Sub) {S : ℝ} (S0 : 0 ≤ S) {K : ℕ} (hK : 0 < K) (z : Phase E) {k : ℕ} (hk : k ≤ K) :
    ‖((st (fld (scr L)) (l.map (scale (S / K))))^[k] z).1‖ ≤ ‖z.1‖ + S * darc l := by
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine (iter_disp l (by positivity) z k).trans ?_
  have : (k : ℝ) * (S / K * darc l) ≤ K * (S / K * darc l) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (mul_nonneg (by positivity) (darc_nonneg l))
  have e : (K : ℝ) * (S / K * darc l) = S * darc l := by field_simp
  linarith

/-- The energy error of a trajectory is `O(h²)` with at most exponential growth in the start. -/
theorem Tame.dom (h : Tame L m b M Γ γ) {l : List Sub} (hl : StepBound L l) {S : ℝ} (S0 : 0 < S) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ K : ℕ, 0 < K → S ≤ K → ∀ z : Phase E, |werr L l S K z| ≤ (S / K) ^ 2 * (A * exp (B * ‖z.1‖)) := by
  obtain ⟨A, B, A0, B0, hb⟩ := hl
  refine ⟨S * (A * exp (B * (S * darc l))), B, by positivity, B0, fun K hK hS z => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have t0 : 0 ≤ S / K := by positivity
  have t1 : S / K ≤ 1 := by rw [div_le_one K0]; exact hS
  rw [werr, energy_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have bd : ∀ k ∈ Finset.range K, |L (st (fld (scr L)) (l.map (scale (S / K))) ((st (fld (scr L)) (l.map (scale (S / K))))^[k] z)).1 -
      L ((st (fld (scr L)) (l.map (scale (S / K))))^[k] z).1 + cod E * lt (fld (scr L)) (l.map (scale (S / K)))
        ((st (fld (scr L)) (l.map (scale (S / K))))^[k] z)| ≤ (S / K) ^ 3 * (A * exp (B * (S * darc l)) * exp (B * ‖z.1‖)) := fun k hk => by
    refine (hb _ t0 t1 _).trans ?_
    have := h.move l S0.le hK z (Finset.mem_range.mp hk).le
    rw [mul_assoc A, ← exp_add]
    have e : B * ‖((st (fld (scr L)) (l.map (scale (S / K))))^[k] z).1‖ ≤ B * (S * darc l) + B * ‖z.1‖ := by
      have := mul_le_mul_of_nonneg_left this B0; linarith
    gcongr
  refine (Finset.sum_le_sum bd).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine le_of_eq ?_
  field_simp

/-- The energy error of a trajectory grows at most linearly in the start, uniformly in the step size. -/
theorem Tame.crude (h : Tame L m b M Γ γ) (hD : 2 ≤ Module.finrank ℝ E) (l : List Sub) {S : ℝ} (S0 : 0 < S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 0 < K → ∀ z : Phase E, |werr L l S K z| ≤ C * (1 + ‖z.1‖) := by
  have M0 := h.M0
  have s0 := norm_nonneg (scr L 0)
  have d0 := darc_nonneg l
  have k0 := karc_nonneg l
  have cn := cod_ne hD
  have c0 : (0 : ℝ) < cod E := by positivity
  obtain ⟨A, hA⟩ : ∃ A, A = ‖scr L 0‖ + M * (2 * (S * darc l) + 1) := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; positivity
  refine ⟨S * (darc l + karc l) * A, by positivity, fun K hK z => ?_⟩
  have K0 : (0 : ℝ) < K := by exact_mod_cast hK
  have t0 : 0 ≤ S / K := by positivity
  have z0 := norm_nonneg z.1
  have K1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  -- a bound for the score on the whole trajectory
  have bs : ∀ y : E, ‖y‖ ≤ ‖z.1‖ + 2 * (S * darc l) → ‖scr L y‖ ≤ A * (1 + ‖z.1‖) := fun y hy => by
    refine (h.growth y).trans ?_
    have := mul_le_mul_of_nonneg_left hy M0.le
    rw [hA]
    have p1 : 0 ≤ ‖scr L 0‖ * ‖z.1‖ := by positivity
    have p2 : 0 ≤ M * (2 * (S * darc l)) * ‖z.1‖ := by positivity
    nlinarith
  obtain ⟨a1, a2⟩ := run_moves (F := fld (scr L)) (l.map (scale (S / K))) K z
  rw [werr, energy, a1, a2]
  have e1 : |L ((st (fld (scr L)) (l.map (scale (S / K))))^[K] z).1 - L z.1| ≤ A * (1 + ‖z.1‖) * (S * darc l) := by
    have disp : ‖((st (fld (scr L)) (l.map (scale (S / K))))^[K] z).1 - z.1‖ ≤ S * darc l := by
      have : ∀ k : ℕ, ‖((st (fld (scr L)) (l.map (scale (S / K))))^[k] z).1 - z.1‖ ≤ k * (S / K * darc l) := fun k => by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          have s := st_disp (F := fld (scr L)) l t0 ((st (fld (scr L)) (l.map (scale (S / K))))^[k] z)
          have := norm_add_le ((st (fld (scr L)) (l.map (scale (S / K))) ((st (fld (scr L)) (l.map (scale (S / K))))^[k] z)).1 -
            ((st (fld (scr L)) (l.map (scale (S / K))))^[k] z).1) (((st (fld (scr L)) (l.map (scale (S / K))))^[k] z).1 - z.1)
          rw [sub_add_sub_cancel] at this
          push_cast; linarith
      refine (this K).trans (le_of_eq ?_)
      field_simp
    have hc := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (f := L) (f' := fun x => InnerProductSpace.toDual ℝ E (-(scr L x)))
      (s := Metric.closedBall z.1 (S * darc l)) (C := A * (1 + ‖z.1‖)) (fun y _ => (h.score.grad y).hasFDerivAt.hasFDerivWithinAt)
      (fun y hy => by
        rw [LinearIsometryEquiv.norm_map, norm_neg]
        refine bs y ?_
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        have := norm_le_norm_add_norm_sub' y z.1
        have := mul_nonneg S0.le d0
        linarith)
      (convex_closedBall _ _) (Metric.mem_closedBall_self (by positivity)) (by rw [Metric.mem_closedBall, dist_eq_norm]; exact disp)
    exact hc.trans (mul_le_mul_of_nonneg_left disp (by positivity))
  have e2 : |∑ k ∈ Finset.range K, lt (fld (scr L)) (l.map (scale (S / K))) ((st (fld (scr L)) (l.map (scale (S / K))))^[k] z)| ≤
      S * karc l * ((cod E : ℝ)⁻¹ * (A * (1 + ‖z.1‖))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ k ∈ Finset.range K, |lt (fld (scr L)) (l.map (scale (S / K))) ((st (fld (scr L)) (l.map (scale (S / K))))^[k] z)| ≤
        S / K * karc l * ((cod E : ℝ)⁻¹ * (A * (1 + ‖z.1‖))) := fun k hk => by
      refine lt_crude (by positivity) t0 l _ fun y hy => ?_
      rw [fld, norm_smul, norm_inv, Real.norm_of_nonneg c0.le]
      refine mul_le_mul_of_nonneg_left (bs y ?_) (by positivity)
      have m1 := h.move l S0.le hK z (Finset.mem_range.mp hk).le
      have m2 := norm_le_norm_add_norm_sub' y ((st (fld (scr L)) (l.map (scale (S / K))))^[k] z).1
      have m3 : S / K * darc l ≤ S * darc l := mul_le_mul_of_nonneg_right (div_le_self S0.le K1) d0
      linarith
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine le_of_eq ?_
    field_simp
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos c0]
  have e3 := mul_le_mul_of_nonneg_left e2 c0.le
  have e4 : (cod E : ℝ) * (S * karc l * ((cod E : ℝ)⁻¹ * (A * (1 + ‖z.1‖)))) = S * karc l * (A * (1 + ‖z.1‖)) := by field_simp
  rw [e4] at e3
  refine (add_le_add e1 e3).trans (le_of_eq (by ring))

end RTS.BiasTame
