import RTS.LargeData.NearMode.Cutoff
import RTS.Directional.NoiseLimit.RandomDampingCovariance

/-!
# Changed scores: the construction and its first derivatives

This file belongs to the second online appendix of the paper on the thermostat, to the part after the
proposition on targets that are close to a normal target (`prop:f-near`).

Its conditions on the negative log density `U` and on the scores `s` are the structure `CloseOn`, here for the points of a set.
If they hold in the ball of radius `2 * R` around the mode, the changed function is
`cut * U + (1 - cut) * (y - m) · H (y - m) / 2`, and the changed scores are minus its gradient. This file shows that

* a continuous `s` with the second-order condition is minus the gradient of `U` (`CloseOn.hasFDerivAt`),
* `U` differs from the quadratic function by at most `ϑ / 2 * ‖H (y - m)‖ * ‖y - m‖` (`CloseOn.err_le`),
* the changed scores satisfy the condition on the scores with a factor of at most `11 / 6` (`newScore_dist`) and are continuous,
* the changed function and its derivative along the ray satisfy the bounds that the stationary law needs (`newLoss_bounds`, `new_radial`).

The second-order condition is in `ChangedCurvature.lean`.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace RTS.NearMode

variable {E : Type*} [NormedAddCommGroup E] {m : E} {R : ℝ}

/-- The square of the distance to the mode in units of `R`. -/
noncomputable def rel (m : E) (R : ℝ) (y : E) : ℝ := ‖y - m‖ ^ 2 / R ^ 2

theorem rel_nonneg (y : E) : 0 ≤ rel m R y := by unfold rel; positivity

theorem rel_lt_four (R0 : 0 < R) (y : E) : rel m R y < 4 ↔ y ∈ ball m (2 * R) := by
  rw [mem_ball_iff_norm, rel, div_lt_iff₀ (by positivity), show 4 * R ^ 2 = (2 * R) ^ 2 by ring,
    pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero]

theorem rel_le_four (R0 : 0 < R) (y : E) : rel m R y ≤ 4 ↔ ‖y - m‖ ≤ 2 * R := by
  rw [rel, div_le_iff₀ (by positivity), show 4 * R ^ 2 = (2 * R) ^ 2 by ring,
    pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero]

@[fun_prop] theorem continuous_rel : Continuous (rel m R) := by unfold rel; fun_prop

variable [InnerProductSpace ℝ E] {U : E → ℝ} {s : E → E} {H : E →L[ℝ] E} {M ϑ ρ : ℝ} {B : Set E}

/-- **The conditions on the target at the points of a set `B`.** The function `U` lies between zero and `(y - m) · H (y - m)`,
the scores differ from the ones of the normal target by at most the fraction `ϑ`, and `U` lies below a parabola with the
second derivative `M` at every point. -/
structure CloseOn (B : Set E) (U : E → ℝ) (s : E → E) (H : E →L[ℝ] E) (m : E) (M ϑ : ℝ) : Prop where
  low : ∀ y ∈ B, 0 ≤ U y
  high : ∀ y ∈ B, U y ≤ ⟪H (y - m), y - m⟫
  score : ∀ y ∈ B, ‖s y + H (y - m)‖ ≤ ϑ * ‖H (y - m)‖
  curv : ∀ y ∈ B, ∀ w, y + w ∈ B → U (y + w) ≤ U y - ⟪s y, w⟫ + M / 2 * ‖w‖ ^ 2

theorem CloseOn.mono {B' : Set E} (h : B' ⊆ B) (C : CloseOn B U s H m M ϑ) : CloseOn B' U s H m M ϑ :=
  ⟨fun y hy => C.low y (h hy), fun y hy => C.high y (h hy), fun y hy => C.score y (h hy),
    fun y hy w hw => C.curv y (h hy) w (h hw)⟩

/-- **Continuous scores with the second-order condition are minus the gradient.** No derivative of `U` is assumed. -/
theorem CloseOn.hasFDerivAt (oB : IsOpen B) (cs : ContinuousOn s B) (C : CloseOn B U s H m M ϑ) {y : E} (hy : y ∈ B) :
    HasFDerivAt U (-(innerSL ℝ (s y))) y := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c c0
  have h0 : Tendsto (fun w : E => y + w) (𝓝 0) (𝓝 y) := by
    have : Continuous (fun w : E => y + w) := by fun_prop
    simpa using this.tendsto 0
  have hs : Tendsto (fun w : E => ‖s (y + w) - s y‖ + |M| / 2 * ‖w‖) (𝓝 0) (𝓝 0) := by
    have a1 : Tendsto (fun w : E => s (y + w)) (𝓝 0) (𝓝 (s y)) := (cs.continuousAt (oB.mem_nhds hy)).tendsto.comp h0
    simpa using ((a1.sub_const (s y)).norm).add ((tendsto_norm_zero (E := E)).const_mul (|M| / 2))
  filter_upwards [h0.eventually (oB.mem_nhds hy), (tendsto_order.1 hs).2 c c0] with w w1 w2
  have u1 := C.curv y hy w w1
  have u2 := C.curv (y + w) w1 (-w) (by simpa using hy)
  rw [show y + w + -w = y by abel, inner_neg_right, norm_neg] at u2
  have e1 : ⟪s (y + w), w⟫ = ⟪s (y + w) - s y, w⟫ + ⟪s y, w⟫ := by rw [inner_sub_left]; ring
  have e2 := abs_le.1 (abs_real_inner_le_norm (s (y + w) - s y) w)
  have n0 := norm_nonneg w
  have e3 : M / 2 * ‖w‖ ^ 2 ≤ |M| / 2 * ‖w‖ * ‖w‖ := by nlinarith [le_abs_self M, sq_nonneg ‖w‖]
  have e4 : (‖s (y + w) - s y‖ + |M| / 2 * ‖w‖) * ‖w‖ ≤ c * ‖w‖ := mul_le_mul_of_nonneg_right w2.le n0
  have e5 : (-(innerSL ℝ (s y))) w = -⟪s y, w⟫ := rfl
  have e6 : 0 ≤ ‖s (y + w) - s y‖ * ‖w‖ := by positivity
  rw [e5, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [e2.1, e2.2]

/-- The negative log density of the normal law with the mean `m` and the precision matrix `H`, up to a constant. -/
noncomputable def quad (H : E →L[ℝ] E) (m y : E) : ℝ := 1 / 2 * ⟪H (y - m), y - m⟫

/-- **The changed function.** -/
noncomputable def newLoss (U : E → ℝ) (H : E →L[ℝ] E) (m : E) (R : ℝ) (y : E) : ℝ :=
  cut (rel m R y) * U y + (1 - cut (rel m R y)) * quad H m y

/-- **The changed scores.** They are minus the gradient of the changed function. -/
noncomputable def newScore (U : E → ℝ) (s : E → E) (H : E →L[ℝ] E) (m : E) (R : ℝ) (y : E) : E :=
  cut (rel m R y) • s y - (1 - cut (rel m R y)) • H (y - m) +
    (2 / R ^ 2 * drop (rel m R y) * (U y - quad H m y)) • (y - m)

@[fun_prop] theorem continuous_quad : Continuous (quad H m) := by
  have := H.continuous
  unfold quad; fun_prop

theorem hasDerivAt_line (y w : E) (t : ℝ) : HasDerivAt (fun t : ℝ => y + t • w) w t :=
  (((hasDerivAt_id' t).smul_const w).const_add y).congr_deriv (one_smul ℝ w)

theorem quad_line (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (y w : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => quad H m (y + t • w)) ⟪H (y + t • w - m), w⟫ t := by
  have l := (hasDerivAt_line y w t).sub_const m
  have l2 : HasDerivAt (fun t : ℝ => H (y + t • w - m)) (H w) t := H.hasFDerivAt.comp_hasDerivAt t l
  refine ((l2.inner ℝ l).const_mul (1 / 2)).congr_deriv ?_
  rw [sH w, real_inner_comm (H (y + t • w - m)) w]; ring

theorem rel_line (y w : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => rel m R (y + t • w)) (2 * ⟪y + t • w - m, w⟫ / R ^ 2) t :=
  (((hasDerivAt_line y w t).sub_const m).norm_sq).div_const (R ^ 2)

theorem rel_line₂ (y w : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * ⟪y + t • w - m, w⟫ / R ^ 2) (2 * ‖w‖ ^ 2 / R ^ 2) t := by
  refine (((((hasDerivAt_line y w t).sub_const m).inner ℝ (hasDerivAt_const t w)).const_mul 2).div_const (R ^ 2)).congr_deriv ?_
  rw [inner_zero_right, zero_add, real_inner_self_eq_norm_sq]

/-- The derivative of the difference to the quadratic function along a line. -/
theorem CloseOn.line (oB : IsOpen B) (cs : ContinuousOn s B) (C : CloseOn B U s H m M ϑ) (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫)
    {y w : E} {t : ℝ} (hy : y + t • w ∈ B) :
    HasDerivAt (fun t : ℝ => U (y + t • w) - quad H m (y + t • w)) (-⟪s (y + t • w) + H (y + t • w - m), w⟫) t := by
  have h0 := (C.hasFDerivAt oB cs hy).comp_hasDerivAt t (hasDerivAt_line y w t)
  have h1 : HasDerivAt (fun t : ℝ => U (y + t • w)) (-⟪s (y + t • w), w⟫) t := h0
  exact (h1.fun_sub (quad_line sH y w t)).congr_deriv (by rw [inner_add_left]; ring)

/-- **Distance to the quadratic function.** The bound of the scores is integrated along the segment from the mode. -/
theorem CloseOn.err_le (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (cs : ContinuousOn s (ball m ρ)) (C : CloseOn (ball m ρ) U s H m M ϑ)
    {y : E} (hy : y ∈ ball m ρ) : |U y - quad H m y| ≤ ϑ / 2 * (‖H (y - m)‖ * ‖y - m‖) := by
  have mm : m ∈ ball m ρ := mem_ball_self (pos_of_mem_ball hy)
  have U0 : U m = 0 := le_antisymm (by simpa using C.high m mm) (C.low m mm)
  have inb : ∀ t ∈ Icc (0 : ℝ) 1, m + t • (y - m) ∈ ball m ρ := by
    intro t ht
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_iff_norm.1 hy)
  have d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => U (m + t • (y - m)) - quad H m (m + t • (y - m)))
      (-⟪s (m + t • (y - m)) + H (m + t • (y - m) - m), y - m⟫) t := fun t ht => C.line isOpen_ball cs sH (inb t ht)
  have dB : ∀ t : ℝ, HasDerivAt (fun t => ϑ / 2 * (‖H (y - m)‖ * ‖y - m‖) * (t * t)) (ϑ * (‖H (y - m)‖ * ‖y - m‖) * t) t :=
    fun t => (((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).const_mul _).congr_deriv (by ring)
  have bound : ∀ t ∈ Ico (0 : ℝ) 1, ‖-⟪s (m + t • (y - m)) + H (m + t • (y - m) - m), y - m⟫‖ ≤ ϑ * (‖H (y - m)‖ * ‖y - m‖) * t := by
    intro t ht
    have h1 := C.score _ (inb t (Ico_subset_Icc_self ht))
    have h2 : ‖H (m + t • (y - m) - m)‖ = t * ‖H (y - m)‖ := by
      rw [add_sub_cancel_left, _root_.map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [h2] at h1
    rw [norm_neg, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (le_of_eq (by ring)))
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := fun t : ℝ => U (m + t • (y - m)) - quad H m (m + t • (y - m)))
    (f' := fun t : ℝ => -⟪s (m + t • (y - m)) + H (m + t • (y - m) - m), y - m⟫)
    (fun t ht => (d t ht).continuousAt.continuousWithinAt) (fun t ht => (d t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (B := fun t => ϑ / 2 * (‖H (y - m)‖ * ‖y - m‖) * (t * t)) (B' := fun t => ϑ * (‖H (y - m)‖ * ‖y - m‖) * t)
    (by simp [U0, quad]) dB bound (right_mem_Icc.2 zero_le_one)
  beta_reduce at key
  rwa [one_smul, add_sub_cancel, Real.norm_eq_abs, one_mul, mul_one] at key

theorem newLoss_eq (y : E) : newLoss U H m R y = quad H m y + cut (rel m R y) * (U y - quad H m y) := by
  rw [newLoss]; ring

theorem newScore_add (y : E) : newScore U s H m R y + H (y - m) = cut (rel m R y) • (s y + H (y - m)) +
    (2 / R ^ 2 * drop (rel m R y) * (U y - quad H m y)) • (y - m) := by
  rw [newScore]; module

theorem newScore_inner (y w : E) : -⟪newScore U s H m R y, w⟫ = ⟪H (y - m), w⟫ +
    (cut (rel m R y) * -⟪s y + H (y - m), w⟫ - drop (rel m R y) * (2 * ⟪y - m, w⟫ / R ^ 2 * (U y - quad H m y))) := by
  rw [newScore, inner_add_left, inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    inner_add_left (s y)]
  ring

/-- In the smaller ball nothing is changed. -/
theorem new_eq (R0 : 0 < R) {y : E} (h : ‖y - m‖ ≤ R) : newLoss U H m R y = U y ∧ newScore U s H m R y = s y := by
  have h1 : rel m R y ≤ 1 := by
    rw [rel, div_le_one (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  constructor
  · rw [newLoss, (cut_in h1).1]; ring
  · rw [newScore, (cut_in h1).1, (cut_in h1).2]; simp

theorem newLoss_bounds (R0 : 0 < R) (H0 : ∀ x, 0 ≤ ⟪H x, x⟫) (C : CloseOn (ball m (2 * R)) U s H m M ϑ) (y : E) :
    0 ≤ newLoss U H m R y ∧ newLoss U H m R y ≤ ⟪H (y - m), y - m⟫ := by
  have h0 := H0 (y - m)
  rcases lt_or_ge (rel m R y) 4 with h | h
  · have hb := (rel_lt_four R0 y).1 h
    obtain ⟨c0, c1, -⟩ := cut_bounds (rel m R y)
    rw [newLoss, quad]
    constructor
    · exact add_nonneg (mul_nonneg c0 (C.low y hb)) (mul_nonneg (sub_nonneg.2 c1) (mul_nonneg (by norm_num) h0))
    · linarith [mul_le_mul_of_nonneg_left (C.high y hb) c0, mul_nonneg (sub_nonneg.2 c1) h0]
  · rw [newLoss, (cut_out h).1, quad]; constructor <;> linarith

/-- **The changed scores are close to the ones of the normal target.** The factor is at most `11 / 6` by `factor_grad`, and zero outside of the larger ball. -/
theorem newScore_dist (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (R0 : 0 < R) (cs : ContinuousOn s (ball m (2 * R)))
    (C : CloseOn (ball m (2 * R)) U s H m M ϑ) (y : E) :
    ‖newScore U s H m R y + H (y - m)‖ ≤ (cut (rel m R y) + drop (rel m R y) * rel m R y) * (ϑ * ‖H (y - m)‖) := by
  rw [newScore_add]
  rcases lt_or_ge (rel m R y) 4 with h | h
  · have hb := (rel_lt_four R0 y).1 h
    obtain ⟨c0, -, d0⟩ := cut_bounds (rel m R y)
    have P0 : 0 ≤ 2 / R ^ 2 * drop (rel m R y) := mul_nonneg (by positivity) d0
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg c0, abs_mul, abs_of_nonneg P0]
    have e1 := mul_le_mul_of_nonneg_left (C.score y hb) c0
    have e2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (C.err_le sH cs hb) P0) (norm_nonneg (y - m))
    have e3 : 2 / R ^ 2 * drop (rel m R y) * (ϑ / 2 * (‖H (y - m)‖ * ‖y - m‖)) * ‖y - m‖ =
        drop (rel m R y) * rel m R y * (ϑ * ‖H (y - m)‖) := by rw [rel]; ring
    rw [e3] at e2
    linarith
  · rw [(cut_out h).1, (cut_out h).2]; simp

/-- The changed scores are continuous, also on the sphere of radius `2 * R`, where the original ones need not have a limit. -/
theorem continuous_newScore (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (R0 : 0 < R) (cs : ContinuousOn s (ball m (2 * R)))
    (C : CloseOn (ball m (2 * R)) U s H m M ϑ) : Continuous (newScore U s H m R) := by
  have cH : Continuous (fun y => H (y - m)) := H.continuous.comp (continuous_id.sub continuous_const)
  have cr : Continuous (rel m R) := continuous_rel
  have cc : Continuous (fun y => cut (rel m R y)) := continuous_cut.comp cr
  have cd : Continuous (fun y => drop (rel m R y)) := continuous_drop.comp cr
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_or_ge (rel m R y) 4 with h | h
  · have hb := (rel_lt_four R0 y).1 h
    have c1 : ContinuousAt s y := cs.continuousAt (isOpen_ball.mem_nhds hb)
    have c2 : ContinuousAt U y := (C.hasFDerivAt isOpen_ball cs hb).continuousAt
    have c3 : ContinuousAt (quad H m) y := continuous_quad.continuousAt
    exact ((cc.continuousAt.smul c1).sub ((continuousAt_const.sub cc.continuousAt).smul cH.continuousAt)).add
      (((continuousAt_const.mul cd.continuousAt).mul (c2.sub c3)).smul (continuousAt_id.sub continuousAt_const))
  · have v : newScore U s H m R y = -H (y - m) := by rw [newScore, (cut_out h).1, (cut_out h).2]; simp
    have h1 : Tendsto (fun z => (cut (rel m R z) + drop (rel m R z) * rel m R z) * (ϑ * ‖H (z - m)‖)) (𝓝 y) (𝓝 0) := by
      have c : Continuous (fun z => (cut (rel m R z) + drop (rel m R z) * rel m R z) * (ϑ * ‖H (z - m)‖)) :=
        (cc.add (cd.mul cr)).mul (continuous_const.mul cH.norm)
      simpa only [(cut_out h).1, (cut_out h).2, zero_mul, add_zero] using c.tendsto y
    have h2 : Tendsto (fun z => newScore U s H m R z + H (z - m)) (𝓝 y) (𝓝 0) := squeeze_zero_norm (newScore_dist sH R0 cs C) h1
    have h3 := h2.sub (cH.tendsto y)
    rw [ContinuousAt, v]
    simpa using h3

/-- **The derivative along the ray from the mode**, in the form that the existence of a stationary law needs. -/
theorem new_radial (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (R0 : 0 < R) (ϑ0 : 0 ≤ ϑ) (cs : ContinuousOn s (ball m (2 * R)))
    (C : CloseOn (ball m (2 * R)) U s H m M ϑ) (y : E) :
    newLoss U H m R y + ⟪newScore U s H m R y, y - m⟫ ≤
      -(1 / 2 * ⟪H (y - m), y - m⟫) + 9 / 4 * (ϑ * (‖H (y - m)‖ * ‖y - m‖)) := by
  have i := newScore_inner (U := U) (s := s) (H := H) (m := m) (R := R) y (y - m)
  have hq : quad H m y = 1 / 2 * ⟪H (y - m), y - m⟫ := rfl
  have k0 : 0 ≤ ϑ * (‖H (y - m)‖ * ‖y - m‖) := by positivity
  rw [newLoss_eq]
  rcases lt_or_ge (rel m R y) 4 with h | h
  · have hb := (rel_lt_four R0 y).1 h
    obtain ⟨c0, -, d0⟩ := cut_bounds (rel m R y)
    have e1 : ⟪s y + H (y - m), y - m⟫ ≤ ϑ * (‖H (y - m)‖ * ‖y - m‖) := by
      refine (real_inner_le_norm _ _).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (C.score y hb) (norm_nonneg _)
    have e2 := (abs_le.1 (C.err_le sH cs hb)).2
    have e3 : 2 * ⟪y - m, y - m⟫ / R ^ 2 = 2 * rel m R y := by rw [real_inner_self_eq_norm_sq, rel]; ring
    rw [e3] at i
    have a1 := mul_le_mul_of_nonneg_left e1 c0
    have a2 := mul_le_mul_of_nonneg_left e2 c0
    have a3 := mul_le_mul_of_nonneg_left e2 (mul_nonneg d0 (rel_nonneg (m := m) (R := R) y))
    have a4 := mul_le_mul_of_nonneg_right (factor_radial (rel m R y)) k0
    linarith
  · rw [(cut_out h).1, (cut_out h).2] at i
    rw [(cut_out h).1]
    linarith

end RTS.NearMode
