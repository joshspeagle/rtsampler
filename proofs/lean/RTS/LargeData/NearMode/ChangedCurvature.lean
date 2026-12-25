import RTS.LargeData.NearMode.ChangedScores

/-!
# Changed scores that satisfy the conditions on the whole space

This file belongs to the second online appendix of the paper on the thermostat, to the part after the
proposition on targets that are close to a normal target (`prop:f-near`).

The main theorem is `exists_changed`. If the conditions `CloseOn` hold in the ball of radius `2 * R` with the constants `M` and `ϑ`,
there are a function and scores that agree with the given ones in the ball of radius `R` and satisfy the conditions
everywhere with the constants `max M Λ + 11 * ϑ * Λ` and `2 * ϑ`.

The second-order condition needs no second derivatives. Along a line, the right slopes of the derivative of the changed function
are bounded with the product rule (`curvature_sum`), and a mean value theorem turns this into the condition. A sphere needs care, because
nothing is assumed on it. The proof first uses a slightly smaller radius and then lets it increase to `R`.
`curv_of_second` shows that the usual bound of the second derivative implies the second-order condition.
-/

open Set Filter Topology Metric
open scoped RealInnerProductSpace

namespace RTS.NearMode

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : E → ℝ} {s : E → E} {H : E →L[ℝ] E} {m : E} {M ϑ Λ R ρ : ℝ} {B : Set E}

/-- The second-order condition at two points bounds the change of the scores in the direction of the step. -/
theorem CloseOn.one_sided (C : CloseOn B U s H m M ϑ) {y y' : E} (hy : y ∈ B) (hy' : y' ∈ B) :
    ⟪s y - s y', y' - y⟫ ≤ M * ‖y' - y‖ ^ 2 := by
  have u1 := C.curv y hy (y' - y) (by rwa [add_sub_cancel])
  have u2 := C.curv y' hy' (y - y') (by rwa [add_sub_cancel])
  rw [add_sub_cancel] at u1 u2
  rw [show y - y' = -(y' - y) by abel, inner_neg_right, norm_neg] at u2
  rw [inner_sub_left]; linarith

theorem CloseOn.line_slope (oB : IsOpen B) (C : CloseOn B U s H m M ϑ) {y w : E} {t : ℝ} (hy : y + t • w ∈ B) :
    ∀ᶠ z in 𝓝[>] t, -⟪s (y + z • w) + H (y + z • w - m), w⟫ - -⟪s (y + t • w) + H (y + t • w - m), w⟫ ≤
      (M * ‖w‖ ^ 2 - ⟪H w, w⟫) * (z - t) := by
  have ev : ∀ᶠ z in 𝓝 t, y + z • w ∈ B := (hasDerivAt_line y w t).continuousAt.eventually (oB.mem_nhds hy)
  filter_upwards [nhdsWithin_le_nhds ev, self_mem_nhdsWithin] with z hz zt
  have p : 0 < z - t := sub_pos.2 zt
  have o := C.one_sided hy hz
  have e1 : y + z • w - (y + t • w) = (z - t) • w := by module
  have e2 : y + z • w - m = (y + t • w - m) + (z - t) • w := by module
  rw [e1, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_sub_left] at o
  rw [e2, map_add, _root_.map_smul]
  simp only [inner_add_left, real_inner_smul_left]
  have o' : ⟪s (y + t • w), w⟫ - ⟪s (y + z • w), w⟫ ≤ M * (z - t) * ‖w‖ ^ 2 := by
    refine le_of_mul_le_mul_left ?_ p
    linarith
  linarith

/-- **The terms with derivatives of the cutoff.** Here `X` is the distance to the mode, `N` the length of the direction, `q₁` the derivative of
the argument `q` of the cutoff, and `e` the difference of the two functions with the derivative `e₁`. -/
theorem curvature_sum {X N R ϑ Λ q q₁ e₁ e D K : ℝ} (X0 : 0 ≤ X) (N0 : 0 ≤ N) (ϑ0 : 0 ≤ ϑ) (Λ0 : 0 ≤ Λ)
    (hq : q = X ^ 2 / R ^ 2) (h1 : |q₁| ≤ 2 * (X * N) / R ^ 2) (h2 : |e₁| ≤ ϑ * (Λ * X) * N) (h3 : |e| ≤ ϑ / 2 * (Λ * X * X))
    (D0 : 0 ≤ D) (K0 : 0 ≤ K) (hK : 5 * (D * q) + 2 * (K * q ^ 2) ≤ 11) :
    -(D * (2 * (q₁ * e₁) + 2 * N ^ 2 / R ^ 2 * e)) + K * (q₁ ^ 2 * |e|) ≤ 11 * ϑ * Λ * N ^ 2 := by
  have b1 : |q₁ * e₁| ≤ 2 * (ϑ * Λ) * q * N ^ 2 := by
    rw [abs_mul]
    calc _ ≤ 2 * (X * N) / R ^ 2 * (ϑ * (Λ * X) * N) := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      _ = _ := by rw [hq]; ring
  have b2 : |2 * N ^ 2 / R ^ 2 * e| ≤ ϑ * Λ * q * N ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * N ^ 2 / R ^ 2)]
    calc _ ≤ 2 * N ^ 2 / R ^ 2 * (ϑ / 2 * (Λ * X * X)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by rw [hq]; ring
  have b3 : q₁ ^ 2 * |e| ≤ 2 * (ϑ * Λ) * q ^ 2 * N ^ 2 := by
    have : q₁ ^ 2 ≤ (2 * (X * N) / R ^ 2) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    calc _ ≤ (2 * (X * N) / R ^ 2) ^ 2 * (ϑ / 2 * (Λ * X * X)) := mul_le_mul this h3 (abs_nonneg _) (by positivity)
      _ = _ := by rw [hq]; ring
  have f1 : -(D * (2 * (q₁ * e₁) + 2 * N ^ 2 / R ^ 2 * e)) ≤ D * (5 * (ϑ * Λ) * q * N ^ 2) := by
    rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 b1).1, (abs_le.1 b2).1]) D0
  have f2 := mul_le_mul_of_nonneg_left b3 K0
  have f3 := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ ϑ * Λ * N ^ 2)
  linarith

/-- **Right slopes of the derivative of the changed function along a line**, if the conditions hold in a slightly larger ball. -/
theorem new_slope (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (nH : ∀ x, ‖H x‖ ≤ Λ * ‖x‖) (Λ0 : 0 ≤ Λ)
    (R0 : 0 < R) (ϑ0 : 0 ≤ ϑ) (hρ : 2 * R < ρ) (cs : ContinuousOn s (ball m ρ)) (C : CloseOn (ball m ρ) U s H m M ϑ)
    (y w : E) {t r : ℝ} (hr : (max M Λ + 11 * ϑ * Λ) * ‖w‖ ^ 2 < r) :
    ∀ᶠ z in 𝓝[>] t, slope (fun t : ℝ => -⟪newScore U s H m R (y + t • w), w⟫) t z < r := by
  have form : (fun z : ℝ => -⟪newScore U s H m R (y + z • w), w⟫) = fun z : ℝ => ⟪H (y - m), w⟫ + ⟪H w, w⟫ * z +
      (cut (rel m R (y + z • w)) * -⟪s (y + z • w) + H (y + z • w - m), w⟫ -
        drop (rel m R (y + z • w)) * (2 * ⟪y + z • w - m, w⟫ / R ^ 2 * (U (y + z • w) - quad H m (y + z • w)))) := by
    funext z
    have e : ⟪H (y + z • w - m), w⟫ = ⟪H (y - m), w⟫ + ⟪H w, w⟫ * z := by
      rw [show y + z • w - m = (y - m) + z • w by module, map_add, _root_.map_smul, inner_add_left, real_inner_smul_left]; ring
    rw [newScore_inner, e]
  rw [form]
  have W : 0 ≤ ‖w‖ ^ 2 := by positivity
  have aΛ : ⟪H w, w⟫ ≤ max M Λ * ‖w‖ ^ 2 := (hΛ w).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) W)
  have pos : 0 ≤ 11 * ϑ * Λ * ‖w‖ ^ 2 := by positivity
  rcases le_or_gt (rel m R (y + t • w)) 4 with h | h
  · have hb : y + t • w ∈ ball m ρ := mem_ball_iff_norm.2 (((rel_le_four R0 _).1 h).trans_lt hρ)
    obtain ⟨K, K0, lip, hK⟩ := drop_local (rel_nonneg _) h
    refine slope_lt (A := M * ‖w‖ ^ 2) (rel_line y w t) (rel_line₂ y w t) (C.line isOpen_ball cs sH hb)
      (C.line_slope isOpen_ball hb) lip (lt_of_le_of_lt ?_ hr)
    have g1 : |2 * ⟪y + t • w - m, w⟫ / R ^ 2| ≤ 2 * (‖y + t • w - m‖ * ‖w‖) / R ^ 2 := by
      rw [abs_div, abs_mul, abs_two, abs_of_pos (by positivity : 0 < R ^ 2)]
      gcongr
      exact abs_real_inner_le_norm _ _
    have g2 : |-⟪s (y + t • w) + H (y + t • w - m), w⟫| ≤ ϑ * (Λ * ‖y + t • w - m‖) * ‖w‖ := by
      rw [abs_neg]
      refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (C.score _ hb).trans (mul_le_mul_of_nonneg_left (nH _) ϑ0)
    have g3 : |U (y + t • w) - quad H m (y + t • w)| ≤ ϑ / 2 * (Λ * ‖y + t • w - m‖ * ‖y + t • w - m‖) :=
      (C.err_le sH cs hb).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (nH _) (norm_nonneg _)) (by positivity))
    have g := curvature_sum (norm_nonneg _) (norm_nonneg w) ϑ0 Λ0 (q := rel m R (y + t • w)) rfl g1 g2 g3
      (cut_bounds (rel m R (y + t • w))).2.2 K0 hK
    have g4 : max (M * ‖w‖ ^ 2) ⟪H w, w⟫ ≤ max M Λ * ‖w‖ ^ 2 :=
      max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) W) aΛ
    linarith
  · have ev : ∀ᶠ z in 𝓝 t, 4 < rel m R (y + z • w) := (rel_line y w t).continuousAt.eventually (lt_mem_nhds h)
    filter_upwards [nhdsWithin_le_nhds ev, self_mem_nhdsWithin] with z hz zt
    have zt' : 0 < z - t := sub_pos.2 zt
    have a1 : ⟪H w, w⟫ < r := by linarith
    rw [slope_def_field, (cut_out hz.le).1, (cut_out hz.le).2, (cut_out h.le).1, (cut_out h.le).2, div_lt_iff₀ zt']
    linarith [mul_lt_mul_of_pos_right a1 zt']

/-- The changed function has the derivative `-⟪newScore, w⟫` along lines, if the conditions hold in a slightly larger ball. -/
theorem newLoss_line (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (R0 : 0 < R) (hρ : 2 * R < ρ) (cs : ContinuousOn s (ball m ρ))
    (C : CloseOn (ball m ρ) U s H m M ϑ) (y w : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => newLoss U H m R (y + t • w)) (-⟪newScore U s H m R (y + t • w), w⟫) t := by
  rcases le_or_gt (rel m R (y + t • w)) 4 with h | h
  · have hb : y + t • w ∈ ball m ρ := mem_ball_iff_norm.2 (((rel_le_four R0 _).1 h).trans_lt hρ)
    have d1 := (hasDerivAt_cut (rel m R (y + t • w))).comp t (rel_line (m := m) (R := R) y w t)
    have d2 : HasDerivAt (fun t : ℝ => cut (rel m R (y + t • w))) (-drop (rel m R (y + t • w)) * (2 * ⟪y + t • w - m, w⟫ / R ^ 2)) t := d1
    refine (((quad_line sH y w t).fun_add (d2.fun_mul (C.line isOpen_ball cs sH hb))).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun z => newLoss_eq _)
    rw [newScore_inner]; ring
  · have ev : ∀ᶠ z in 𝓝 t, 4 < rel m R (y + z • w) := (rel_line y w t).continuousAt.eventually (lt_mem_nhds h)
    refine ((quad_line (m := m) sH y w t).congr_deriv ?_).congr_of_eventuallyEq ?_
    · rw [newScore_inner, (cut_out h.le).1, (cut_out h.le).2]; ring
    · filter_upwards [ev] with z hz
      rw [newLoss_eq, (cut_out hz.le).1]; ring

theorem curv_of_lt (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (nH : ∀ x, ‖H x‖ ≤ Λ * ‖x‖) (Λ0 : 0 ≤ Λ)
    (R0 : 0 < R) (ϑ0 : 0 ≤ ϑ) (hρ : 2 * R < ρ) (cs : ContinuousOn s (ball m ρ)) (C : CloseOn (ball m ρ) U s H m M ϑ) (y w : E) :
    newLoss U H m R (y + w) ≤ newLoss U H m R y - ⟪newScore U s H m R y, w⟫ + (max M Λ + 11 * ϑ * Λ) / 2 * ‖w‖ ^ 2 := by
  have sub : ball m (2 * R) ⊆ ball m ρ := ball_subset_ball hρ.le
  have cN := continuous_newScore sH R0 (cs.mono sub) (C.mono sub)
  have cg : Continuous (fun t : ℝ => -⟪newScore U s H m R (y + t • w), w⟫) := by fun_prop
  have key := le_of_deriv_le (φ := fun t : ℝ => newLoss U H m R (y + t • w)) (A := (max M Λ + 11 * ϑ * Λ) * ‖w‖ ^ 2)
    (fun t _ => newLoss_line sH R0 hρ cs C y w t)
    (fun t ht => le_of_slopes cg (fun t r hr => new_slope sH hΛ nH Λ0 R0 ϑ0 hρ cs C y w hr) ht.1)
  simp only [one_smul, zero_smul, add_zero] at key
  linarith

/-- **The second-order condition of the changed function on the whole space.** The conditions are only assumed in the open ball
of radius `2 * R`. The radius of the cutoff increases to `R`. -/
theorem newLoss_curv (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (nH : ∀ x, ‖H x‖ ≤ Λ * ‖x‖) (Λ0 : 0 ≤ Λ)
    (R0 : 0 < R) (ϑ0 : 0 ≤ ϑ) (cs : ContinuousOn s (ball m (2 * R))) (C : CloseOn (ball m (2 * R)) U s H m M ϑ) (y w : E) :
    newLoss U H m R (y + w) ≤ newLoss U H m R y - ⟪newScore U s H m R y, w⟫ + (max M Λ + 11 * ϑ * Λ) / 2 * ‖w‖ ^ 2 := by
  have c1 : ∀ z, ContinuousAt (fun r => rel m r z) R := fun z =>
    continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 R0.ne')
  have c2 : ∀ z, ContinuousAt (fun r => cut (rel m r z)) R := fun z => continuous_cut.continuousAt.comp (c1 z)
  have c3 : ∀ z, ContinuousAt (fun r => drop (rel m r z)) R := fun z => continuous_drop.continuousAt.comp (c1 z)
  have c4 : ∀ z, ContinuousAt (fun r => newLoss U H m r z) R := fun z =>
    ((c2 z).mul continuousAt_const).add ((continuousAt_const.sub (c2 z)).mul continuousAt_const)
  have c5 : ContinuousAt (fun r : ℝ => 2 / r ^ 2) R := continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 R0.ne')
  have c6 : ContinuousAt (fun r => newScore U s H m r y) R :=
    (((c2 y).smul continuousAt_const).sub ((continuousAt_const.sub (c2 y)).smul continuousAt_const)).add
      (((c5.mul (c3 y)).mul continuousAt_const).smul continuousAt_const)
  have c7 : ContinuousAt (fun r => newLoss U H m r y - ⟪newScore U s H m r y, w⟫ + (max M Λ + 11 * ϑ * Λ) / 2 * ‖w‖ ^ 2) R :=
    ((c4 y).sub (ContinuousAt.inner (𝕜 := ℝ) c6 continuousAt_const)).add continuousAt_const
  refine le_of_tendsto_of_tendsto (b := 𝓝[<] R) ((c4 (y + w)).tendsto.mono_left nhdsWithin_le_nhds)
    (c7.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT R0] with r hr
  exact curv_of_lt sH hΛ nH Λ0 hr.1 ϑ0 (by linarith [hr.2]) cs C y w

theorem norm_le_of_form (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (H0 : ∀ x, 0 ≤ ⟪H x, x⟫) (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2)
    (Λ0 : 0 < Λ) (x : E) : ‖H x‖ ≤ Λ * ‖x‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  calc _ ≤ Λ * ⟪H x, x⟫ := DampCov.cs sH H0 hΛ Λ0 x
    _ ≤ Λ * (Λ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left (hΛ x) Λ0.le
    _ = _ := by ring

/-- **Changed scores.** Let `0 ≤ H ≤ Λ`. If the conditions on the target hold in the ball of radius `2 * R` around the mode with the constants
`M` and `ϑ`, there are a function `U'` and continuous scores `s'`, minus its gradient, that are equal to `U` and `s` in the ball of radius
`R` and satisfy the conditions on the whole space with the constants `max M Λ + 11 * ϑ * Λ` and `2 * ϑ`. The last bound controls the
derivative along the rays from the mode. -/
theorem exists_changed (sH : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫) (H0 : ∀ x, 0 ≤ ⟪H x, x⟫) (hΛ : ∀ x, ⟪H x, x⟫ ≤ Λ * ‖x‖ ^ 2) (Λ0 : 0 < Λ)
    (R0 : 0 < R) (ϑ0 : 0 ≤ ϑ) (cs : ContinuousOn s (ball m (2 * R))) (C : CloseOn (ball m (2 * R)) U s H m M ϑ) :
    ∃ (U' : E → ℝ) (s' : E → E), (∀ y, ‖y - m‖ ≤ R → U' y = U y ∧ s' y = s y) ∧ Continuous s' ∧
      (∀ y, HasFDerivAt U' (-(innerSL ℝ (s' y))) y) ∧ CloseOn univ U' s' H m (max M Λ + 11 * ϑ * Λ) (2 * ϑ) ∧
      ∀ y, U' y + ⟪s' y, y - m⟫ ≤ -(1 / 2 * ⟪H (y - m), y - m⟫) + 9 / 4 * (ϑ * (‖H (y - m)‖ * ‖y - m‖)) := by
  have cN := continuous_newScore sH R0 cs C
  have K : CloseOn univ (newLoss U H m R) (newScore U s H m R) H m (max M Λ + 11 * ϑ * Λ) (2 * ϑ) := by
    refine ⟨fun y _ => (newLoss_bounds R0 H0 C y).1, fun y _ => (newLoss_bounds R0 H0 C y).2, fun y _ => ?_,
      fun y _ w _ => newLoss_curv sH hΛ (norm_le_of_form sH H0 hΛ Λ0) Λ0.le R0 ϑ0 cs C y w⟩
    have k0 : 0 ≤ ϑ * ‖H (y - m)‖ := by positivity
    linarith [newScore_dist sH R0 cs C y, mul_le_mul_of_nonneg_right (factor_grad (rel m R y)) k0]
  exact ⟨newLoss U H m R, newScore U s H m R, fun y hy => new_eq R0 hy, cN,
    fun y => K.hasFDerivAt isOpen_univ cN.continuousOn (mem_univ y), K, new_radial sH R0 ϑ0 cs C⟩

/-- **The usual formulation with second derivatives.** On a convex set the second-order condition follows if the second derivative of `U`
is at most `M` in every direction. Here `S y` is the derivative of the scores. -/
theorem curv_of_second {S : E → E →L[ℝ] E} (cB : Convex ℝ B) (dU : ∀ y ∈ B, HasFDerivAt U (-(innerSL ℝ (s y))) y)
    (ds : ∀ y ∈ B, HasFDerivAt s (S y) y) (h : ∀ y ∈ B, ∀ w, -⟪S y w, w⟫ ≤ M * ‖w‖ ^ 2) {y w : E} (hy : y ∈ B) (hw : y + w ∈ B) :
    U (y + w) ≤ U y - ⟪s y, w⟫ + M / 2 * ‖w‖ ^ 2 := by
  have inb : ∀ t ∈ Icc (0 : ℝ) 1, y + t • w ∈ B := fun t ht => cB.add_smul_mem hy hw ht
  have d1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => U (y + t • w)) (-⟪s (y + t • w), w⟫) t := by
    intro t ht
    have h0 := (dU _ (inb t ht)).comp_hasDerivAt t (hasDerivAt_line y w t)
    exact h0
  have d2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => -⟪s (y + t • w), w⟫) (-⟪S (y + t • w) w, w⟫) t := by
    intro t ht
    have h0 := (ds _ (inb t ht)).comp_hasDerivAt t (hasDerivAt_line y w t)
    have l : HasDerivAt (fun t : ℝ => s (y + t • w)) (S (y + t • w) w) t := h0
    exact (l.inner ℝ (hasDerivAt_const t w)).fun_neg.congr_deriv (by rw [inner_zero_right, zero_add])
  have dB : ∀ t : ℝ, HasDerivAt (fun t => -⟪s (y + (0 : ℝ) • w), w⟫ + M * ‖w‖ ^ 2 * t) (M * ‖w‖ ^ 2) t := fun t =>
    (((hasDerivAt_id' t).const_mul _).const_add _).congr_deriv (mul_one _)
  have g : ∀ t ∈ Icc (0 : ℝ) 1, -⟪s (y + t • w), w⟫ ≤ -⟪s (y + (0 : ℝ) • w), w⟫ + M * ‖w‖ ^ 2 * t := fun t ht =>
    image_le_of_deriv_right_le_deriv_boundary (f := fun t : ℝ => -⟪s (y + t • w), w⟫) (f' := fun t => -⟪S (y + t • w) w, w⟫)
      (B := fun t => -⟪s (y + (0 : ℝ) • w), w⟫ + M * ‖w‖ ^ 2 * t) (B' := fun _ => M * ‖w‖ ^ 2)
      (fun x hx => (d2 x hx).continuousAt.continuousWithinAt) (fun x hx => (d2 x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
      (by simp) (fun x _ => (dB x).continuousAt.continuousWithinAt) (fun x _ => (dB x).hasDerivWithinAt)
      (fun x hx => h _ (inb x (Ico_subset_Icc_self hx)) w) ht
  have key := le_of_deriv_le (φ := fun t : ℝ => U (y + t • w)) d1 g
  simp only [one_smul, zero_smul, add_zero] at key
  linarith

end RTS.NearMode
