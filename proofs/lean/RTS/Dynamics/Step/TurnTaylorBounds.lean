import RTS.Dynamics.Flow.StepsToFlowRate
import RTS.Bias.AveragedStep.KickRapidityVector
/-!
# Taylor bounds for the turn with sharp constants

Paper on constant speed, Online Appendix 1, `lem:s-turn`(iv). For a vector `w` and a direction `u` let `q = u·w`, let `P_u w = w - q u` (`FlowMap.tang w u`), and let
`b_w(u) = (2 q² - |w|²) u - q w` (`FlowRate.bend w u`). The turn `K = KK w u` with the normalizer `Z = ZK w u` satisfies

  `|K - u| ≤ |w|`, `|K - u - P_u w| ≤ ½ |w|²`, `|K - u - P_u w - ½ b_w(u)| ≤ ⅓ |w|³`, `|log Z| ≤ |w|`, `|log Z - q| ≤ ½ |w|²`.

The proof follows the paper. Along the turn `U(t) = KK (t w) u` the derivatives are `U' = P_U w`, `(P_U w)' = b_w(U)` and
`(b_w(U))' = 3 q p U + (q² - 2 p) P_U w` with `p = |P_U w|² = |w|² - q²` (`third`). The squared lengths of the last two vectors are `p |w|²` and
`p (q² + p)(q² + 4 p) ≤ 4 |w|⁶` (`bend_sq`, `third_sq`). Three integrations give the bounds (`turn_bounds`).
-/
open Real Set
open scoped RealInnerProductSpace

namespace RTS.TurnTaylorBounds
open Sampler FlowMap FlowRate AvgKick

/-- A function that starts at zero is bounded by the primitive of a bound for its derivative. -/
theorem prim {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f f' : ℝ → F} {B B' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (f0 : f 0 = 0)
    (hB : ∀ t, HasDerivAt B (B' t) t) (B0 : B 0 = 0) (bd : ∀ t, 0 ≤ t → t ≤ 1 → ‖f' t‖ ≤ B' t) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : ‖f t‖ ≤ B t :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1) (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x _ => (hf x).hasDerivWithinAt) (by rw [f0, B0, norm_zero]) hB (fun x hx => bd x hx.1 hx.2.le) ⟨t0, t1⟩

/-- The primitives `k t`, `k t²/2` and `k t³/3` of the bounds `k`, `k t` and `k t²`. -/
theorem pr1 (k t : ℝ) : HasDerivAt (fun t : ℝ => k * t) k t := by simpa using (hasDerivAt_id t).const_mul k

theorem pr2 (k t : ℝ) : HasDerivAt (fun t : ℝ => k * (t ^ 2 / 2)) (k * t) t :=
  (((hasDerivAt_pow 2 t).div_const 2).const_mul k).congr_deriv (by norm_num)

theorem pr3 (k t : ℝ) : HasDerivAt (fun t : ℝ => k * (t ^ 3 / 3)) (k * t ^ 2) t :=
  (((hasDerivAt_pow 3 t).div_const 3).const_mul k).congr_deriv (by norm_num)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### The lengths of the derivatives -/

section lengths
variable {u : E}

theorem tang_inner (w u : E) : ⟪tang w u, w⟫ = ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 := by
  rw [tang, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring

theorem orth (hu : ‖u‖ = 1) (w : E) : ⟪u, tang w u⟫ = 0 := by
  rw [tang, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring

theorem tang_sq (hu : ‖u‖ = 1) (w : E) : ‖tang w u‖ ^ 2 = ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 := by
  rw [tang, norm_sub_sq_real, norm_smul, hu, real_inner_smul_right, real_inner_comm u w, Real.norm_eq_abs, mul_one, sq_abs]; ring

/-- The squared length of `a u + b P_u w`. -/
theorem comb_sq (hu : ‖u‖ = 1) (w : E) (a b : ℝ) : ‖a • u + b • tang w u‖ ^ 2 = a ^ 2 + b ^ 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2) := by
  rw [norm_add_sq_real, norm_smul, norm_smul, hu, real_inner_smul_left, real_inner_smul_right, orth hu, mul_pow, mul_pow, tang_sq hu,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

/-- `p = |w|² - q²` lies between `0` and `|w|²`. -/
theorem p_mem (hu : ‖u‖ = 1) (w : E) : 0 ≤ ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 ∧ ‖w‖ ^ 2 - ⟪u, w⟫ ^ 2 ≤ ‖w‖ ^ 2 :=
  ⟨by rw [← tang_sq hu]; positivity, by linarith [sq_nonneg ⟪u, w⟫]⟩

/-- `|b_w(u)|² = p |w|²`. -/
theorem bend_sq (hu : ‖u‖ = 1) (w : E) : ‖bend w u‖ ^ 2 = (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2) * ‖w‖ ^ 2 := by
  have e : bend w u = (-(‖w‖ ^ 2 - ⟪u, w⟫ ^ 2)) • u + (-⟪u, w⟫) • tang w u := by rw [bend, tang]; module
  rw [e, comb_sq hu]; ring

/-- The derivative of `b_w(U)` along the turn. -/
noncomputable def third (w u : E) : E :=
  (3 * ⟪u, w⟫ * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2)) • u + (⟪u, w⟫ ^ 2 - 2 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2)) • tang w u

/-- With `p = |w|² - q²` the squared length of the third derivative is `p (q² + p)(q² + 4 p)`. -/
theorem third_sq (hu : ‖u‖ = 1) (w : E) : ‖third w u‖ ^ 2 =
    (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2) * (⟪u, w⟫ ^ 2 + (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2)) * (⟪u, w⟫ ^ 2 + 4 * (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2)) := by
  rw [third, comb_sq hu]; ring

theorem tang_len (hu : ‖u‖ = 1) (w : E) : ‖tang w u‖ ≤ ‖w‖ :=
  le_of_sq_le_sq (by rw [tang_sq hu]; exact (p_mem hu w).2) (norm_nonneg _)

theorem bend_len (hu : ‖u‖ = 1) (w : E) : ‖bend w u‖ ≤ ‖w‖ ^ 2 :=
  le_of_sq_le_sq (by rw [bend_sq hu, sq (‖w‖ ^ 2)]; exact mul_le_mul_of_nonneg_right (p_mem hu w).2 (sq_nonneg _)) (sq_nonneg _)

theorem third_len (hu : ‖u‖ = 1) (w : E) : ‖third w u‖ ≤ 2 * ‖w‖ ^ 3 := by
  obtain ⟨p0, p1⟩ := p_mem hu w
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [third_sq hu, show ⟪u, w⟫ ^ 2 + (‖w‖ ^ 2 - ⟪u, w⟫ ^ 2) = ‖w‖ ^ 2 by ring]
  calc _ ≤ ‖w‖ ^ 2 * ‖w‖ ^ 2 * (4 * ‖w‖ ^ 2) := by
        gcongr
        linarith [sq_nonneg ⟪u, w⟫]
    _ = _ := by ring

end lengths

variable [FiniteDimensional ℝ E]

/-! ### The derivatives along the turn -/

theorem dU (w : E) (u : Dir E) (t : ℝ) : HasDerivAt (fun t : ℝ => (KK (t • w) u : E)) (tang w (KK (t • w) u : E)) t := hasDerivAt_KK w u t

/-- `q' = p`. -/
theorem dq (w : E) (u : Dir E) (t : ℝ) :
    HasDerivAt (fun t : ℝ => ⟪(KK (t • w) u : E), w⟫) (‖w‖ ^ 2 - ⟪(KK (t • w) u : E), w⟫ ^ 2) t := by
  have h := (dU w u t).inner ℝ (hasDerivAt_const t w)
  rw [inner_zero_right, zero_add, tang_inner] at h
  exact h

/-- `(P_U w)' = b_w(U)`. -/
theorem dP (w : E) (u : Dir E) (t : ℝ) : HasDerivAt (fun t : ℝ => tang w (KK (t • w) u : E)) (bend w (KK (t • w) u : E)) t := by
  refine (((dq w u t).smul (dU w u t)).const_sub w).congr_deriv ?_
  rw [bend, tang]; module

/-- `(b_w(U))' = 3 q p U + (q² - 2 p) P_U w`. -/
theorem dB (w : E) (u : Dir E) (t : ℝ) : HasDerivAt (fun t : ℝ => bend w (KK (t • w) u : E)) (third w (KK (t • w) u : E)) t := by
  have h := dq w u t
  have h2 := ((h.mul h).const_mul 2).sub_const (‖w‖ ^ 2)
  have k := (h2.smul (dU w u t)).sub (h.smul_const w)
  have e : (fun t : ℝ => bend w (KK (t • w) u : E)) =
      fun t : ℝ => (2 * (⟪(KK (t • w) u : E), w⟫ * ⟪(KK (t • w) u : E), w⟫) - ‖w‖ ^ 2) • (KK (t • w) u : E) - ⟪(KK (t • w) u : E), w⟫ • w := by
    funext t; rw [bend, sq ⟪(KK (t • w) u : E), w⟫]
  rw [e]
  refine k.congr_deriv ?_
  simp only [third, tang, Pi.mul_apply]
  module

/-! ### The bounds -/

omit [FiniteDimensional ℝ E] in
theorem start (w : E) (u : Dir E) : (KK ((0 : ℝ) • w) u : E) = u := by rw [zero_smul, KK_zero]

/-- The turn after the time `t ≤ 1`. -/
theorem turn_path (w : E) (u : Dir E) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    ‖(KK (t • w) u : E) - u‖ ≤ ‖w‖ * t ∧ ‖(KK (t • w) u : E) - u - t • tang w (u : E)‖ ≤ ‖w‖ ^ 2 * (t ^ 2 / 2) ∧
      ‖(KK (t • w) u : E) - u - t • tang w (u : E) - (t ^ 2 / 2) • bend w (u : E)‖ ≤ ‖w‖ ^ 3 * (t ^ 3 / 3) := by
  have id1 : ∀ (a : E) (t : ℝ), HasDerivAt (fun t : ℝ => t • a) a t := fun a t => by simpa using (hasDerivAt_id t).smul_const a
  have id2 : ∀ (a : E) (t : ℝ), HasDerivAt (fun t : ℝ => (t ^ 2 / 2) • a) (t • a) t := fun a t => by
    have := pr2 1 t
    simp only [one_mul] at this
    exact this.smul_const a
  have n : ∀ t : ℝ, ‖(KK (t • w) u : E)‖ = 1 := fun t => norm_dir _
  have s := start w u
  -- the first derivative
  have a1 : ∀ t, 0 ≤ t → t ≤ 1 → ‖(KK (t • w) u : E) - u‖ ≤ ‖w‖ * t := fun t t0 t1 =>
    prim (fun t => (dU w u t).sub_const (u : E)) (by rw [s, sub_self]) (pr1 ‖w‖) (mul_zero _) (fun t _ _ => tang_len (n t) w) t0 t1
  -- the second derivative
  have a2 : ∀ t, 0 ≤ t → t ≤ 1 → ‖tang w (KK (t • w) u : E) - tang w (u : E)‖ ≤ ‖w‖ ^ 2 * t := fun t t0 t1 =>
    prim (fun t => (dP w u t).sub_const (tang w (u : E))) (by rw [s, sub_self]) (pr1 (‖w‖ ^ 2)) (mul_zero _) (fun t _ _ => bend_len (n t) w) t0 t1
  have a3 : ∀ t, 0 ≤ t → t ≤ 1 → ‖(KK (t • w) u : E) - u - t • tang w (u : E)‖ ≤ ‖w‖ ^ 2 * (t ^ 2 / 2) := fun t t0 t1 =>
    prim (fun t => ((dU w u t).sub_const (u : E)).sub (id1 (tang w (u : E)) t)) (by simp only [Pi.sub_apply]; rw [s, sub_self, zero_smul, sub_zero])
      (pr2 (‖w‖ ^ 2)) (by norm_num) a2 t0 t1
  -- the third derivative
  have b1 : ∀ t, 0 ≤ t → t ≤ 1 → ‖bend w (KK (t • w) u : E) - bend w (u : E)‖ ≤ 2 * ‖w‖ ^ 3 * t := fun t t0 t1 =>
    prim (fun t => (dB w u t).sub_const (bend w (u : E))) (by rw [s, sub_self]) (pr1 (2 * ‖w‖ ^ 3)) (mul_zero _) (fun t _ _ => third_len (n t) w) t0 t1
  have b2 : ∀ t, 0 ≤ t → t ≤ 1 → ‖tang w (KK (t • w) u : E) - tang w (u : E) - t • bend w (u : E)‖ ≤ ‖w‖ ^ 3 * t ^ 2 := fun t t0 t1 =>
    (prim (fun t => ((dP w u t).sub_const (tang w (u : E))).sub (id1 (bend w (u : E)) t))
      (by simp only [Pi.sub_apply]; rw [s, sub_self, zero_smul, sub_zero]) (pr2 (2 * ‖w‖ ^ 3)) (by norm_num) b1 t0 t1).trans (le_of_eq (by ring))
  have b3 : ∀ t, 0 ≤ t → t ≤ 1 → ‖(KK (t • w) u : E) - u - t • tang w (u : E) - (t ^ 2 / 2) • bend w (u : E)‖ ≤ ‖w‖ ^ 3 * (t ^ 3 / 3) := fun t t0 t1 =>
    prim (fun t => (((dU w u t).sub_const (u : E)).sub (id1 (tang w (u : E)) t)).sub (id2 (bend w (u : E)) t))
      (by simp only [Pi.sub_apply]; rw [s]; norm_num) (pr3 (‖w‖ ^ 3)) (by norm_num) b2 t0 t1
  exact ⟨a1 t t0 t1, a3 t t0 t1, b3 t t0 t1⟩

/-- The logarithm of the normalizer after the time `t ≤ 1`. -/
theorem log_path (w : E) (u : Dir E) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) : |log (ZK (t • w) u) - t * ⟪(u : E), w⟫| ≤ ‖w‖ ^ 2 * (t ^ 2 / 2) := by
  have s := start w u
  have z0 : log (ZK ((0 : ℝ) • w) u) = 0 := by rw [zero_smul]; simp [ZK, Z]
  have a2 : ∀ t, 0 ≤ t → t ≤ 1 → ‖⟪(KK (t • w) u : E), w⟫ - ⟪(u : E), w⟫‖ ≤ ‖w‖ ^ 2 * t := fun t t0 t1 =>
    prim (fun t => (dq w u t).sub_const ⟪(u : E), w⟫) (by rw [s, sub_self]) (pr1 (‖w‖ ^ 2)) (mul_zero _) (fun t _ _ => by
      obtain ⟨p0, p1⟩ := p_mem (norm_dir (KK (t • w) u)) w
      rw [Real.norm_eq_abs, abs_of_nonneg p0]; exact p1) t0 t1
  have id1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * ⟪(u : E), w⟫) ⟪(u : E), w⟫ t := fun t => by simpa using (hasDerivAt_id t).mul_const ⟪(u : E), w⟫
  exact prim (fun t => (hasDerivAt_log_ZK w u t).sub (id1 t)) (by simp only [Pi.sub_apply]; rw [z0, zero_mul, sub_zero]) (pr2 (‖w‖ ^ 2)) (by norm_num) a2 t0 t1

/-- **The bounds of the lemma**, with the constants `1`, `½`, `⅓`, `1` and `½`. -/
theorem turn_bounds (w : E) (u : Dir E) :
    ‖(KK w u : E) - u‖ ≤ ‖w‖ ∧ ‖(KK w u : E) - u - tang w (u : E)‖ ≤ 1 / 2 * ‖w‖ ^ 2 ∧
      ‖(KK w u : E) - u - tang w (u : E) - (1 / 2 : ℝ) • bend w (u : E)‖ ≤ 1 / 3 * ‖w‖ ^ 3 ∧ |log (ZK w u)| ≤ ‖w‖ ∧
        |log (ZK w u) - ⟪(u : E), w⟫| ≤ 1 / 2 * ‖w‖ ^ 2 := by
  obtain ⟨a, b, c⟩ := turn_path w u zero_le_one le_rfl
  have d := log_path w u zero_le_one le_rfl
  simp only [one_smul, one_mul, mul_one, one_pow] at a b c d
  exact ⟨a, b.trans (le_of_eq (by ring)), c.trans (le_of_eq (by ring)), abs_log_ZK w u, d.trans (le_of_eq (by ring))⟩

end RTS.TurnTaylorBounds
