import Mathlib

/-!
# The cutoff for the changed scores

This file belongs to the second online appendix of the paper on the thermostat, to the part after the
proposition on targets that are close to a normal target (`prop:f-near`). There the negative log
density and its gradient are changed outside of a ball such that the conditions of the proposition
hold on the whole space.

The cutoff is a function of `q = ‖y - m‖ ^ 2 / R ^ 2`. It is one for `q ≤ 1` and zero for `4 ≤ q`.
Between them it consists of two parabolas that meet at `q = 3 / 2` with the same slope. The file
contains its derivative, the two bounds for the first derivatives, the bound for the second
derivative, and a mean value theorem for functions whose right slopes are bounded.
-/

open Set Filter Topology

namespace RTS.NearMode

/-- The cutoff, written with positive parts. -/
noncomputable def cut (q : ℝ) : ℝ :=
  1 - 2 / 3 * max (q - 1) 0 ^ 2 + 4 / 5 * max (q - 3 / 2) 0 ^ 2 - 2 / 15 * max (q - 4) 0 ^ 2

/-- The speed at which the cutoff falls, that is minus its derivative. -/
noncomputable def drop (q : ℝ) : ℝ := max 0 (min (4 / 3 * (q - 1)) (4 / 15 * (4 - q)))

variable {q : ℝ}

theorem cut_in (h : q ≤ 1) : cut q = 1 ∧ drop q = 0 := by
  constructor
  · rw [cut, max_eq_right (show q - 1 ≤ 0 by linarith), max_eq_right (show q - 3 / 2 ≤ 0 by linarith),
      max_eq_right (show q - 4 ≤ 0 by linarith)]
    norm_num
  · rw [drop, min_eq_left (by linarith), max_eq_left (by linarith)]

theorem cut_first (h1 : 1 ≤ q) (h2 : q ≤ 3 / 2) :
    cut q = 1 - 2 / 3 * (q - 1) ^ 2 ∧ drop q = 4 / 3 * (q - 1) := by
  constructor
  · rw [cut, max_eq_left (show 0 ≤ q - 1 by linarith), max_eq_right (show q - 3 / 2 ≤ 0 by linarith),
      max_eq_right (show q - 4 ≤ 0 by linarith)]
    ring
  · rw [drop, min_eq_left (by linarith), max_eq_right (by linarith)]

theorem cut_second (h2 : 3 / 2 ≤ q) (h4 : q ≤ 4) :
    cut q = 2 / 15 * (4 - q) ^ 2 ∧ drop q = 4 / 15 * (4 - q) := by
  constructor
  · rw [cut, max_eq_left (show 0 ≤ q - 1 by linarith), max_eq_left (show 0 ≤ q - 3 / 2 by linarith),
      max_eq_right (show q - 4 ≤ 0 by linarith)]
    ring
  · rw [drop, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem cut_out (h : 4 ≤ q) : cut q = 0 ∧ drop q = 0 := by
  constructor
  · rw [cut, max_eq_left (show 0 ≤ q - 1 by linarith), max_eq_left (show 0 ≤ q - 3 / 2 by linarith),
      max_eq_left (show 0 ≤ q - 4 by linarith)]
    ring
  · rw [drop, min_eq_right (by linarith), max_eq_left (by linarith)]

theorem drop_right (h : 3 / 2 ≤ q) : drop q = max 0 (4 / 15 * (4 - q)) := by
  rw [drop, min_eq_right (by linarith)]

/-- The cutoff lies between zero and one and never increases. -/
theorem cut_bounds (q : ℝ) : 0 ≤ cut q ∧ cut q ≤ 1 ∧ 0 ≤ drop q := by
  refine ⟨?_, ?_, le_max_left _ _⟩
  · rcases le_total q 1 with h | h
    · rw [(cut_in h).1]; norm_num
    rcases le_total q (3 / 2) with h' | h'
    · rw [(cut_first h h').1]; nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
    rcases le_total q 4 with h'' | h''
    · rw [(cut_second h' h'').1]; positivity
    · rw [(cut_out h'').1]
  · rcases le_total q 1 with h | h
    · rw [(cut_in h).1]
    rcases le_total q (3 / 2) with h' | h'
    · rw [(cut_first h h').1]; nlinarith [sq_nonneg (q - 1)]
    rcases le_total q 4 with h'' | h''
    · rw [(cut_second h' h'').1]; nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h'')]
    · rw [(cut_out h'').1]; norm_num

/-- The first factor of the changed gradient. It is at most two. -/
theorem factor_grad (q : ℝ) : cut q + drop q * q ≤ 11 / 6 := by
  rcases le_total q 1 with h | h
  · rw [(cut_in h).1, (cut_in h).2]; norm_num
  rcases le_total q (3 / 2) with h' | h'
  · rw [(cut_first h h').1, (cut_first h h').2]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  rcases le_total q 4 with h'' | h''
  · rw [(cut_second h' h'').1, (cut_second h' h'').2]
    nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h'')]
  · rw [(cut_out h'').1, (cut_out h'').2]; norm_num

/-- The factor in the derivative along the ray from the mode. -/
theorem factor_radial (q : ℝ) : 3 / 2 * cut q + drop q * q ≤ 9 / 4 := by
  rcases le_total q 1 with h | h
  · rw [(cut_in h).1, (cut_in h).2]; norm_num
  rcases le_total q (3 / 2) with h' | h'
  · rw [(cut_first h h').1, (cut_first h h').2]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')]
  rcases le_total q 4 with h'' | h''
  · rw [(cut_second h' h'').1, (cut_second h' h'').2]
    nlinarith [mul_nonneg (sub_nonneg.2 h') (sub_nonneg.2 h'')]
  · rw [(cut_out h'').1, (cut_out h'').2]; norm_num

theorem drop_lip (p q : ℝ) : |drop p - drop q| ≤ 4 / 3 * |p - q| := by
  have h1 : |4 / 3 * (p - 1) - 4 / 3 * (q - 1)| = 4 / 3 * |p - q| := by
    rw [show 4 / 3 * (p - 1) - 4 / 3 * (q - 1) = 4 / 3 * (p - q) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
  have h2 : |4 / 15 * (4 - p) - 4 / 15 * (4 - q)| ≤ 4 / 3 * |p - q| := by
    rw [show 4 / 15 * (4 - p) - 4 / 15 * (4 - q) = -(4 / 15 * (p - q)) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4 / 15)]
    nlinarith [abs_nonneg (p - q)]
  simp only [drop]
  refine (abs_max_sub_max_le_max _ _ _ _).trans
    (max_le ?_ ((abs_min_sub_min_le_max _ _ _ _).trans (max_le h1.le h2)))
  rw [sub_self, abs_zero]; positivity

/-- **The constant of the curvature.** Close to `q` the speed `drop` has a Lipschitz constant `K` such that
the terms with derivatives of the cutoff add up to at most `11`. -/
theorem drop_local (q0 : 0 ≤ q) (q4 : q ≤ 4) :
    ∃ K, 0 ≤ K ∧ (∀ᶠ p in 𝓝 q, |drop p - drop q| ≤ K * |p - q|) ∧
      5 * (drop q * q) + 2 * (K * q ^ 2) ≤ 11 := by
  rcases le_or_gt q (3 / 2) with h | h
  · refine ⟨4 / 3, by norm_num, Eventually.of_forall fun p => drop_lip p q, ?_⟩
    rcases le_total q 1 with h' | h'
    · rw [(cut_in h').2]; nlinarith
    · rw [(cut_first h' h).2]
      nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : 0 ≤ 14 * q + 11)]
  · refine ⟨4 / 15, by norm_num, ?_, ?_⟩
    · filter_upwards [lt_mem_nhds h] with p hp
      rw [drop_right hp.le, drop_right h.le]
      refine (abs_max_sub_max_le_max _ _ _ _).trans
        (max_le (by rw [sub_self, abs_zero]; positivity) (le_of_eq ?_))
      rw [show 4 / 15 * (4 - p) - 4 / 15 * (4 - q) = -(4 / 15 * (p - q)) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 4 / 15)]
    · rw [(cut_second h.le q4).2]; nlinarith [sq_nonneg (q - 10 / 3)]

/-- A function that stays within a multiple of the squared distance of a line is differentiable. -/
theorem hasDerivAt_of_sq {f : ℝ → ℝ} {f' C : ℝ}
    (h : ∀ p, |f p - f q - f' * (p - q)| ≤ C * (p - q) ^ 2) : HasDerivAt f f' q := by
  rw [hasDerivAt_iff_isLittleO]
  have h1 : (fun p => f p - f q - (p - q) • f') =O[𝓝 q] fun p => ‖p - q‖ ^ 2 := by
    refine Asymptotics.IsBigO.of_bound C (Eventually.of_forall fun p => ?_)
    rw [smul_eq_mul, mul_comm (p - q), Real.norm_eq_abs, norm_pow, norm_norm, Real.norm_eq_abs, sq_abs]
    exact h p
  exact h1.trans_isLittleO (Asymptotics.isLittleO_pow_sub_sub q one_lt_two)

theorem hasDerivAt_pos_sq (a q : ℝ) :
    HasDerivAt (fun p => max (p - a) 0 ^ 2) (2 * max (q - a) 0) q := by
  refine hasDerivAt_of_sq (C := 1) fun p => ?_
  rw [abs_le]
  rcases le_total p a with hp | hp <;> rcases le_total q a with hq | hq
  · rw [max_eq_right (show p - a ≤ 0 by linarith), max_eq_right (show q - a ≤ 0 by linarith)]
    constructor <;> nlinarith [sq_nonneg (p - q)]
  · rw [max_eq_right (show p - a ≤ 0 by linarith), max_eq_left (show 0 ≤ q - a by linarith)]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hq), sq_nonneg (a - p), sq_nonneg (q - a)]
  · rw [max_eq_left (show 0 ≤ p - a by linarith), max_eq_right (show q - a ≤ 0 by linarith)]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.2 hp) (sub_nonneg.2 hq), sq_nonneg (a - q), sq_nonneg (p - a),
      sq_nonneg (p - q)]
  · rw [max_eq_left (show 0 ≤ p - a by linarith), max_eq_left (show 0 ≤ q - a by linarith)]
    constructor <;> nlinarith [sq_nonneg (p - q)]

theorem drop_eq (q : ℝ) :
    drop q = 4 / 3 * max (q - 1) 0 - 8 / 5 * max (q - 3 / 2) 0 + 4 / 15 * max (q - 4) 0 := by
  rcases le_total q 1 with h | h
  · rw [(cut_in h).2, max_eq_right (show q - 1 ≤ 0 by linarith), max_eq_right (show q - 3 / 2 ≤ 0 by linarith),
      max_eq_right (show q - 4 ≤ 0 by linarith)]
    norm_num
  rcases le_total q (3 / 2) with h' | h'
  · rw [(cut_first h h').2, max_eq_left (show 0 ≤ q - 1 by linarith),
      max_eq_right (show q - 3 / 2 ≤ 0 by linarith), max_eq_right (show q - 4 ≤ 0 by linarith)]
    ring
  rcases le_total q 4 with h'' | h''
  · rw [(cut_second h' h'').2, max_eq_left (show 0 ≤ q - 1 by linarith),
      max_eq_left (show 0 ≤ q - 3 / 2 by linarith), max_eq_right (show q - 4 ≤ 0 by linarith)]
    ring
  · rw [(cut_out h'').2, max_eq_left (show 0 ≤ q - 1 by linarith),
      max_eq_left (show 0 ≤ q - 3 / 2 by linarith), max_eq_left (show 0 ≤ q - 4 by linarith)]
    ring

/-- The cutoff is differentiable, and its derivative is minus `drop`. -/
theorem hasDerivAt_cut (q : ℝ) : HasDerivAt cut (-drop q) q := by
  have h := ((((hasDerivAt_pos_sq 1 q).const_mul (2 / 3)).const_sub 1).fun_add
    ((hasDerivAt_pos_sq (3 / 2) q).const_mul (4 / 5))).fun_sub ((hasDerivAt_pos_sq 4 q).const_mul (2 / 15))
  exact h.congr_deriv (by rw [drop_eq]; ring)

@[fun_prop] theorem continuous_cut : Continuous cut :=
  continuous_iff_continuousAt.2 fun q => (hasDerivAt_cut q).continuousAt

@[fun_prop] theorem continuous_drop : Continuous drop := by unfold drop; fun_prop

/-- **Right slopes of the changed derivative along a line.** The function in the conclusion is the derivative
of the changed function along a line, where `e` is the difference to the quadratic function and `b + a * z` is the derivative of the latter.
The bound is the one that the product rule gives if every function has two derivatives. -/
theorem slope_lt {q q₁ e e₁ : ℝ → ℝ} {t q₂ a A K b r : ℝ} (dq : HasDerivAt q (q₁ t) t)
    (dq₁ : HasDerivAt q₁ q₂ t) (de : HasDerivAt e (e₁ t) t)
    (one : ∀ᶠ z in 𝓝[>] t, e₁ z - e₁ t ≤ (A - a) * (z - t))
    (lip : ∀ᶠ p in 𝓝 (q t), |drop p - drop (q t)| ≤ K * |p - q t|)
    (hr : max A a - drop (q t) * (2 * (q₁ t * e₁ t) + q₂ * e t) + K * (q₁ t ^ 2 * |e t|) < r) :
    ∀ᶠ z in 𝓝[>] t,
      slope (fun z => b + a * z + (cut (q z) * e₁ z - drop (q z) * (q₁ z * e z))) t z < r := by
  have hk : HasDerivAt (fun z => q₁ z * e z) (q₂ * e t + q₁ t * e₁ t) t := dq₁.fun_mul de
  have hc : HasDerivAt (fun z => cut (q z)) (-drop (q t) * q₁ t) t := (hasDerivAt_cut (q t)).comp t dq
  have s1 := (hasDerivAt_iff_tendsto_slope_left_right.1 hc).2
  have s2 := (hasDerivAt_iff_tendsto_slope_left_right.1 hk).2
  have s3 := (hasDerivAt_iff_tendsto_slope_left_right.1 dq).2
  have s4 : Tendsto (fun z => q₁ z * e z) (𝓝[>] t) (𝓝 (q₁ t * e t)) :=
    hk.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have lim := ((tendsto_const_nhds (x := max A a)).add (s1.mul_const (e₁ t))).sub (s2.const_mul (drop (q t)))
    |>.add ((s3.abs.mul s4.abs).const_mul K)
  have eq : |q₁ t| * |q₁ t * e t| = q₁ t ^ 2 * |e t| := by rw [abs_mul, ← mul_assoc, ← sq, sq_abs]
  rw [eq] at lim
  have low : max A a + -drop (q t) * q₁ t * e₁ t - drop (q t) * (q₂ * e t + q₁ t * e₁ t) + K * (q₁ t ^ 2 * |e t|) < r := by
    linarith
  filter_upwards [(tendsto_order.1 lim).2 r low, one,
    (dq.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually lip, self_mem_nhdsWithin] with z h1 h2 h3 h4
  have zt : 0 < z - t := sub_pos.2 h4
  refine lt_of_le_of_lt ?_ h1
  have e1 : (max A a + slope (fun z => cut (q z)) t z * e₁ t - drop (q t) * slope (fun z => q₁ z * e z) t z
      + K * (|slope q t z| * |q₁ z * e z|)) * (z - t) = max A a * (z - t) + (cut (q z) - cut (q t)) * e₁ t
      - drop (q t) * (q₁ z * e z - q₁ t * e t) + K * |q z - q t| * |q₁ z * e z| := by
    rw [slope_def_field, slope_def_field, slope_def_field, abs_div, abs_of_pos zt]
    field_simp
  rw [slope_def_field, div_le_iff₀ zt, e1]
  obtain ⟨c0, c1, -⟩ := cut_bounds (q z)
  have p1 : cut (q z) * (e₁ z - e₁ t) ≤ cut (q z) * ((A - a) * (z - t)) := mul_le_mul_of_nonneg_left h2 c0
  have p2 : (a + cut (q z) * (A - a)) * (z - t) ≤ max A a * (z - t) := by
    refine mul_le_mul_of_nonneg_right ?_ zt.le
    nlinarith [mul_le_mul_of_nonneg_left (le_max_left A a) c0, mul_le_mul_of_nonneg_left (le_max_right A a) (sub_nonneg.2 c1)]
  have p3 : -((drop (q z) - drop (q t)) * (q₁ z * e z)) ≤ K * |q z - q t| * |q₁ z * e z| := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
  linarith

/-- A continuous function whose right slopes are at most `A` in the limit grows at most at the rate `A`. -/
theorem le_of_slopes {f : ℝ → ℝ} (cf : Continuous f) {A : ℝ}
    (h : ∀ t r, A < r → ∀ᶠ z in 𝓝[>] t, slope f t z < r) {t : ℝ} (t0 : 0 ≤ t) : f t ≤ f 0 + A * t := by
  have B : ∀ x, HasDerivAt (fun x => f 0 + A * x) A x := fun x =>
    (((hasDerivAt_id' x).const_mul A).const_add (f 0)).congr_deriv (mul_one A)
  exact image_le_of_liminf_slope_right_le_deriv_boundary (f := f) (a := 0) (b := t)
    (B := fun x => f 0 + A * x) (B' := fun _ => A) cf.continuousOn (by simp)
    (fun x _ => (B x).continuousAt.continuousWithinAt) (fun x _ => (B x).hasDerivWithinAt)
    (fun x _ r hr => (h x r hr).frequently) (right_mem_Icc.2 t0)

/-- If the derivative grows at most at the rate `A`, the function stays below its parabola. -/
theorem le_of_deriv_le {φ g : ℝ → ℝ} {A : ℝ} (d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (g t) t)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ g 0 + A * t) : φ 1 ≤ φ 0 + g 0 + A / 2 := by
  have B : ∀ x, HasDerivAt (fun x => φ 0 + g 0 * x + A / 2 * (x * x)) (g 0 + A * x) x := fun x =>
    ((((hasDerivAt_id' x).const_mul (g 0)).const_add (φ 0)).fun_add
      (((hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)).const_mul (A / 2))).congr_deriv (by ring)
  have key : φ 1 ≤ φ 0 + g 0 * 1 + A / 2 * (1 * 1) :=
    image_le_of_deriv_right_le_deriv_boundary (f := φ) (f' := g) (a := 0) (b := 1)
      (B := fun x => φ 0 + g 0 * x + A / 2 * (x * x)) (B' := fun x => g 0 + A * x)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (by simp)
      (fun x _ => (B x).continuousAt.continuousWithinAt) (fun x _ => (B x).hasDerivWithinAt)
      (fun x hx => h x (Ico_subset_Icc_self hx)) (right_mem_Icc.2 zero_le_one)
  linarith

end RTS.NearMode
