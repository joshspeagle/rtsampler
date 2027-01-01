import RTS.Basics.Analysis.ClosedFormInequalities

/-!
# The first zero of the damped oscillator (paper: `prop:damping`(iii))

With friction `γ = 2 sin α` the autocorrelation of `x₁` is `e^{-ϑ sin α} cos (ϑ cos α - α) / cos α`.

* `first_zero`, `zero_strictMono`, `crossover`, `beats_iff`: the first zero `z`, and where it is below `2`.
* `before`, `before_fails`: if `e^{z sin α} ≤ 2 z`, the autocorrelation at every time `t < z` is above `(z - t)/(z + t)`, and
  otherwise it is below this number at some time `t < z`. The supplement of the ray tracer paper uses this for the best time
  between full refreshes (`prop:s-full-refreshes`(iv)).
-/

open Real Set Filter Topology

namespace RTS.FirstZero

/-- Autocorrelation of the damped oscillator with friction `2 sin α`. -/
noncomputable def C (α ϑ : ℝ) : ℝ := exp (-(ϑ * sin α)) * cos (ϑ * cos α - α) / cos α

/-- Its derivative. -/
noncomputable def C' (α ϑ : ℝ) : ℝ := -(exp (-(ϑ * sin α)) * sin (ϑ * cos α) / cos α)

theorem hasDerivAt_C {α : ℝ} (hα : cos α ≠ 0) (ϑ : ℝ) : HasDerivAt (C α) (C' α ϑ) ϑ := by
  have h1 : HasDerivAt (fun ϑ => exp (-(ϑ * sin α))) (exp (-(ϑ * sin α)) * -(1 * sin α)) ϑ :=
    ((hasDerivAt_id' ϑ).mul_const (sin α)).fun_neg.exp
  have h2 : HasDerivAt (fun ϑ => cos (ϑ * cos α - α)) (-sin (ϑ * cos α - α) * (1 * cos α)) ϑ :=
    (((hasDerivAt_id' ϑ).mul_const (cos α)).sub_const α).cos
  refine ((h1.mul h2).div_const (cos α)).congr_deriv ?_
  have h3 : sin (ϑ * cos α) = sin (ϑ * cos α - α) * cos α + cos (ϑ * cos α - α) * sin α := by
    rw [← sin_add, sub_add_cancel]
  rw [C', h3]; field_simp; ring

theorem hasDerivAt_C' {α : ℝ} (hα : cos α ≠ 0) (ϑ : ℝ) :
    HasDerivAt (C' α) (-(2 * sin α * C' α ϑ) - C α ϑ) ϑ := by
  have h1 : HasDerivAt (fun ϑ => exp (-(ϑ * sin α))) (exp (-(ϑ * sin α)) * -(1 * sin α)) ϑ :=
    ((hasDerivAt_id' ϑ).mul_const (sin α)).fun_neg.exp
  have h2 : HasDerivAt (fun ϑ => sin (ϑ * cos α)) (cos (ϑ * cos α) * (1 * cos α)) ϑ :=
    ((hasDerivAt_id' ϑ).mul_const (cos α)).sin
  refine ((h1.mul h2).div_const (cos α)).fun_neg.congr_deriv ?_
  have h3 : cos (ϑ * cos α - α) = cos (ϑ * cos α) * cos α + sin (ϑ * cos α) * sin α := cos_sub _ _
  rw [C', C, h3]; field_simp; ring

/-- `C` solves the noise-free equation `C'' + γ C' + C = 0` with `C 0 = 1`, `C' 0 = 0`. -/
theorem initial {α : ℝ} (hα : cos α ≠ 0) : C α 0 = 1 ∧ C' α 0 = 0 := by
  constructor
  · simp [C, hα]
  · simp [C']

/-- The first zero. -/
noncomputable def zero (α : ℝ) : ℝ := (π / 2 + α) / cos α

variable {α : ℝ}

theorem cos_pos' (h0 : 0 ≤ α) (h1 : α < π / 2) : 0 < cos α :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h1⟩

/-- `C` is positive before `zero α` and vanishes there. -/
theorem first_zero (h0 : 0 ≤ α) (h1 : α < π / 2) :
    C α (zero α) = 0 ∧ ∀ ϑ, 0 ≤ ϑ → ϑ < zero α → 0 < C α ϑ := by
  have hc := cos_pos' h0 h1
  constructor
  · have : zero α * cos α - α = π / 2 := by rw [zero]; field_simp; ring
    rw [C, this, cos_pi_div_two]; simp
  · intro ϑ hϑ hz
    rw [zero, lt_div_iff₀ hc] at hz
    have : 0 < cos (ϑ * cos α - α) :=
      cos_pos_of_mem_Ioo ⟨by nlinarith [mul_nonneg hϑ hc.le], by linarith⟩
    rw [C]; positivity

theorem zero_strictMono : StrictMonoOn zero (Ico 0 (π / 2)) := by
  intro a ha b hb hab
  have h1 := cos_pos' ha.1 ha.2
  have h2 := cos_pos' hb.1 hb.2
  have h3 : cos b < cos a := cos_lt_cos_of_nonneg_of_le_pi_div_two ha.1 hb.2.le hab
  have p1 : 0 < π / 2 + a := by linarith [ha.1, pi_pos]
  have p2 : (π / 2 + a) * cos b < (π / 2 + a) * cos a := mul_lt_mul_of_pos_left h3 p1
  have p3 : (π / 2 + a) * cos a < (π / 2 + b) * cos a := mul_lt_mul_of_pos_right (by linarith) h1
  rw [zero, zero, div_lt_div_iff₀ h1 h2]
  exact p2.trans p3

/-- `prop:damping`(iii): there is exactly one friction `γ_c = 2 sin α_c` in `(0, 2)` whose first
zero is `2`, and the first zero is below `2` exactly for smaller frictions. -/
theorem crossover : ∃! a : ℝ, a ∈ Ioo 0 (π / 2) ∧ zero a = 2 := by
  have cont : ContinuousOn zero (Icc 0 1) := by
    have c1 : ContinuousOn (fun a : ℝ => π / 2 + a) (Icc 0 1) :=
      (continuous_const.add continuous_id).continuousOn
    have c2 : ContinuousOn (fun a : ℝ => cos a) (Icc 0 1) := continuous_cos.continuousOn
    refine ContinuousOn.congr (f := fun a : ℝ => (π / 2 + a) / cos a) (c1.div c2 ?_) fun x _ => rfl
    rintro x ⟨hx0, hx1⟩
    have h2 : x < π / 2 := by linarith [pi_gt_three]
    exact (cos_pos' hx0 h2).ne'
  have lo : zero 0 ≤ 2 := by simp [zero]; linarith [pi_le_four]
  have hi : 2 ≤ zero 1 := by
    have hc := cos_pos' zero_le_one (by linarith [pi_gt_three])
    rw [zero, le_div_iff₀ hc]
    nlinarith [cos_le_one 1, pi_gt_three]
  obtain ⟨a, ha, e⟩ := intermediate_value_Icc zero_le_one cont ⟨lo, hi⟩
  have a0 : 0 < a := by
    rcases ha.1.eq_or_lt with h | h
    · rw [← h] at e; simp [zero] at e; linarith [pi_lt_d2]
    · exact h
  have a1 : a < π / 2 := by linarith [ha.2, pi_gt_three]
  refine ⟨a, ⟨⟨a0, a1⟩, e⟩, fun b ⟨hb, e'⟩ => ?_⟩
  exact zero_strictMono.injOn ⟨hb.1.le, hb.2⟩ ⟨a0.le, a1⟩ (e'.trans e.symm)

/-- `prop:damping`(iii): the cost `½ ϑ₀ σ₁²/γₙ` of refreshing at the first zero is below the cost
`σ₁²/γₙ` of a partial refresh exactly when `γₙ < γ_c`. -/
theorem beats_iff {a : ℝ} (ha : a ∈ Ioo 0 (π / 2)) (h2 : zero a = 2) (h0 : 0 < α) (h1 : α < π / 2)
    {s : ℝ} (hs : 0 < s) :
    1 / 2 * zero α * s / (2 * sin α) < s / (2 * sin α) ↔ 2 * sin α < 2 * sin a := by
  have hsin : 0 < sin α := sin_pos_of_pos_of_lt_pi h0 (by linarith)
  rw [div_lt_div_iff_of_pos_right (by linarith)]
  have e1 : zero α < 2 ↔ α < a := by
    rw [← h2]; exact zero_strictMono.lt_iff_lt ⟨h0.le, h1⟩ ⟨ha.1.le, ha.2⟩
  have e2 : sin α < sin a ↔ α < a :=
    strictMonoOn_sin.lt_iff_lt ⟨by linarith, h1.le⟩ ⟨by linarith [ha.1], ha.2.le⟩
  constructor
  · intro h; have : zero α < 2 := by nlinarith
    linarith [e2.mpr (e1.mp this)]
  · intro h; have := e1.mpr (e2.mp (by linarith)); nlinarith

/-! ### The correlation shortly before the first zero -/

/-- The logarithm of `sin x / x` is strictly concave, because its second derivative is `1/x² - 1/sin² x`. -/
theorem log_sinc_concave : StrictConcaveOn ℝ (Ico 0 π) fun x => log (sinc x) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ico 0 π) (fun x hx => ?_) fun x hx => ?_
  · have := sinc_pos (abs_lt.mpr ⟨by linarith [hx.1, pi_pos], hx.2⟩)
    exact (continuous_sinc.continuousAt.log this.ne').continuousWithinAt
  rw [interior_Ico] at hx
  have d : ∀ y ∈ Ioo 0 π, deriv (fun x => log (sinc x)) y = cos y / sin y - y⁻¹ := fun y hy => by
    have e : (fun x => log (sinc x)) =ᶠ[𝓝 y] fun x => log (sin x) - log x := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with x hx
      rw [sinc_of_ne_zero hx.1.ne', log_div (sin_pos_of_mem_Ioo hx).ne' hx.1.ne']
    rw [e.deriv_eq]
    exact (((hasDerivAt_sin y).log (sin_pos_of_mem_Ioo hy).ne').sub (hasDerivAt_log hy.1.ne')).deriv
  have s0 := sin_pos_of_mem_Ioo hx
  rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply,
    (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hx.1 hx.2) d).deriv_eq,
    (((hasDerivAt_cos x).fun_div (hasDerivAt_sin x) s0.ne').fun_sub (hasDerivAt_inv hx.1.ne')).deriv]
  have l : (x ^ 2)⁻¹ < (sin x ^ 2)⁻¹ := by gcongr; exact sin_lt hx.1
  have e : (-sin x * sin x - cos x * cos x) / sin x ^ 2 = -(sin x ^ 2)⁻¹ := by
    field_simp; linarith [sin_sq_add_cos_sq x]
  rw [e]; linarith

/-- Before the first zero `z` the numbers `(z + t) 𝒞(t) - (z - t)` and `(z + t) sinc((z - t) cos α) - e^{t sin α}` have the same
sign. -/
theorem gap_eq (hc : 0 < cos α) (t : ℝ) {z : ℝ} (hz : z = zero α) :
    (z + t) * C α t - (z - t) =
      (z - t) * exp (-(t * sin α)) * ((z + t) * sinc ((z - t) * cos α) - exp (t * sin α)) := by
  have e : t * cos α - α = π / 2 - (z - t) * cos α := by rw [hz, zero]; field_simp; ring
  have k : C α t = (z - t) * exp (-(t * sin α)) * sinc ((z - t) * cos α) := by
    rw [C, e, cos_pi_div_two_sub]
    rcases eq_or_ne (z - t) 0 with h | h
    · simp [h]
    · rw [sinc_of_ne_zero (mul_ne_zero h hc.ne')]; field_simp
  have u : exp (-(t * sin α)) * exp (t * sin α) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  rw [k]; linear_combination (z - t) * u

/-- **Before the first zero** `z` of the correlation we have `𝒞(t) > (z - t)/(z + t)`, if `e^{z sin α} ≤ 2 z`. -/
theorem before (h0 : 0 ≤ α) (h1 : α < π / 2) {z t : ℝ} (ez : z = zero α) (hz : exp (z * sin α) ≤ 2 * z)
    (t0 : 0 < t) (t1 : t < z) : z - t < (z + t) * C α t := by
  have hc := cos_pos' h0 h1
  have z0 : 0 < z := t0.trans t1
  have y : z * cos α = π / 2 + α := by rw [ez, zero]; field_simp
  -- `z - t = l z`, and `l` is the weight in the concavity
  obtain ⟨l, el⟩ : ∃ l, l = (z - t) / z := ⟨_, rfl⟩
  have lz : l * z = z - t := by rw [el]; field_simp
  have l0 : 0 < l := by rw [el]; exact div_pos (by linarith) z0
  have l1 : 0 < 1 - l := by nlinarith
  have a := log_sinc_concave.2 ⟨le_rfl, pi_pos⟩ (⟨by positivity, by linarith⟩ : z * cos α ∈ Ico 0 π) (by positivity)
    l1 l0 (by ring)
  have b := strictConcaveOn_log_Ioi.concaveOn.2 (mem_Ioi.mpr (by positivity : 0 < 2 * z)) (mem_Ioi.mpr z0) l1.le l0.le
    (by ring)
  have c := mul_le_mul_of_nonneg_left ((le_log_iff_exp_le (by positivity)).mpr hz) l1.le
  have e : log (sinc (z * cos α)) = -log z := by
    rw [sinc_of_ne_zero (by positivity), y, add_comm, sin_add_pi_div_two, add_comm, ← y, ← log_inv]; congr 1; field_simp
  have w : l * (z * cos α) = (z - t) * cos α := by rw [← mul_assoc, lz]
  simp only [smul_eq_mul, mul_zero, zero_add, sinc_zero, log_one, e, w] at a b
  rw [show (1 - l) * (2 * z) + l * z = z + t by linarith] at b
  rw [show (1 - l) * (z * sin α) = t * sin α by linear_combination (-sin α) * lz] at c
  have s : 0 < sinc ((z - t) * cos α) :=
    sinc_pos (abs_lt.mpr ⟨by nlinarith [pi_pos], by nlinarith [mul_pos t0 hc]⟩)
  have m : exp (t * sin α) < (z + t) * sinc ((z - t) * cos α) := by
    rw [← lt_log_iff_exp_lt (by positivity), log_mul (by positivity) s.ne']; linarith
  have := mul_pos (mul_pos (sub_pos.mpr t1) (exp_pos (-(t * sin α)))) (sub_pos.mpr m)
  linarith [gap_eq hc t ez]

/-- If `2 z < e^{z sin α}`, the inequality fails shortly before the first zero. -/
theorem before_fails (h0 : 0 ≤ α) (h1 : α < π / 2) {z : ℝ} (ez : z = zero α) (hz : 2 * z < exp (z * sin α)) :
    ∃ t, 0 < t ∧ t < z ∧ (z + t) * C α t < z - t := by
  have hc := cos_pos' h0 h1
  have z0 : 0 < z := by rw [ez, zero]; positivity
  have cont : Continuous fun t => (z + t) * sinc ((z - t) * cos α) - exp (t * sin α) := by
    have := continuous_sinc; fun_prop
  have n : ∀ᶠ t in 𝓝[<] z, (z + t) * sinc ((z - t) * cos α) - exp (t * sin α) < 0 :=
    ((cont.tendsto z).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simp; linarith)
  obtain ⟨t, m, t0, t1⟩ := (n.and (Ioo_mem_nhdsLT z0)).exists
  have := mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr t1) (exp_pos (-(t * sin α)))) m
  exact ⟨t, t0, t1, by linarith [gap_eq hc t ez]⟩

end RTS.FirstZero
