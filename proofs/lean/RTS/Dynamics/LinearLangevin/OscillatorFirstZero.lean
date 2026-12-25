import RTS.Basics.Analysis.ClosedFormInequalities

/-!
# The first zero of the damped oscillator (paper: `prop:damping`(iii))

With friction `γ = 2 sin α` the autocorrelation of `x₁` is `e^{-ϑ sin α} cos (ϑ cos α - α) / cos α`.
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

end RTS.FirstZero
