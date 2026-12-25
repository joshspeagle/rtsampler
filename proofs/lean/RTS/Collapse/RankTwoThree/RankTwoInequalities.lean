import RTS.Collapse.RankTwoThree.RankThreeInequality

/-!
# Real inequalities for noise of rank two, weak noise and a small data score (paper: `res:collapse-two`)

In units of `γ_𝓜`, with `ε = γ_𝓜 / ω`, `p = c u·s_data / γ_𝓜`, `b = |P_{V^⊥} u|²`, `η = ω² |y|²`, `ξ = ω u·y` and `w = e^{-η/2}`, the generator maps the
test function to `gp` at `α = w² b / R`, `T = w (b - η) / R`, `h = (w² b - (1 - w²)) / R`, `g = w ξ / R`. `gp_lower`: for `δ = 0` the value is
at least `w (b + η) / 100` if `|p| ≤ 1/25` and `ε ≤ 1/10`.
-/

open Real Filter Topology

namespace RTS.RankTwoReal

/-- The noise terms of the generator on `g`, divided by `g`. -/
def x1 (p a α : ℝ) : ℝ := -(p + 2 - 2 * a) + 2 * α * (p + 2 - 3 * a) + 8 * a * α ^ 2 - 4 * a * α

/-- The noise terms of the generator on `h`, divided by `h - 1`. -/
def x2 (p a α : ℝ) : ℝ := 2 * α * (p + 2 - 3 * a) + 8 * a * α ^ 2

/-- The value of the generator on the test function in units of `γ`. -/
noncomputable def gp (p ε b α T h g w ν : ℝ) : ℝ :=
  2 * α * (p + 2 - 3 * (1 - b) + 2 * (1 - b) * α) - (T + ε * g * x1 p (1 - b) α) -
    1 / 2 * (T * h - 4 * w * g ^ 2 + ε * g * (h * x1 p (1 - b) α + x2 p (1 - b) α * (h - 1) +
      4 * (1 - b) * α * (2 * α - 1) * (h - 1))) + ν * (p + 2 - 3 * (1 - b) + 2 * (1 - b) * ν)

theorem continuous_gp : Continuous fun v : Fin 9 → ℝ => gp (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) := by
  unfold gp x1 x2; fun_prop

/-- The value is bounded if all its arguments lie in `[-1, 1]`. -/
theorem gp_bound : ∃ D, 0 ≤ D ∧ ∀ v : Fin 9 → ℝ, (∀ i, |v i| ≤ 1) →
    |gp (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)| ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := fun _ : Fin 9 => (-1 : ℝ)) (b := fun _ => 1)).exists_bound_of_continuousOn
    continuous_gp.continuousOn
  refine ⟨|D|, abs_nonneg _, fun v hv => (hD v ⟨fun i => (abs_le.mp (hv i)).1, fun i => (abs_le.mp (hv i)).2⟩).trans (le_abs_self D)⟩

/-! ### The weight -/

/-- `t + t² / 2 ≤ x` for `t = 1 - e^{-x}`. -/
theorem log_low {x : ℝ} (hx : 0 ≤ x) : (1 - exp (-x)) + (1 - exp (-x)) ^ 2 / 2 ≤ x := by
  have d : ∀ y : ℝ, HasDerivAt (fun y : ℝ => y - ((1 - exp (-y)) + (1 - exp (-y)) ^ 2 / 2)) ((1 - exp (-y)) ^ 2) y := fun y => by
    have h1 : HasDerivAt (fun y : ℝ => 1 - exp (-y)) (exp (-y)) y :=
      ((hasDerivAt_neg y).exp.const_sub 1).congr_deriv (by ring)
    refine ((hasDerivAt_id y).fun_sub (h1.fun_add ((h1.fun_pow 2).div_const 2))).congr_deriv ?_
    push_cast; ring
  have m : Monotone fun y : ℝ => y - ((1 - exp (-y)) + (1 - exp (-y)) ^ 2 / 2) :=
    monotone_of_deriv_nonneg (fun y => (d y).differentiableAt) fun y => by rw [(d y).deriv]; positivity
  have := m hx
  simp only [neg_zero, exp_zero, sub_self] at this
  linarith

/-- `w η ≤ 1 - w²` for `w = e^{-η/2}`. -/
theorem weight_eta {η : ℝ} (hη : 0 ≤ η) : exp (-(η / 2)) * η ≤ 1 - exp (-(η / 2)) ^ 2 := by
  have h1 : η / 2 ≤ sinh (η / 2) := self_le_sinh_iff.mpr (by positivity)
  rw [sinh_eq] at h1
  have h2 : exp (-(η / 2)) * exp (η / 2) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h3 := mul_le_mul_of_nonneg_left h1 (exp_pos (-(η / 2))).le
  nlinarith

/-! ### The main inequality -/

/-- The polynomial inequality behind `gp_lower`. -/
theorem core {t b η : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) (h : 2 * t + t ^ 2 ≤ η) :
    1 / 4 * (b + η) * ((1 - (1 - t) ^ 2) + (1 - t) ^ 2 * b) ≤
      2 * (1 - t) * b * ((1 - (1 - t) ^ 2) * (3 * b - 1) + (1 - t) ^ 2 * b * (1 + b)) -
        (b - η) * (1 / 2 * (1 - (1 - t) ^ 2) + 3 / 2 * ((1 - t) ^ 2 * b)) + 2 * (1 - t) ^ 2 * b * η := by
  obtain ⟨s, hs⟩ : ∃ s, s = 1 - t := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 1 - b := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by linarith
  have d0 : 0 ≤ d := by linarith
  -- the inequality is increasing in `η`
  have h1 : 0 ≤ (1 / 4 * (t * (1 + s)) + 13 / 4 * (s ^ 2 * b)) * (η - (2 * t + t ^ 2)) :=
    mul_nonneg (by positivity) (by linarith)
  -- the value at `η = 2 t + t²`
  have h2 : 0 ≤ (1/4) * s ^ 4 * b ^ 2 * d + (9/4) * s ^ 4 * b ^ 3 + t * s ^ 3 * b * d ^ 2 + (25/2) * t * s ^ 3 * b ^ 2 * d +
      (27/2) * t * s ^ 3 * b ^ 3 + t ^ 2 * s ^ 2 * d ^ 3 + 3 * t ^ 2 * s ^ 2 * b * d ^ 2 + (77/4) * t ^ 2 * s ^ 2 * b ^ 2 * d +
      (69/4) * t ^ 2 * s ^ 2 * b ^ 3 + 2 * t ^ 3 * s * d ^ 3 + t ^ 3 * s * b * d ^ 2 + 2 * t ^ 3 * s * b ^ 2 * d +
      3 * t ^ 3 * s * b ^ 3 + (3/4) * t ^ 4 * d ^ 3 + (3/2) * t ^ 4 * b * d ^ 2 + (3/4) * t ^ 4 * b ^ 2 * d := by positivity
  rw [hs] at h1
  rw [hs, hd] at h2
  linarith

/-- The noise terms of the two cross terms. -/
theorem bracket {p a α : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (α0 : 0 ≤ α) (α1 : α ≤ 1) (hp : |p| ≤ 1 / 25) :
    |x1 p a α * (1 / 2 + α) + x2 p a α * (α - 1) + 4 * a * α * (2 * α - 1) * (α - 1)| ≤ 153 / 50 := by
  obtain ⟨p0, p1⟩ := abs_le.mp hp
  have e : x1 p a α * (1 / 2 + α) + x2 p a α * (α - 1) + 4 * a * α * (2 * α - 1) * (α - 1) =
      a * (24 * α ^ 3 - 24 * α ^ 2 + 3 * α) + (1 - a) * (8 * α ^ 2 - 4 * α - 1) + p * (4 * α ^ 2 - 2 * α - 1 / 2) := by
    rw [x1, x2]; ring
  have u1 : 24 * α ^ 3 - 24 * α ^ 2 + 3 * α ≤ 3 := by nlinarith [mul_nonneg (sq_nonneg α) (sub_nonneg.mpr α1)]
  have u2 : -3 ≤ 24 * α ^ 3 - 24 * α ^ 2 + 3 * α := by nlinarith [mul_nonneg α0 (sq_nonneg (3 * α - 2)), sq_nonneg (3 * α - 2)]
  have u3 : 8 * α ^ 2 - 4 * α - 1 ≤ 3 := by nlinarith
  have u4 : -3 ≤ 8 * α ^ 2 - 4 * α - 1 := by nlinarith [sq_nonneg (4 * α - 1)]
  have u5 : |4 * α ^ 2 - 2 * α - 1 / 2| ≤ 3 / 2 := abs_le.mpr ⟨by nlinarith [sq_nonneg (4 * α - 1)], by nlinarith⟩
  have u6 : |p * (4 * α ^ 2 - 2 * α - 1 / 2)| ≤ 1 / 25 * (3 / 2) := by
    rw [abs_mul]; exact mul_le_mul hp u5 (abs_nonneg _) (by norm_num)
  obtain ⟨v1, v2⟩ := abs_le.mp u6
  rw [e]
  refine abs_le.mpr ⟨?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left u2 a0
    have := mul_le_mul_of_nonneg_left u4 (sub_nonneg.mpr a1)
    linarith
  · have := mul_le_mul_of_nonneg_left u1 a0
    have := mul_le_mul_of_nonneg_left u3 (sub_nonneg.mpr a1)
    linarith

/-- **The lower bound for the generator, at `δ = 0`.** -/
theorem gp_lower {p ε b η ξ w R ν : ℝ} (hw : w = exp (-(η / 2))) (η0 : 0 ≤ η) (b0 : 0 ≤ b) (b1 : b ≤ 1) (hξ : ξ ^ 2 ≤ b * η)
    (hp : |p| ≤ 1 / 25) (ε0 : 0 ≤ ε) (ε1 : ε ≤ 1 / 10) (hR : R = (1 - w ^ 2) + w ^ 2 * b) (R0 : 0 < R)
    (hν : b * η - ξ ^ 2 = 0 ∧ ν = 0 ∨ ν = 1) :
    w * (b + η) / 100 ≤ gp p ε b (w ^ 2 * b / R) (w * (b - η) / R) ((w ^ 2 * b - (1 - w ^ 2)) / R) (w * ξ / R) w ν := by
  have w0 : 0 < w := by rw [hw]; exact exp_pos _
  have w1 : w ≤ 1 := by rw [hw, exp_le_one_iff]; linarith
  have we : w * η ≤ 1 - w ^ 2 := by rw [hw]; exact weight_eta η0
  have lo : 2 * (1 - w) + (1 - w) ^ 2 ≤ η := by
    have := log_low (x := η / 2) (by positivity)
    rw [← hw] at this
    linarith
  obtain ⟨p0, p1⟩ := abs_le.mp hp
  have w2 : 0 ≤ 1 - w ^ 2 := by nlinarith
  have A0 : 0 ≤ w ^ 2 * b := by positivity
  have R1 : R ≤ 1 := by rw [hR]; nlinarith [mul_nonneg (sq_nonneg w) (sub_nonneg.mpr b1)]
  obtain ⟨α, hα⟩ : ∃ α, α = w ^ 2 * b / R := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = w * (b + η) / R := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = w * ξ / R := ⟨_, rfl⟩
  have α0 : 0 ≤ α := by rw [hα]; positivity
  have α1 : α ≤ 1 := by rw [hα, div_le_one R0, hR]; linarith
  have Z0 : 0 ≤ Z := by rw [hZ]; positivity
  have eh : (w ^ 2 * b - (1 - w ^ 2)) / R = 2 * α - 1 := by
    rw [hα, div_eq_iff R0.ne', sub_mul, mul_assoc, div_mul_cancel₀ _ R0.ne', hR]; ring
  -- the main terms
  have M : 1 / 4 * Z ≤ 2 * α * (-1 + 3 * b + 2 * (1 - b) * α) - w * (b - η) / R * (1 / 2 + α) + 2 * (w ^ 3 * (b * η)) / R ^ 2 := by
    have h := core (t := 1 - w) (by linarith) (by linarith) b0 b1 lo
    rw [sub_sub_cancel] at h
    have h' := mul_le_mul_of_nonneg_left h w0.le
    have e : 2 * α * (-1 + 3 * b + 2 * (1 - b) * α) - w * (b - η) / R * (1 / 2 + α) + 2 * (w ^ 3 * (b * η)) / R ^ 2 =
        (2 * (w ^ 2 * b) * (R * (-1 + 3 * b) + 2 * (1 - b) * (w ^ 2 * b)) - w * (b - η) * (1 / 2 * R + w ^ 2 * b) +
          2 * (w ^ 3 * (b * η))) / R ^ 2 := by rw [hα]; field_simp
    have e' : 1 / 4 * Z = (w * (1 / 4 * (b + η) * R)) / R ^ 2 := by rw [hZ]; field_simp
    rw [e, e']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [hR]
    linarith
  -- the angular momentum
  have A : 2 * (w ^ 3 * (b * η - ξ ^ 2)) / R ^ 2 ≤ ν * (p + 2 - 3 * (1 - b) + 2 * (1 - b) * ν) := by
    rcases hν with ⟨h1, h2⟩ | h2
    · rw [h1, h2]; simp
    · rw [h2, div_le_iff₀ (by positivity)]
      have h3 : w ^ 3 * (b * η - ξ ^ 2) ≤ w ^ 2 * b * (1 - w ^ 2) := by
        have h4 := mul_le_mul_of_nonneg_left we A0
        have h5 : 0 ≤ w ^ 3 * ξ ^ 2 := by positivity
        linarith
      have h6 : 4 * (w ^ 2 * b * (1 - w ^ 2)) ≤ R ^ 2 := by rw [hR]; nlinarith [sq_nonneg ((1 - w ^ 2) - w ^ 2 * b)]
      have h7 : 1 / 2 * R ^ 2 ≤ 1 * (p + 2 - 3 * (1 - b) + 2 * (1 - b) * 1) * R ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg R)
      linarith
  have G : 2 * w * g ^ 2 = 2 * (w ^ 3 * (b * η)) / R ^ 2 - 2 * (w ^ 3 * (b * η - ξ ^ 2)) / R ^ 2 := by
    rw [hg]; field_simp; ring
  -- the data score
  have P : -(2 / 25 * Z) ≤ 2 * α * p := by
    have h1 : α ≤ Z := by
      rw [hα, hZ]
      refine div_le_div_of_nonneg_right ?_ R0.le
      have h2 : w ^ 2 * b ≤ w * b := mul_le_mul_of_nonneg_right (by nlinarith) b0
      have h3 : 0 ≤ w * η := by positivity
      linarith
    nlinarith
  -- the noise in the cross terms
  have g1 : |g| ≤ Z / 2 := by
    have h1 : |ξ| ≤ (b + η) / 2 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (b - η)]) (by positivity)
    rw [hg, hZ, abs_div, abs_mul, abs_of_pos w0, abs_of_pos R0, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ R0.le
    have := mul_le_mul_of_nonneg_left h1 w0.le
    linarith
  have N : |ε * g * (x1 p (1 - b) α * (1 / 2 + α) + x2 p (1 - b) α * (α - 1) + 4 * (1 - b) * α * (2 * α - 1) * (α - 1))| ≤
      1 / 10 * (Z / 2) * (153 / 50) := by
    rw [abs_mul, abs_mul, abs_of_nonneg ε0]
    exact mul_le_mul (mul_le_mul ε1 g1 (abs_nonneg _) (by norm_num))
      (bracket (by linarith) (by linarith) α0 α1 hp) (abs_nonneg _) (by positivity)
  have Z1 : w * (b + η) ≤ Z := by
    rw [hZ, le_div_iff₀ R0]
    exact mul_le_of_le_one_right (by positivity) R1
  have e : gp p ε b α (w * (b - η) / R) (2 * α - 1) g w ν = (2 * α * (-1 + 3 * b + 2 * (1 - b) * α) - w * (b - η) / R * (1 / 2 + α)) +
      2 * α * p + 2 * w * g ^ 2 - ε * g * (x1 p (1 - b) α * (1 / 2 + α) + x2 p (1 - b) α * (α - 1) +
        4 * (1 - b) * α * (2 * α - 1) * (α - 1)) + ν * (p + 2 - 3 * (1 - b) + 2 * (1 - b) * ν) := by
    rw [gp]; ring
  rw [eh, ← hα, ← hg, e, G]
  have := (abs_le.mp N).2
  linarith

end RTS.RankTwoReal
