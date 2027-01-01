import RTS.Dynamics.Step.RayTracer

/-!
# The angle of a turn (paper: text after `eq:turn`)

The turn with the strength `δ` rotates the velocity by an angle of at most `δ`, for every score and every velocity. The angle is Mathlib's
`InnerProductGeometry.angle`, the number in `[0, π]` whose cosine is `u · u'/(|u| |u'|)`.

* `angle_kick_le`: the turn `kick δ e u` of a unit vector `u` towards the unit vector `e`, for every real `δ`.
* `angle_turn_le`: the same for the turn `KK w u` of the library, where `δ = |w|`. This form contains `w = 0`.

With `c = u · e` the cosine of the angle is `(1 + c sinh δ + c² (cosh δ - 1))/(cosh δ + c sinh δ)`. For `|δ| ≤ π` it is at least `cos δ` for every
`c`, because `cosh x cos x ≤ 1` at `x = δ/2`. For `|δ| > π` the bound holds because an angle is at most `π`.
-/

open Real InnerProductGeometry
open scoped RealInnerProductSpace

namespace RTS.TurnAngle

theorem cosh_mul_cos_le {x : ℝ} (h : |x| ≤ 2) : cosh x * cos x ≤ 1 := by
  have h2 : x ^ 2 ≤ 4 := by nlinarith [sq_abs x, abs_nonneg x]
  have h3 : (1 - x ^ 2 / 4) ^ 2 ≤ exp (-(x ^ 2 / 2)) := by
    rw [show -(x ^ 2 / 2) = -(x ^ 2 / 4) + -(x ^ 2 / 4) by ring, exp_add, ← sq]
    exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-(x ^ 2 / 4))]) 2
  have h4 : cos x ≤ exp (-(x ^ 2 / 2)) := by nlinarith [cos_le_one_sub_sq_div_two_add_pow_four x, sq_nonneg (x ^ 2)]
  calc cosh x * cos x ≤ cosh x * exp (-(x ^ 2 / 2)) := by gcongr
    _ ≤ exp (x ^ 2 / 2) * exp (-(x ^ 2 / 2)) := by gcongr; exact cosh_le_exp_half_sq x
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]

/-- The cosine of the angle is at least `cos δ`, multiplied by the normalizer. -/
theorem cos_mul_le {δ : ℝ} (h : |δ| ≤ π) (c : ℝ) : cos δ * (cosh δ + c * sinh δ) ≤ 1 + (sinh δ + (cosh δ - 1) * c) * c := by
  obtain ⟨x, rfl⟩ : ∃ x, δ = 2 * x := ⟨δ / 2, by ring⟩
  have hx : |x| ≤ 2 := by rw [abs_mul, abs_two] at h; linarith [pi_le_four]
  have q : (cosh x * cos x) ^ 2 ≤ 1 := by
    have h0 : 0 ≤ cos x := cos_nonneg_of_mem_Icc (by rw [abs_mul, abs_two] at h; exact abs_le.mp (by linarith))
    exact pow_le_one₀ (mul_nonneg (cosh_pos x).le h0) (cosh_mul_cos_le hx)
  have s := cosh_sq x
  have C0 := cosh_pos x
  rw [cos_two_mul, cosh_two_mul, sinh_two_mul]
  -- Multiplied by `cosh² x`, the difference is a square and a multiple of `1 - (cosh x cos x)²`.
  have k : 0 ≤ cosh x ^ 2 * (1 + (2 * sinh x * cosh x + (cosh x ^ 2 + sinh x ^ 2 - 1) * c) * c -
      (2 * cos x ^ 2 - 1) * (cosh x ^ 2 + sinh x ^ 2 + c * (2 * sinh x * cosh x))) := by
    have e : cosh x ^ 2 * (1 + (2 * sinh x * cosh x + (cosh x ^ 2 + sinh x ^ 2 - 1) * c) * c -
        (2 * cos x ^ 2 - 1) * (cosh x ^ 2 + sinh x ^ 2 + c * (2 * sinh x * cosh x))) =
        2 * (sinh x * cosh x * c + cosh x ^ 2 * (1 - cos x ^ 2)) ^ 2 + 2 * (cosh x ^ 2 * cos x ^ 2) * (1 - (cosh x * cos x) ^ 2) := by
      rw [show sinh x ^ 2 = cosh x ^ 2 - 1 by linarith]
      linear_combination (2 * cosh x ^ 2 * c ^ 2) * s
    rw [e]
    have : 0 ≤ 1 - (cosh x * cos x) ^ 2 := by linarith
    positivity
  linarith [nonneg_of_mul_nonneg_right k (by positivity)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **A turn with the strength `δ` rotates the velocity by an angle of at most `|δ|`**, for every unit vector `e` and every unit velocity `u`. -/
theorem angle_kick_le {e u : E} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) (δ : ℝ) : angle u (kick δ e u) ≤ |δ| := by
  rcases le_total π |δ| with h | h
  · exact (angle_le_pi _ _).trans h
  have Z0 := Z_pos δ he hu
  have i : ⟪u, kick δ e u⟫ = (1 + (sinh δ + (cosh δ - 1) * ⟪u, e⟫) * ⟪u, e⟫) / Z δ e u := by
    rw [kick, inner_smul_right, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu]; ring
  rw [angle, hu, norm_kick δ he hu, mul_one, div_one, ← arccos_cos (abs_nonneg δ) h, cos_abs]
  refine arccos_le_arccos ?_
  rw [i, le_div_iff₀ Z0]
  exact cos_mul_le h _

/-- **The turn by the vector `w` rotates the velocity by an angle of at most `|w|`**, for every `w` and every direction `u` of the velocity. In the
paper `|w| = δ = √D h |g|/(D - 1)` is the strength of the turn for the score `g`. -/
theorem angle_turn_le (w : E) (u : Dir E) : angle (u : E) (Sampler.KK w u : E) ≤ ‖w‖ := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [Sampler.KK_zero, angle_self (norm_ne_zero_iff.mp (by rw [Sampler.norm_dir]; exact one_ne_zero)), norm_zero]
  · have h := angle_kick_le (polar hw).1 (Sampler.norm_dir u) ‖w‖
    rwa [abs_norm] at h

end RTS.TurnAngle
